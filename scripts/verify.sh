#!/usr/bin/env bash
set -euo pipefail

usage() {
  printf 'Usage: bash scripts/verify.sh [--checks-only | --shared-packages DIR]\n' >&2
}

caller_pwd=$(pwd)
checks_only=false
shared_packages_arg=''
shared_packages_from_flag=false
while [[ $# -gt 0 ]]; do
  case "$1" in
    --checks-only)
      if "$checks_only" || "$shared_packages_from_flag"; then
        usage
        exit 2
      fi
      checks_only=true
      shift
      ;;
    --shared-packages)
      if "$checks_only" || "$shared_packages_from_flag" || [[ $# -lt 2 ]] || [[ -z "$2" ]]; then
        usage
        exit 2
      fi
      shared_packages_arg=$2
      shared_packages_from_flag=true
      shift 2
      ;;
    --shared-packages=*)
      val=${1#--shared-packages=}
      if "$checks_only" || "$shared_packages_from_flag" || [[ -z "$val" ]]; then
        usage
        exit 2
      fi
      shared_packages_arg=$val
      shared_packages_from_flag=true
      shift
      ;;
    *)
      usage
      exit 2
      ;;
  esac
done

shared_packages=''
if "$checks_only"; then
  verification_mode=checks-only
elif "$shared_packages_from_flag"; then
  shared_packages=$shared_packages_arg
  verification_mode=shared-cache
elif [[ -n "${VERIFY_SHARED_PACKAGES:-}" ]]; then
  shared_packages=$VERIFY_SHARED_PACKAGES
  verification_mode=shared-cache
else
  verification_mode=full
fi

if [[ -n "$shared_packages" && "$shared_packages" != /* ]]; then
  shared_packages="$caller_pwd/$shared_packages"
fi

cd "$(dirname "$0")/.."

# Keep diagnostics on both success and failure, outside the release by default.
log_dir=${VERIFY_LOG_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/countable-sofic-shifts-vass-verify.XXXXXX")}
mkdir -p "$log_dir"
log_dir=$(cd "$log_dir" && pwd)
printf 'Verification logs: %s\n' "$log_dir"
trap 'verification_status=$?; printf "Mode: %s\nExit status: %s\n" "$verification_mode" "$verification_status" > "$log_dir/status.txt"; exit "$verification_status"' EXIT

run_logged() {
  local phase=$1
  shift
  printf '\n== %s ==\n' "$phase"
  "$@" 2>&1 | tee "$log_dir/$phase.log"
}

prepare_shared_packages() {
  local requested=$1
  if [[ ! -d "$requested" ]]; then
    printf 'Error: shared packages directory does not exist: %s\n' "$requested" >&2
    return 1
  fi
  local shared_real
  shared_real=$(cd "$requested" && pwd -P)

  python3 - "$shared_real" <<'PY'
import json
from pathlib import Path
import subprocess
import sys

shared = Path(sys.argv[1]).resolve()
manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
local_toolchain = Path("lean-toolchain").read_text(encoding="utf-8").strip()

shared_root = shared.parent.parent
shared_toolchain_path = shared_root / "lean-toolchain"
if shared_toolchain_path.is_file():
    shared_toolchain = shared_toolchain_path.read_text(encoding="utf-8").strip()
    if shared_toolchain != local_toolchain:
        sys.exit(
            f"Error: lean-toolchain mismatch: package pins {local_toolchain!r}, "
            f"shared workspace has {shared_toolchain!r}."
        )

shared_manifest_path = shared_root / "lake-manifest.json"
if shared_manifest_path.is_file():
    shared_manifest = json.loads(shared_manifest_path.read_text(encoding="utf-8"))
    shared_by_name = {p["name"]: p for p in shared_manifest.get("packages", [])}
    for pkg in manifest.get("packages", []):
        name = pkg["name"]
        spkg = shared_by_name.get(name)
        if spkg is None:
            sys.exit(f"Error: shared workspace manifest is missing package {name!r}.")
        for field in ("url", "rev", "subDir"):
            if spkg.get(field) != pkg.get(field):
                sys.exit(
                    f"Error: lake-manifest.json drift for {name!r} ({field}): "
                    f"package pins {pkg.get(field)!r}, shared workspace has {spkg.get(field)!r}."
                )

for pkg in manifest.get("packages", []):
    name = pkg["name"]
    pkg_dir = shared / name
    if not pkg_dir.is_dir():
        sys.exit(f"Error: shared packages directory is missing {name!r}: {pkg_dir}")
    if (pkg_dir / ".git").exists():
        head = subprocess.check_output(
            ["git", "-C", str(pkg_dir), "rev-parse", "HEAD"],
            text=True,
        ).strip()
        if head != pkg["rev"]:
            sys.exit(
                f"Error: shared package {name!r} is at {head}, "
                f"but lake-manifest.json pins {pkg['rev']}."
            )
    if name == "mathlib":
        olean_dir = pkg_dir / ".lake" / "build" / "lib" / "lean"
        if not olean_dir.is_dir():
            sys.exit(
                f"Error: shared mathlib has no prebuilt olean cache at {olean_dir}."
            )
PY

  if [[ -L .lake/packages ]]; then
    local existing_real=''
    if existing_real=$(cd .lake/packages 2>/dev/null && pwd -P); then
      if [[ "$existing_real" == "$shared_real" ]]; then
        printf 'Reusing existing shared packages link: .lake/packages -> %s\n' "$shared_real"
      else
        ln -sfn "$shared_real" .lake/packages
        printf 'Updated shared packages link: .lake/packages -> %s\n' "$shared_real"
      fi
    else
      ln -sfn "$shared_real" .lake/packages
      printf 'Updated broken shared packages link: .lake/packages -> %s\n' "$shared_real"
    fi
  elif [[ -e .lake/packages ]]; then
    printf 'Error: .lake/packages already exists and is not a symlink; refusing to delete or overwrite it.\n' >&2
    printf 'Move or remove .lake/packages manually if you want to link the shared packages cache.\n' >&2
    return 1
  else
    mkdir -p .lake
    ln -s "$shared_real" .lake/packages
    printf 'Linked shared packages: .lake/packages -> %s\n' "$shared_real"
  fi
  printf 'Skipped lake exe cache get (shared-cache mode).\n'
}

fetch_standalone_cache() {
  if [[ -L .lake/packages ]]; then
    local target
    target=$(readlink .lake/packages)
    printf 'Error: .lake/packages is a symlink (%s); refusing to run lake exe cache get against a shared cache.\n' "$target" >&2
    printf 'Re-run with: bash scripts/verify.sh --shared-packages "%s"\n' "$target" >&2
    return 1
  fi
  lake exe cache get
}

run_logged 01-manifest sha256sum --check --strict SHA256SUMS
if "$checks_only"; then
  printf 'Manifest passed; Lean was not run.\n'
  exit 0
fi

(
  cd Lean
  run_logged 02-lean-version lean --version
  run_logged 03-lake-version lake --version
  if [[ "$verification_mode" == shared-cache ]]; then
    run_logged 04-mathlib-cache prepare_shared_packages "$shared_packages"
  else
    run_logged 04-mathlib-cache fetch_standalone_cache
  fi
  run_logged 05-lean-build lake build
  run_logged 06-axiom-audit lake env lean Audit.lean
)
run_logged 07-audit-comparison python3 scripts/check_axioms.py "$log_dir/06-axiom-audit.log"
# Lake must not silently change the pinned manifest or any other release file.
run_logged 08-manifest-after-build sha256sum --check --strict SHA256SUMS
if [[ "$verification_mode" == shared-cache ]]; then
  printf 'Shared-cache verification passed. Logs: %s\n' "$log_dir"
else
  printf 'Standalone verification passed. Logs: %s\n' "$log_dir"
fi
