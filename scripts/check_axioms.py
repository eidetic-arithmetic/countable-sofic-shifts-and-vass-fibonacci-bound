"""Check a Lean audit against Audit.lean and the recorded dependency sets."""

import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DEPENDENCIES = re.compile(r"^'(.+)' depends on axioms: \[(.*)\]$")
NO_DEPENDENCIES = re.compile(r"^'(.+)' does not depend on any axioms$")


def read_audit(path):
    entries = {}
    text = re.sub(r",\n\s+", ", ", path.read_text(encoding="utf-8"))
    for line in text.splitlines():
        match = DEPENDENCIES.fullmatch(line)
        if match:
            name, found = match.groups()
            axioms = {x.strip() for x in found.split(",") if x.strip()}
        else:
            match = NO_DEPENDENCIES.fullmatch(line)
            if not match:
                continue
            name, axioms = match[1], set()
        if name in entries:
            raise ValueError(f"duplicate audit entry: {name}")
        if axioms - ALLOWED:
            raise ValueError(f"{name}: unexpected axioms {sorted(axioms - ALLOWED)}")
        entries[name] = axioms
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path, help="output from lake env lean Audit.lean")
    args = parser.parse_args()
    expected = set(re.findall(
        r"^#print axioms (\S+)\s*$",
        (ROOT / "Lean/Audit.lean").read_text(encoding="utf-8"),
        flags=re.MULTILINE,
    ))
    if not expected:
        raise ValueError("empty audit target list")
    recorded = read_audit(ROOT / "Lean/AXIOM-AUDIT.txt")
    actual = read_audit(args.audit)
    for label, entries in [("recorded", recorded), ("actual", actual)]:
        if entries.keys() != expected:
            raise ValueError(
                f"{label}: missing {sorted(expected - entries.keys())}, "
                f"extra {sorted(entries.keys() - expected)}"
            )
    if actual != recorded:
        changed = sorted(name for name in expected if actual[name] != recorded[name])
        raise ValueError(f"axiom dependencies differ from receipt: {changed}")
    print(f"Checked {len(actual)} declarations; all dependency sets match the receipt.")


if __name__ == "__main__":
    main()
