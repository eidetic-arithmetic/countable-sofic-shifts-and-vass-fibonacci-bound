"""Independent reproducibility verifier for both parts of the manuscript.

Uses only the Python standard library (exact integer and rational arithmetic).
Part I verifies:
  1. Three-loop unitriangular conjugacy criterion gcd(a, b) | (c' - c),
     optimal sliding-block window radii, and exhaustive local encoder/decoder
     window checks.
  2. Finite-type edge-shift step matrix S_X = C_{k+1} C_k^{-1}, integer
     solvability of S_Y R = R S_X via exact Smith normal form, and invariance
     under 2-block higher-edge recodings and nontrivial cycle periods.
  3. Labelled countable sofic shifts (hidden-state "at most k ones" shifts,
     duplicated presentations, and the gap-parity non-conjugacy example).
  4. Rejection of uncountable presentations (non-simple recurrent SCCs).
Part II verifies:
  1. Exact rational-arithmetic degree computation (Theorem D) on the extremal
     unit-increment counter systems and strongly connected VASS for d = 1..7,
     confirming degrees f_{d+1} = 1, 2, 3, 5, 8, 13, 21.
  2. Exact compressed-word execution verification of the 4-counter Figure 1
     system (105 feasible steps at m = 4 from initial stock 17) and of the
     general extremal family through d = 16 counters at n = 2, 8, 100.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import comb, gcd, lcm, prod
import random


# =============================================================================
# Part I: Countable Sofic Shifts — Exact Integer Linear Algebra & Verifiers
# =============================================================================

def smith_normal_form(A_in):
    """Return (S, U, V) with U * A * V = S diagonal (Smith normal form) over Z."""
    m = len(A_in)
    n = len(A_in[0]) if m else 0
    A = [list(row) for row in A_in]
    U = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    V = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def swap_rows(i, j):
        if i != j:
            A[i], A[j] = A[j], A[i]
            U[i], U[j] = U[j], U[i]

    def swap_cols(i, j):
        if i != j:
            for r in range(m):
                A[r][i], A[r][j] = A[r][j], A[r][i]
            for r in range(n):
                V[r][i], V[r][j] = V[r][j], V[r][i]

    def add_row(dst, src, q):
        if q:
            for c in range(n):
                A[dst][c] += q * A[src][c]
            for c in range(m):
                U[dst][c] += q * U[src][c]

    def add_col(dst, src, q):
        if q:
            for r in range(m):
                A[r][dst] += q * A[r][src]
            for r in range(n):
                V[r][dst] += q * V[r][src]

    k = 0
    while k < m and k < n:
        # Find smallest nonzero entry in submatrix [k:, k:]
        best = None
        for i in range(k, m):
            for j in range(k, n):
                v = abs(A[i][j])
                if v and (best is None or v < best[0]):
                    best = (v, i, j)
        if best is None:
            break
        _, bi, bj = best
        swap_rows(k, bi)
        swap_cols(k, bj)
        if A[k][k] < 0:
            for c in range(n):
                A[k][c] = -A[k][c]
            for c in range(m):
                U[k][c] = -U[k][c]

        changed = True
        while changed:
            changed = False
            # Eliminate column k below row k
            for i in range(k + 1, m):
                if A[i][k]:
                    q = A[i][k] // A[k][k]
                    add_row(i, k, -q)
                    if A[i][k]:
                        swap_rows(k, i)
                        changed = True
                        break
            if changed:
                continue
            # Eliminate row k right of column k
            for j in range(k + 1, n):
                if A[k][j]:
                    q = A[k][j] // A[k][k]
                    add_col(j, k, -q)
                    if A[k][j]:
                        swap_cols(k, j)
                        changed = True
                        break
            if changed:
                continue
            # Ensure A[k][k] divides all remaining entries in submatrix
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if A[i][j] % A[k][k]:
                        add_row(k, i, 1)
                        changed = True
                        break
                if changed:
                    break
        if A[k][k] < 0:
            for c in range(n):
                A[k][c] = -A[k][c]
            for c in range(m):
                U[k][c] = -U[k][c]
        k += 1
    return A, U, V


def solve_int_linear(A, b):
    """Return an integer vector x with A x = b, or None if none exists."""
    m = len(b)
    if m == 0:
        return [0] * (len(A[0]) if A else 0)
    n = len(A[0])
    if n == 0:
        return [] if all(v == 0 for v in b) else None
    S, U, V = smith_normal_form(A)
    Ub = [sum(U[i][j] * b[j] for j in range(m)) for i in range(m)]
    y = [0] * n
    for i in range(m):
        d = S[i][i] if i < n else 0
        if d == 0:
            if Ub[i] != 0:
                return None
        else:
            if Ub[i] % d != 0:
                return None
            y[i] = Ub[i] // d
    x = [sum(V[i][j] * y[j] for j in range(n)) for i in range(n)]
    assert all(sum(A[i][j] * x[j] for j in range(n)) == b[i] for i in range(m))
    return x


def mat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def mat_inv_unimodular(A):
    """Exact inverse of a unimodular integer matrix via Fraction Gauss-Jordan."""
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        f = M[col][col]
        M[col] = [x / f for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                c = M[r][col]
                M[r] = [M[r][j] - c * M[col][j] for j in range(2 * n)]
    inv = []
    for i in range(n):
        row = []
        for j in range(n):
            val = M[i][n + j]
            assert val.denominator == 1
            row.append(val.numerator)
        inv.append(row)
    return inv


def tarjan_scc(verts, adj):
    idx = 0
    stack = []
    on_stack = set()
    index = {}
    low = {}
    sccs = []

    def strongconnect(v):
        nonlocal idx
        index[v] = low[v] = idx
        idx += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in index:
                strongconnect(w)
                low[v] = min(low[v], low[w])
            elif w in on_stack:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in verts:
        if v not in index:
            strongconnect(v)
    return sccs


def trim_graph(edges):
    """Trim directed edges (u, v) to vertices lying on bi-infinite paths."""
    verts = sorted({u for e in edges for u in (e[0], e[1])})
    fwd = {v: set() for v in verts}
    bwd = {v: set() for v in verts}
    for e in edges:
        fwd[e[0]].add(e[1])
        bwd[e[1]].add(e[0])
    # Vertices with a cycle reachable forward and a cycle reachable backward
    sccs = tarjan_scc(verts, fwd)
    edge_pairs = Counter((e[0], e[1]) for e in edges)
    cyc_verts = set()
    for comp in sccs:
        if len(comp) > 1 or edge_pairs[(comp[0], comp[0])] > 0:
            cyc_verts.update(comp)

    def reach(starts, g):
        seen = set(starts)
        q = list(starts)
        while q:
            u = q.pop()
            for w in g[u]:
                if w not in seen:
                    seen.add(w)
                    q.append(w)
        return seen

    good = reach(cyc_verts, fwd) & reach(cyc_verts, bwd)
    return [e for e in edges if e[0] in good and e[1] in good]


@dataclass
class EdgeShiftInvariant:
    recurrent: list
    perm: dict
    order: set
    S: list


def edge_shift_invariant(edges):
    """Compute the finite-type invariant (P, rho, <=, S_X = C_{k+1} C_k^{-1})
    of Corollary 4.1 (Theorem A finite-type specialization)."""
    E = trim_graph([(u, v) for u, v in edges])
    if not E:
        return EdgeShiftInvariant([], {}, set(), [])
    verts = sorted({u for u, v in E for u in (u, v)})
    vidx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    fwd = {v: [] for v in verts}
    for u, v in E:
        fwd[u].append(v)
    sccs = tarjan_scc(verts, {v: set(fwd[v]) for v in verts})
    recurrent = []
    perm = {}
    cycle_len = {}
    for comp in sccs:
        cset = set(comp)
        internal = [(u, v) for u, v in E if u in cset and v in cset]
        if not internal:
            continue
        # Must be a simple cycle (each vertex has out-degree 1 internally)
        out = Counter(u for u, _ in internal)
        if len(internal) != len(comp) or any(out[u] != 1 for u in comp):
            raise ValueError("uncountable edge shift: non-simple recurrent SCC")
        for u, v in internal:
            perm[u] = v
            cycle_len[u] = len(comp)
        recurrent.extend(comp)
    recurrent.sort()
    ridx = {v: i for i, v in enumerate(recurrent)}
    # Compute phase partial order <= via gcd residue reachability
    order = set()
    for p in recurrent:
        for q in recurrent:
            g = gcd(cycle_len[p], cycle_len[q])
            seen = {(p, 0)}
            stack = [(p, 0)]
            while stack:
                u, r = stack.pop()
                for w in fwd[u]:
                    nr = (r + 1) % g
                    if (w, nr) not in seen:
                        seen.add((w, nr))
                        stack.append((w, nr))
            if (q, 0) in seen:
                order.add((ridx[p], ridx[q]))
    # Compute A^n and A^{n+1}, extract recurrent submatrices C_n, C_{n+1}
    A = [[0] * n for _ in range(n)]
    for u, v in E:
        A[vidx[u]][vidx[v]] += 1
    P_k = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(n):
        P_k = mat_mul(P_k, A)
    P_k1 = mat_mul(P_k, A)
    rpos = [vidx[v] for v in recurrent]
    Ck = [[P_k[i][j] for j in rpos] for i in rpos]
    Ck1 = [[P_k1[i][j] for j in rpos] for i in rpos]
    S = mat_mul(Ck1, mat_inv_unimodular(Ck))
    perm_idx = {ridx[u]: ridx[perm[u]] for u in recurrent}
    return EdgeShiftInvariant(list(range(len(recurrent))), perm_idx, order, S)


def test_edge_conjugacy(X, Y):
    """Exact decision procedure for countable SFT conjugacy (Corollary 4.1)."""
    m = len(X.recurrent)
    if m != len(Y.recurrent):
        return False
    if m == 0:
        return True
    # Enumerate bijections phi : X.recurrent -> Y.recurrent preserving perm and order
    # Group into cycles
    def cycles(perm):
        seen = set()
        out = []
        for v in sorted(perm):
            if v in seen:
                continue
            c = []
            u = v
            while u not in seen:
                seen.add(u)
                c.append(u)
                u = perm[u]
            out.append(c)
        return out

    cx = cycles(X.perm)
    cy = cycles(Y.perm)
    if sorted(len(c) for c in cx) != sorted(len(c) for c in cy):
        return False

    by_len_y = {}
    for c in cy:
        by_len_y.setdefault(len(c), []).append(c)

    def backtrack(idx, used_y, mapping):
        if idx == len(cx):
            # Check order preservation
            for i in range(m):
                for j in range(m):
                    if ((i, j) in X.order) != ((mapping[i], mapping[j]) in Y.order):
                        return False
            # Permute S_Y into X's coordinates: SY'[i][j] = Y.S[mapping[i]][mapping[j]]
            SY = [[Y.S[mapping[i]][mapping[j]] for j in range(m)] for i in range(m)]
            SX = X.S
            # Unknowns: r_{pq} for p < q in X.order
            vars_list = sorted((p, q) for (p, q) in X.order if p != q)
            vmap = {pair: k for k, pair in enumerate(vars_list)}
            rows = []
            rhs = []
            # Equation: SY * R - R * SX = 0, with R = I + sum r_{pq} e_{pq}
            for i in range(m):
                for j in range(m):
                    # (SY * R)[i][j] - (R * SX)[i][j] = (SY[i][j] - SX[i][j])
                    #   + sum_{p < j} SY[i][p] r_{p, j} - sum_{i < q} r_{i, q} SX[q][j] = 0
                    row = [0] * len(vars_list)
                    for p in range(m):
                        if (p, j) in vmap:
                            row[vmap[(p, j)]] += SY[i][p]
                    for q in range(m):
                        if (i, q) in vmap:
                            row[vmap[(i, q)]] -= SX[q][j]
                    const = SX[i][j] - SY[i][j]
                    if any(row) or const:
                        rows.append(row)
                        rhs.append(const)
            return solve_int_linear(rows, rhs) is not None

        c = cx[idx]
        L = len(c)
        for ci, target in enumerate(by_len_y[L]):
            key = (L, ci)
            if key in used_y:
                continue
            used_y.add(key)
            for shift in range(L):
                for k in range(L):
                    mapping[c[k]] = target[(k + shift) % L]
                if backtrack(idx + 1, used_y, mapping):
                    return True
            used_y.remove(key)
        return False

    return backtrack(0, set(), {})


def determinize_labelled(labelled_edges):
    """Subset construction to a trimmed right-resolving graph; raises ValueError if uncountable."""
    verts = sorted({u for u, _, v in labelled_edges for u in (u, v)})
    if not verts:
        return []
    alphabet = sorted({a for _, a, _ in labelled_edges})
    trans = {}
    for u, a, v in labelled_edges:
        trans.setdefault((u, a), set()).add(v)
    start = frozenset(verts)
    seen = {start}
    queue = [start]
    det_edges = []
    while queue:
        S = queue.pop()
        for a in alphabet:
            nxt = frozenset(v for u in S for v in trans.get((u, a), ()))
            if nxt:
                det_edges.append((S, a, nxt))
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
    # Trim to bi-infinite paths
    trimmed = trim_graph([(u, v, a) for u, a, v in det_edges])
    if not trimmed:
        return []
    # Check every recurrent SCC is a simple cycle
    tverts = sorted({u for u, v, _ in trimmed for u in (u, v)}, key=str)
    fwd = {v: set() for v in tverts}
    for u, v, _ in trimmed:
        fwd[u].add(v)
    sccs = tarjan_scc(tverts, fwd)
    for comp in sccs:
        cset = set(comp)
        internal = [(u, v, a) for u, v, a in trimmed if u in cset and v in cset]
        if not internal:
            continue
        out = Counter(u for u, _, _ in internal)
        if len(internal) != len(comp) or any(out[u] != 1 for u in comp):
            raise ValueError("uncountable sofic shift: non-simple recurrent SCC")
    return [(u, a, v) for u, v, a in trimmed]


def count_labelled_words(labelled_edges, length):
    """Exact count of distinct words of given length in a trimmed right-resolving graph."""
    det = determinize_labelled(labelled_edges)
    if not det:
        return 0
    # Start from all subsets of trimmed vertices (deterministic language automaton)
    verts = sorted({u for u, _, v in det for u in (u, v)}, key=str)
    alphabet = sorted({a for _, a, _ in det})
    trans = {(u, a): v for u, a, v in det}
    start = frozenset(verts)
    dp = {start: 1}
    for _ in range(length):
        nxt_dp = Counter()
        for S, cnt in dp.items():
            for a in alphabet:
                nxt = frozenset(trans[(u, a)] for u in S if (u, a) in trans)
                if nxt:
                    nxt_dp[nxt] += cnt
        dp = nxt_dp
    return sum(dp.values())


# --- Three-loop optimal local encoder/decoder verifier ---

def ceildiv(a, b):
    return -((-a) // b)


def three_loop_price(a, b, c, target):
    """Return None if non-conjugate, else (optimal radius L, r, s) for (K1)."""
    delta = target - c
    g = gcd(a, b)
    if delta % g:
        return None
    u, v = a // g, b // g
    r = (delta // g * pow(v, -1, u)) % u
    s = (b * r - delta) // a

    def interval(L):
        first = max(ceildiv(-a * L - r, u), ceildiv(-b * L - s, v))
        last = min((a * L - r) // u, (b * L - s) // v)
        if first > last:
            return None
        t = max(first, min(last, -((2 * r + u) // (2 * u))))
        return r + t * u, s + t * v

    lo, hi = -1, max(ceildiv(abs(r), a), ceildiv(abs(s), b))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if interval(mid) is None:
            lo = mid
        else:
            hi = mid
    return hi, *interval(hi)


def _even_split(total, n):
    q, r = divmod(total, n)
    return (q,) * (n - r) + (q + 1,) * r


def _leftovers(us, vs, c):
    for j in range(c):
        yield ("D", j, 0)
    for i, u in enumerate(us):
        for j, v in enumerate(vs):
            for d in range(1, u - v + 1):
                yield (i, j, d)


def _segment(key, x):
    i, j, d = key
    if x < 0:
        return "L", 0
    if x > d:
        return "L", 2
    if not d:
        return "D", j
    if not x:
        return "A", i
    if x == d:
        return "B", j
    return "L", 1


@dataclass
class ThreeLoopRule:
    radius: int
    entrance: tuple
    exit: tuple
    exceptions: dict

    def __call__(self, word):
        L = self.radius
        changes = [(p - L, a, i) for p, (a, i) in enumerate(word) if a != "L"]
        if not changes:
            return word[L]
        x, a, i = changes[0]
        if a == "D":
            key = ("D", i, 0)
        elif len(changes) == 1:
            side = int(a == "B")
            y = x + (self.exit[i] if side else self.entrance[i])
            return (a, i) if y == 0 else ("L", side + int(y < 0))
        else:
            z, b, j = changes[-1]
            assert (a, b) == ("A", "B")
            key = (i, j, z - x)
            if key not in self.exceptions:
                u, v = self.entrance[i], self.exit[j]
                return _segment((i, j, z - x + v - u), -x - u)
        dest, t = self.exceptions[key]
        return _segment(dest, -x - t)


def three_loop_rules(a, b, c, target):
    sol = three_loop_price(a, b, c, target)
    if sol is None:
        return None
    L, r, s = sol
    U, V = _even_split(r, a), _even_split(s, b)
    nu, nv = tuple(-u for u in U), tuple(-v for v in V)
    ef, eg = {}, {}
    for src, dst in zip(_leftovers(U, V, c), _leftovers(nu, nv, target), strict=True):
        d, e = src[2], dst[2]
        t = max(d - L, min(L - e, 0))
        assert d - L <= t <= L - e
        ef[src], eg[dst] = (dst, t), (src, -t)
    return ThreeLoopRule(L, U, V, ef), ThreeLoopRule(L, nu, nv, eg)


def verify_three_loop_rules(a, b, c, target, f, g):
    L = f.radius
    M = 2 * L + 1

    def legal_words(num_d, length):
        # All legal words of length `length` in the 3-loop edge shift
        out = []
        # 0 transitions: pure loops
        for l in range(3):
            out.append((("L", l),) * length)
        # 1 transition: A, B, or D
        for pos in range(length):
            for i in range(a):
                out.append((("L", 0),) * pos + (("A", i),) + (("L", 1),) * (length - 1 - pos))
            for j in range(b):
                out.append((("L", 1),) * pos + (("B", j),) + (("L", 2),) * (length - 1 - pos))
            for k in range(num_d):
                out.append((("L", 0),) * pos + (("D", k),) + (("L", 2),) * (length - 1 - pos))
        # 2 transitions: A then B
        for p1 in range(length):
            for p2 in range(p1 + 1, length):
                for i in range(a):
                    for j in range(b):
                        out.append(
                            (("L", 0),) * p1 + (("A", i),)
                            + (("L", 1),) * (p2 - p1 - 1)
                            + (("B", j),) + (("L", 2),) * (length - 1 - p2)
                        )
        return out

    checked = 0
    for src_d, dst_d, r1, r2 in [(c, target, f, g), (target, c, g, f)]:
        valid_out = set(legal_words(dst_d, M))
        for w in legal_words(src_d, 4 * L + 1):
            img = tuple(r1(w[k:k + M]) for k in range(M))
            assert img in valid_out
            assert r2(img) == w[2 * L]
            checked += 1
    return checked


def run_part_one():
    print("=== Part I: Countable Sofic Shifts ===")
    # 1. Three-loop family (K1): arithmetic test + optimal window encoder/decoder verification
    tri_pairs = 0
    for a, b in product(range(1, 7), repeat=2):
        X0 = edge_shift_invariant([(0, 0), (1, 1), (2, 2)] + [(0, 1)] * a + [(1, 2)] * b)
        for c in range(0, 7):
            Xc = edge_shift_invariant([(0, 0), (1, 1), (2, 2)] + [(0, 1)] * a + [(1, 2)] * b + [(0, 2)] * c)
            res = test_edge_conjugacy(X0, Xc)
            expected = (c % gcd(a, b) == 0)
            assert res == expected, (a, b, c, res, expected)
            tri_pairs += 1
    print(f"[PASS] Three-loop conjugacy test matches gcd(a, b) | c on {tri_pairs} pairs")

    total_windows = 0
    for params in [(6, 10, 0, 2), (2, 3, 0, 35), (1, 1, 23, 0), (4, 6, 1, 5)]:
        f, g = three_loop_rules(*params)
        cnt = verify_three_loop_rules(*params, f, g)
        sol = three_loop_price(*params)
        print(f"[PASS] Three-loop local rules {params}: optimal (L, r, s) = {sol}, verified {cnt} windows")
        total_windows += cnt
    print(f"[PASS] Total bidirectional three-loop sliding-block windows verified: {total_windows}")

    # 2. Countable SFT 2-block recoding invariance (including nontrivial cycle periods)
    rng = random.Random(20261218)
    sft_checked = 0
    for p, q, bridge_len in product(range(1, 4), range(1, 4), range(1, 4)):
        E = [(i, (i + 1) % p) for i in range(p)]
        E += [(p + i, p + (i + 1) % q) for i in range(q)]
        bridge = [0] + list(range(p + q, p + q + bridge_len - 1)) + [p]
        E.extend(zip(bridge, bridge[1:]))
        B = [(i, j) for i, (_, v) in enumerate(E) for j, (u, _) in enumerate(E) if v == u]
        assert test_edge_conjugacy(edge_shift_invariant(E), edge_shift_invariant(B))
        sft_checked += 1
    for _ in range(40):
        n = rng.randrange(2, 5)
        E = [(i, i) for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                for _ in range(rng.randrange(3)):
                    E.append((i, j))
        B = [(i, j) for i, (_, v) in enumerate(E) for j, (u, _) in enumerate(E) if v == u]
        assert test_edge_conjugacy(edge_shift_invariant(E), edge_shift_invariant(B))
        sft_checked += 1
    print(f"[PASS] Countable SFT 2-block recoding conjugacy verified on {sft_checked} edge graphs")

    # 3. Labelled countable sofic shifts: "at most k ones" binomial counts + duplicated states
    for k in range(1, 7):
        G = [(i, 0, i) for i in range(k + 1)] + [(i, 1, i + 1) for i in range(k)]
        doubled = [(2 * u + i, a, 2 * v + j) for u, a, v in G for i, j in product(range(2), repeat=2)]
        for n in range(1, 9):
            expected = sum(comb(n, j) for j in range(k + 1))
            assert count_labelled_words(G, n) == expected
            assert count_labelled_words(doubled, n) == expected
    # Gap-parity countable sofic shift vs unrestricted 2-ones shift
    G_par = [(0, 0, 0), (0, 1, 1), (1, 0, 2), (2, 0, 1), (1, 1, 3), (3, 0, 3)]
    H_all = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 2), (2, 0, 2)]
    assert count_labelled_words(G_par, 6) < count_labelled_words(H_all, 6)
    print("[PASS] Hidden-state 'at most k ones' (k=1..6), duplicated states, and parity shift verified")

    # 4. Countability rejection of uncountable shifts
    for bad in [[(0, 0), (0, 0)], [(0, 1), (1, 0), (1, 1)]]:
        try:
            edge_shift_invariant(bad)
            raise AssertionError("uncountable edge shift not rejected")
        except ValueError:
            pass
        try:
            determinize_labelled([(u, i, v) for i, (u, v) in enumerate(bad)])
            raise AssertionError("uncountable labelled shift not rejected")
        except ValueError:
            pass
    print("[PASS] Uncountable shifts properly rejected by right-resolving SCC test")


# =============================================================================
# Part II: VASS Two-End Growth Algorithm & Sharp Fibonacci Witness Verifier
# =============================================================================

@dataclass
class Accounts:
    edges: list
    a: tuple
    z: tuple
    lam: int = 1

    def __post_init__(self):
        self.labels = range(len(self.edges))


def extremal_vass(d, strong=True):
    """Construct the sharp unit-increment counter system / strongly connected VASS
    attaining polynomial degree f_{d+1} (Theorem E)."""
    assert d >= 1
    if d == 1:
        return Accounts([(0, 0, (-1,), 0)], (1,), (0,))
    edges = []
    points = []
    number = 0

    def vertex():
        nonlocal number
        number += 1
        return number

    def phase(h, extra):
        toll = 2 * h if extra else 2 * h - 2

        def link(u, v, j=None, sign=1):
            w = [0] * d
            if j is None:
                w[toll] = -1
            else:
                w[2 * j - 2:2 * j] = [-sign, sign]
            if not extra and 2 * h < d:
                w[2 * h] = 1
            edges.append((u, v, tuple(w), 0))

        def sweep(j, sign):
            if j == 1:
                u = vertex()
                link(u, u, j, sign)
                return u
            u = sweep(j - 1, 1)
            v = sweep(j - 1, -1)
            link(u, v, j, sign)
            link(v, u, j, sign)
            return u

        u, v = sweep(h, 1), sweep(h, -1)
        link(u, v)
        link(v, u)
        points.append(u)

    for h in range(1, d // 2 + 1):
        phase(h, False)
    if d % 2:
        phase(d // 2, True)
    if strong and len(points) > 1:
        for u, v in zip(points, points[1:] + points[:1]):
            edges.append((u, v, (-1,) + (0,) * (d - 1), 0))
    return Accounts(edges, (1,) * d, (0,) * d)


def _lp_support(columns, constraints):
    """Exact rational simplex (Bland's rule) computing the maximum support of x >= 0, Ax = 0."""
    idx = {c: i for i, c in enumerate(columns)}
    n = len(idx)
    basic = {}

    def add_row(rhs, row):
        basic[2 * n + len(basic)] = (Fraction(rhs), row)

    for row in constraints:
        coef = {idx[c] + k: Fraction(v) for c, v in row.items() if v for k in (0, n)}
        if coef:
            add_row(0, coef)
            add_row(0, {j: -v for j, v in coef.items()})
    for i in range(n):
        add_row(1, {i: Fraction(-1)})
    cost = (Fraction(0), {i: Fraction(1) for i in range(n)})

    def substitute(eq, incoming, rhs, pivot):
        b, row = eq
        if incoming not in row:
            return eq
        f = row[incoming]
        out = row.copy()
        del out[incoming]
        for j, a in pivot.items():
            y = out.get(j, 0) + f * a
            if y:
                out[j] = y
            else:
                out.pop(j, None)
        return b + rhs * f, out

    while any(y > 0 for y in cost[1].values()):
        entering = min(j for j, y in cost[1].items() if y > 0)
        _, leaving = min((-b / row[entering], j) for j, (b, row) in basic.items()
                         if row.get(entering, 0) < 0)
        b, row = basic.pop(leaving)
        inv = 1 / row[entering]
        pivot = {j: -a * inv for j, a in row.items() if j != entering}
        pivot[leaving] = inv
        rhs = -b * inv
        for j, eq in basic.items():
            basic[j] = substitute(eq, entering, rhs, pivot)
        cost = substitute(cost, entering, rhs, pivot)
        basic[entering] = rhs, pivot

    value = {i: v[0] for i, v in basic.items()}
    x = {c: value.get(i, 0) + value.get(n + i, 0) for c, i in idx.items()}
    scale = lcm(*(v.denominator for v in x.values())) if x else 1
    out = {c: int(v * scale) for c, v in x.items() if v}
    assert all(sum(a * out.get(c, 0) for c, a in row.items()) == 0 for row in constraints)
    return out


def _edge_sccs(g, E):
    points = {q for t in E for q in g.edges[t][:2]}
    fwd = {u: {u} for u in points}
    for t in E:
        u, v = g.edges[t][:2]
        fwd[u].add(v)
    for w in points:
        for u in points:
            if w in fwd[u]:
                fwd[u].update(fwd[w])
    unseen = points.copy()
    while unseen:
        u = next(iter(unseen))
        block = {v for v in fwd[u] if u in fwd[v]}
        unseen -= block
        A = {t for t in E if set(g.edges[t][:2]) <= block}
        if A:
            yield A


def exact_polynomial_degree(g):
    """Exact polynomial-degree decision algorithm of Theorem D."""
    E = {t for t in g.labels if not g.edges[t][3]}
    if not E:
        return 1
    active = [i for i, (a, z) in enumerate(zip(g.a, g.z)) if a or z]
    b = {}
    history = {}
    level = 1
    while True:
        rows = []
        names = []
        verts = list(dict.fromkeys(u for t in sorted(E) for u in g.edges[t][:2]))
        for sign in ("-", "+"):
            names.extend((sign, t) for t in sorted(E))
            for v in verts:
                rows.append({(sign, t): int(g.edges[t][0] == v) - int(g.edges[t][1] == v) for t in E})
        for i in active:
            left = {("-", t): g.edges[t][2][i] for t in E}
            right = {("+", t): g.edges[t][2][i] for t in E}
            if i not in b:
                if not g.a[i]:
                    names.append(("X", i))
                    left["X", i] = 1
                if not g.z[i]:
                    names.append(("Y", i))
                    right["Y", i] = -1
                names.append(("M", i))
                left["M", i] = -1
                right["M", i] = 1
            else:
                layer = max(j for j in history if j <= level - b[i])
                for A in history[layer]:
                    for sign in ("-", "+"):
                        rows.append({(sign, t): g.edges[t][2][i] for t in E & A})
            rows.extend([left, right])
        sol = _lp_support(names, rows)
        K = {t for t in E if ("-", t) in sol or ("+", t) in sol}
        new = [i for i in active if i not in b and ("M", i) not in sol]
        if not K:
            return level
        if level == 1 or K != E:
            history[level] = list(_edge_sccs(g, K))
        E = K
        b.update({i: level for i in new})
        later = [p + j for p in b.values() for j in history if p + j > level]
        if not later:
            return None
        level = min(later)


@dataclass
class RunSummary:
    start: int
    end: int
    length: int
    change: tuple
    need: tuple
    breaks: int = 0

    def then(self, y):
        delta = tuple(i + j for i, j in zip(self.change, y.change))
        need = tuple(max(x, z - i) for i, x, z in zip(self.change, self.need, y.need))
        return RunSummary(
            self.start, y.end, self.length + y.length, delta, need,
            self.breaks + y.breaks + int(self.end != y.start),
        )

    def repeat(self, m):
        assert self.start == self.end and m > 0
        return RunSummary(
            self.start, self.end, m * self.length,
            tuple(m * d for d in self.change),
            tuple(x + (m - 1) * max(0, -d) for x, d in zip(self.need, self.change)),
            m * self.breaks,
        )


def verify_extremal_witness(d, n, strong=True):
    g = extremal_vass(d, strong)
    edges = {(u, v): RunSummary(u, v, 1, w, tuple(max(0, -x) for x in w))
             for u, v, w, _ in g.edges}
    assert len(edges) == len(g.edges)
    phases = list(range(1, d // 2 + 1))
    if d % 2:
        phases.append(d // 2)
    r = [1, 2 * n]
    for _ in range(1, len(phases)):
        r.append(2 * (r[-1] * prod(r) // 8))
    assert min(r[1:]) >= 2

    def sweep(j, first):
        if j == 1:
            return edges[first, first].repeat(r[j])
        second = first + 2 ** (j - 2)
        C = sweep(j - 1, first).then(edges[first, second])
        C = C.then(sweep(j - 1, second)).then(edges[second, first])
        return C.repeat(r[j] // 2)

    first = 1
    word = None
    for i, p in enumerate(phases, start=1):
        second = first + 2 ** (p - 1)
        pair = sweep(p, first).then(edges[first, second])
        pair = pair.then(sweep(p, second)).then(edges[second, first])
        phase = pair.repeat(r[i] // 2)
        assert phase.breaks == 0 and phase.length >= r[i] * prod(r[1:p + 1])
        if word is None:
            word = phase
        else:
            if strong:
                word = word.then(edges[word.end, first])
            word = word.then(phase)
        first += 2 ** p
    assert word.breaks == (0 if strong else len(phases) - 1)
    assert word.need[0] <= 4 * r[1] + len(phases) - 1 and not any(word.need[1:])
    if strong and d == 4:
        m, t = r[1:]
        assert word.length == m * (m + 1) + 1 + t * (t * (m + 1) + 1)
        assert word.change == (-m - 1, 0, m * (m + 1) - t, 0)
    return word.length


def run_part_two():
    print("\n=== Part II: Sharp Fibonacci Bound for Counter Systems & VASS ===")
    F, G = 1, 1
    for d in range(1, 8):
        for strong in (False, True):
            g = extremal_vass(d, strong)
            assert all(max(map(abs, v)) <= 1 for _, _, v, _ in g.edges)
            if strong:
                assert list(_edge_sccs(g, set(g.labels))) == [set(g.labels)]
            deg = exact_polynomial_degree(g)
            assert deg == G, (d, strong, deg, G)
        print(f"[PASS] d = {d}: strongly connected unit-increment VASS ({len(g.edges)} edges), exact degree = f_{d+1} = {G}")
        F, G = G, F + G

    assert verify_extremal_witness(4, 2, True) == 105
    print("[PASS] Figure 1 (d = 4, m = 4): exact 105 feasible steps from initial stock 17")

    for n in (2, 8, 100):
        for d in range(2, 17):
            len_strong = verify_extremal_witness(d, n, True)
            len_multi = verify_extremal_witness(d, n, False)
            assert len_strong - len_multi == (d + 1) // 2 - 1
        print(f"[PASS] Compressed witnesses verified for d = 2..16 at n = {n} (d = 16 strong length: {len_strong.bit_length()} bits)")


if __name__ == "__main__":
    run_part_one()
    run_part_two()
    print("\nALL CHECKS PASSED.")
