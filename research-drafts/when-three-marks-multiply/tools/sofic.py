"""Conjugacy test for countable two-sided sofic shifts.

Use labelled([(source, label, target), ...]) for hidden-state graphs.
Use edge_shift([(source, target), ...]) for distinct edge letters.
An iterable may repeat edges. Vertices and letters must be hashable.
Both functions discard parts off bi-infinite paths. A ValueError means
the presented shift is uncountable. See edition/sections/sofic*.tex.

solve(X,Y) returns a table bijection and the integral boundary multiplier
in the coordinates of Y, or None. This proves existence, without searching
for local rules. Requires Python 3.10+ and SymPy 1.14.
"""
from collections import Counter, defaultdict, deque
from math import gcd, lcm
from itertools import product
from functools import lru_cache
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_decomp


def distinct(xs):
    return tuple(dict.fromkeys(xs))


def trim(edges):
    """Keep the edges on bi-infinite paths. Do not merge equal labels."""
    edges = list(edges)
    while True:
        active = {u for u, _, v in edges} & {v for u, _, v in edges}
        new = [(u, a, v) for u, a, v in edges if u in active and v in active]
        if len(new) == len(edges):
            return new
        edges = new


def recurrent(edges):
    """Check countability on a right-resolving or distinct-edge graph."""
    graph = defaultdict(list)
    for u, a, v in edges:
        graph[u].append((a, v))

    def reachable(i):
        seen, stack = {i}, [i]
        while stack:
            for _, v in graph[stack.pop()]:
                if v not in seen:
                    stack.append(v)
                    seen.add(v)
        return seen
    reach = {u: reachable(u) for u in graph}
    succ = {}
    for u in graph:
        internal = [(a, v) for a, v in graph[u] if u in reach[v]]
        if len(internal) > 1:
            raise ValueError('Uncountable shift')
        if internal:
            succ[u] = internal[0]
    return succ


def resolve(edges):
    """Reachable sets of vertices after a word, starting at the full set."""
    graph = defaultdict(list)
    for u, a, v in edges:
        graph[u].append((a, v))
    start = frozenset(graph)
    result, todo, seen = [], deque([start]), {start}
    while todo:
        states = todo.popleft()
        letters = defaultdict(set)
        for u in states:
            for a, v in graph[u]:
                letters[a].add(v)
        for a, targets in letters.items():
            t = frozenset(targets)
            result.append((states, a, t))
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return trim(result)


def phase_word(succ, start):
    u, seq = start, []
    while True:
        a, u = succ[u]
        seq.append(a)
        if u == start:
            break
    for j in range(1, len(seq)+1):
        if all(seq[i] == seq[i % j] for i in range(len(seq))) and len(seq) % j == 0:
            return tuple(seq[:j])


def cycle(perm, i):
    u = i
    while True:
        yield u
        u = perm[u]
        if u == i:
            break


class Table:
    """Contracted algebra. Basis coefficients are tuples. -1 is a zero product."""
    def __init__(self, ends, tau, mul, names):
        self.ends = list(ends)
        self.tau = tuple(tau)
        self.names = list(names)
        self.n = len(ends)
        self.basis = range(self.n)
        self.unit = tuple(int(i == a == b) for i, (a, b) in enumerate(ends))
        self.rad = tuple(i for i in self.basis if not self.unit[i])
        self.mul = dict(mul)
        assert set(self.tau) == set(self.basis)
        for i in self.basis:
            a, b = self.ends[i]
            assert self.mul[a, i] == self.mul[i, b] == i
            assert self.ends[tau[i]] == (tau[a], tau[b])
        for (i, j), k in self.mul.items():
            assert self.mul[tau[i], tau[j]] == tau[k]
        self.degree = [0]*self.n
        power, h = set(self.rad), 0
        while power:
            h += 1
            for i in power:
                self.degree[i] = h
            nxt = {c for (i, j), c in self.mul.items() if i in power and not self.unit[j]}
            assert nxt < power
            power = nxt
        self.height = h
        self.step = self.unit
        self.data = {}

    def dot(self, a, b):
        z = [0]*self.n
        for (i, j), k in self.mul.items():
            z[k] += a[i]*b[j]
        return tuple(z)

    def shift(self, a):
        z = [0]*self.n
        for i, j in enumerate(self.tau):
            z[j] = a[i]
        return tuple(z)

    def inv(self, u):
        r = tuple(i-j for i, j in zip(self.unit, u))
        z = self.unit
        for _ in range(self.height):
            z = tuple(a+b for a, b in zip(self.unit, self.dot(r, z)))
        assert self.dot(z, u) == self.dot(u, z) == self.unit
        return z

    def signature(self):
        # Necessary conditions for the image of each class.
        left, right, fact = [Counter() for _ in self.basis], [Counter() for _ in self.basis], [Counter() for _ in self.basis]
        for (i, j), k in self.mul.items():
            a, b, c = self.degree[i], self.degree[j], self.degree[k]
            left[i][b, c] += 1
            right[j][a, c] += 1
            fact[k][a, b] += 1
        result = []
        for i in self.basis:
            orb = list(cycle(self.tau, i))
            early = sum(self.step[k] for k in orb) if self.degree[i] == 1 else 0
            result.append((self.degree[i], len(orb), early) +
                          tuple(tuple(sorted(A[i].items())) for A in (left, right, fact)))
        return result


def empty():
    return Table([], (), {}, [])


def edge_shift(graph):
    """Polynomial-size phase record via recurrent rows after transient delay."""
    edges = trim([(u, i, v) for i, (u, v) in enumerate(graph)])
    if not edges:
        return empty()
    succ = recurrent(edges)
    verts = {u: i for i, u in enumerate(distinct(u for u, a, v in edges))}
    active = list(succ)
    n = len(verts)
    graph = defaultdict(list)
    A = Matrix.zeros(n)
    for u, _, v in edges:
        A[verts[u], verts[v]] += 1
        graph[u].append(v)
    ids = [verts[u] for u in active]
    Ak = A**n
    C = Ak.extract(ids, ids)
    S = (Ak*A).extract(ids, ids)*C.inv()
    rho = tuple(active.index(succ[u][1]) for u in active)
    per = [len(list(cycle(rho, i))) for i in range(len(ids))]

    def reaches(i, j):
        mod = gcd(per[i], per[j])
        start = (active[i], 0)
        todo, seen = [start], {start}
        while todo:
            u, r = todo.pop()
            for v in graph[u]:
                new = v, (r+1) % mod
                if new not in seen:
                    todo.append(new)
                    seen.add(new)
        return (active[j], 0) in seen

    phases = range(len(active))
    ends = [(i, i) for i in phases]
    ends += [(i, j) for i in phases for j in phases if i != j and reaches(i, j)]
    idx = {e: k for k, e in enumerate(ends)}
    mul = {(i, j): idx[a, d] for i, (a, b) in enumerate(ends)
           for j, (c, d) in enumerate(ends) if b == c}
    tau = tuple(idx[rho.index(a), rho.index(b)] for a, b in ends)
    X = Table(ends, tau, mul, [(active[i], active[j]) for i, j in ends])
    X.step = tuple(int(S[i, rho[j]]) for i, j in ends)
    for i, j in product(phases, repeat=2):
        assert S[i, rho[j]] == (X.step[idx[i, j]] if (i, j) in idx else 0)
    X.inv(X.step)
    X.data = dict(recurrent=active, matrix=S, permutation=rho)
    return X

def labelled(graph, *, audit=0):
    """General procedure. Counts distinct words by Boolean path relations.

    audit chooses how many additional one-step recurrences to verify after
    the proved bound. The construction can be exponential. For distinct edge
    symbols edge_shift has a polynomial-size construction instead.
    """
    edges = trim(distinct(tuple(e) for e in graph))
    if not edges:
        return empty()
    det = resolve(edges)
    succ = recurrent(det)
    P = sorted(set(phase_word(succ, u) for u in succ), key=lambda w: (len(w), repr(w)))
    Pid = {p: i for i, p in enumerate(P)}
    letters = distinct(a for _, a, _ in edges)
    vertices = distinct(u for u, a, v in edges)
    L = {a: [0]*len(vertices) for a in letters}
    for u, a, v in edges:
        L[a][vertices.index(u)] |= 1 << vertices.index(v)
    L = {a: tuple(R) for a, R in L.items()}
    I = tuple(1 << i for i in range(len(vertices)))

    @lru_cache(None)
    def mul(A, B):
        result = []
        for mask in A:
            dest = 0
            while mask:
                bit = mask & -mask
                dest |= B[bit.bit_length()-1]
                mask -= bit
            result.append(dest)
        return tuple(result)

    def word(w):
        r = I
        for a in w:
            r = mul(r, L[a])
        return r

    def stable(p):
        rel = word(p)
        r, k, seen = rel, 1, set()
        while r not in seen:
            if mul(r, r) == r:
                return len(p)*k, r
            seen.add(r)
            r = mul(rel, r)
            k += 1
        raise AssertionError('finite powers must include an idempotent')
    lag, E = zip(*(stable(p) for p in P))
    M = lcm(*lag)

    @lru_cache(None)
    def suffix(q, offset):
        # Complete a word ending at this residue with the corresponding tail.
        p = P[q]
        return mul(word(p[i % len(p)] for i in range(offset, M)), E[q])

    # Enumerate each buffered triple using one actual representative.
    rep = {}
    for p, _ in enumerate(P):
        todo = deque([(E[p], 0, ())])
        seen = {(E[p], 0)}
        while todo:
            r, m, w = todo.popleft()
            if not m:
                for q in range(len(P)):
                    u = mul(r, E[q])
                    if any(u):
                        rep.setdefault((p, u, q), w)
            for a in letters:
                z = mul(r, L[a])
                k = (m+1) % M
                if any(z) and (z, k) not in seen:
                    todo.append((z, k, w+(a,)))
                    seen.add((z, k))
    raw = list(rep)
    left = {p: [a for i, a, j in raw if j == p] for p in range(len(P))}
    right = {p: [a for i, a, j in raw if i == p] for p in range(len(P))}
    key, reps, by_test = {}, [], {}
    identities = [(p, e, p) for p, e in enumerate(E)]
    for triple in identities+raw:
        p, r, q = triple
        tests = tuple(any(mul(mul(a, r), b)) for a in left[p] for b in right[q])
        h = (p, tests, q)
        if h not in by_test:
            by_test[h] = len(reps)
            reps.append(triple)
        key[triple] = by_test[h]
    def translate(t):
        p, _, q = t
        a = Pid[P[p][-1:] + P[p][:-1]]
        b = Pid[P[q][-1:] + P[q][:-1]]
        # The chosen middle word now starts at site 1.
        r = mul(E[a], L[P[a][0]])
        r = mul(r, word(rep[t]))
        return key[a, mul(r, suffix(b, 1 % M)), b]
    tau = tuple(map(translate, reps))
    table = {}
    for i, (p, r, q) in enumerate(reps):
        for j, (s, t, u) in enumerate(reps):
            if q == s:
                z = mul(r, t)
                if any(z):
                    table[i, j] = key[p, z, u]
    ends = [(p, q) for p, r, q in reps]
    names = [(P[p], rep[t], P[q]) for t in reps for p, _, q in [t]]
    X = Table(ends, tau, table, names)
    d = 3*M
    B = 2*d*len(set(u for u, _, v in det))
    n = (B+2)*(X.height+1)

    @lru_cache(None)
    def advance(r):
        return Counter(z for a in letters if any(z := mul(r, L[a])))

    # Each middle word updates a single relation, regardless of how many
    # hidden paths it admits. The endpoints have absolute phases.
    def counts():
        states = [Counter({r: 1}) for r in E]
        for length in range(n-2*d+2+audit):
            if length >= n-2*d:
                z = [0]*X.n
                for p, row in enumerate(states):
                    for r, weight in row.items():
                        for q in range(len(P)):
                            t = mul(r, suffix(q, length % M))
                            if any(t):
                                z[key[p, t, q]] += weight
                yield tuple(z)
            new = []
            for row in states:
                nxt = Counter()
                for r, weight in row.items():
                    for z, t in advance(r).items():
                        nxt[z] += weight*t
                new.append(nxt)
            states = new
    if n < 2*d:  # inequality is automatic on a nonempty graph
        raise AssertionError('not enough space between cuts')
    it = counts()
    first, second = next(it), next(it)
    X.step = X.dot(second, X.inv(X.shift(first)))
    X.inv(X.step)
    for later in it:
        assert X.dot(X.step, X.shift(second)) == later
        second = later
    X.data = dict(periodic=P, raw=len(rep), lag=M, d=d, B=B, threshold=n,
                  counts=first, audit=audit)
    return X


def matches(X, Y):
    """Search multiplication- and translation-preserving identifications.

    Ignore matches impossible already at height one (orbit sums).
    """
    if X.n != Y.n:
        return
    signs, targets = X.signature(), Y.signature()
    if Counter(signs) != Counter(targets):
        return
    bins = defaultdict(list)
    for j, s in enumerate(targets):
        bins[s].append(j)
    # Periodic phases and height-one classes generate the table.
    order = sorted([i for i in X.basis if X.degree[i] <= 1],
                   key=lambda i: (len(bins[signs[i]]), X.degree[i]))

    def extend(used, src, tgt):
        pairs, inv = dict(used), {j: i for i, j in used.items()}
        todo = [(src, tgt)]
        while todo:
            i, j = todo.pop()
            if i == -1 or j == -1:
                if i != j:
                    return
            elif i in pairs:
                if pairs[i] != j:
                    return
            else:
                if j in inv or signs[i] != targets[j]:
                    return
                pairs[i] = j
                inv[j] = i
                todo.append((X.tau[i], Y.tau[j]))
                todo.extend(zip(X.ends[i], Y.ends[j]))
                for a, b in pairs.items():
                    todo.append((X.mul.get((a, i), -1), Y.mul.get((b, j), -1)))
                    todo.append((X.mul.get((i, a), -1), Y.mul.get((j, b), -1)))
        return pairs

    stack = [{}]
    while stack:
        pairs = stack.pop()
        if len(pairs) == X.n:
            yield tuple(pairs[i] for i in X.basis)
            continue
        i = next(i for i in order if i not in pairs)
        for j in reversed(bins[signs[i]]):
            p = extend(pairs, i, j)
            if p is not None:
                stack.append(p)


def integer_solution(columns, rhs):
    """Solve Ax=b in integers, returning a point or None."""
    if not any(rhs):
        return [0]*len(columns)
    if not columns:
        return None
    A = Matrix(columns).T
    D, U, V = smith_normal_decomp(A, domain=ZZ)
    assert D == U*A*V
    b = U*Matrix(rhs)
    z = Matrix.zeros(A.cols, 1)
    for i, u in enumerate(b):
        if i >= A.cols or not D[i, i]:
            if u:
                return None
        else:
            if u % D[i, i]:
                return None
            z[i] = u // D[i, i]
    x = V*z
    assert A*x == Matrix(rhs)
    return list(map(int, x))


def permute(u, perm):
    out = [0]*len(u)
    for i, j in enumerate(perm):
        out[j] = u[i]
    return tuple(out)


def boundary(X, Y, perm):
    """Solve N_Y * tau(R) = R * N_X in the coordinates of Y."""
    nx = permute(X.step, perm)
    ny = Y.step
    columns = []
    for i in Y.rad:
        z = tuple(int(j == i) for j in Y.basis)
        lhs = Y.dot(ny, Y.shift(z))
        rhs = Y.dot(z, nx)
        columns.append([lhs[k]-rhs[k] for k in Y.rad])
    z = integer_solution(columns, [nx[i]-ny[i] for i in Y.rad])
    if z is None:
        return None
    R = list(Y.unit)
    for i, a in zip(Y.rad, z):
        R[i] = a
    R = tuple(R)
    assert Y.dot(ny, Y.shift(R)) == Y.dot(R, nx)
    return R


def certify(X, Y, witness):
    """Verify a given positive certificate independently of the search."""
    p, R = witness
    if X.n != Y.n or sorted(p) != list(Y.basis) or len(R) != Y.n:
        return False
    if any(not isinstance(r, int) or (Y.unit[i] and r != 1)
           for i, r in enumerate(R)):
        return False
    return (permute(X.unit, p) == Y.unit and
            all(p[X.tau[i]] == Y.tau[p[i]] for i in X.basis) and
            {(p[i], p[j]): p[k] for (i, j), k in X.mul.items()} == Y.mul and
            Y.dot(Y.step, Y.shift(R)) == Y.dot(R, permute(X.step, p)))


def solve(X, Y):
    """Return one certified match and boundary multiplier, or None."""
    for p in matches(X, Y):
        R = boundary(X, Y, p)
        if R is not None:
            assert certify(X, Y, (p, R))
            return p, R
    return None


def terminals(X):
    """Classes with no possible further disturbance to either side."""
    active = set()
    for (a, b) in X.mul:
        if not X.unit[a] and not X.unit[b]:
            active.update([a, b])
    return sorted(set(X.rad) - active)


def units_of_change(X):
    """Columns of the additive operator z -> N tau(z)-zN."""
    cols = {}
    for j in X.rad:
        z = tuple(int(i == j) for i in X.basis)
        plus = X.dot(X.step, X.shift(z))
        minus = X.dot(z, X.step)
        cols[j] = {i: plus[i]-minus[i] for i in X.rad if plus[i] != minus[i]}
    return cols


def surjunctive(X):
    """Return ('weights', lambda) or ('delete', (z, D)) of Theorem K22a.

    On failure D is nonnegative and its tau-cycle sums count deleted orbits.
    On success the functional is positive on terminal classes. All outputs
    use integers, with omitted coefficients zero.
    """
    from .stock_support import support
    term = set(terminals(X))
    cols = units_of_change(X)
    rel = [(i, 1) for i in X.rad] + [(i, -1) for i in X.rad if i not in term]
    rows = [{(i, sign): sign*a for i, a in col.items()
             for sign in ([1] if i in term else [1, -1])} for col in cols.values()]
    w = support(rel, rows)
    if all((i, 1) in w for i in term):
        weights = {i: w.get((i, 1), 0)-w.get((i, -1), 0) for i in X.rad}
        assert all(weights[i] > 0 for i in term)
        assert all(sum(weights[i]*a for i, a in col.items()) == 0 for col in cols.values())
        return 'weights', {i: a for i, a in weights.items() if a}
    names = [(i, sign) for i in X.rad for sign in [1, -1]] + [(i, 0) for i in sorted(term)]
    rows = []
    for i in X.rad:
        row = {(j, sign): sign*col[i] for j, col in cols.items() if i in col for sign in (1, -1)}
        if i in term:
            row[i, 0] = -1
        rows.append(row)
    w = support(names, rows)
    z = {i: w.get((i, 1), 0)-w.get((i, -1), 0) for i in X.rad}
    d = {i: sum(z[j]*col.get(i, 0) for j, col in cols.items()) for i in X.rad}
    assert any(d.values())
    assert all(d[i] >= 0 and (not d[i] or (i in term and X.degree[i] >= 2)) for i in X.rad)
    return 'delete', ({i: a for i, a in z.items() if a}, {i: a for i, a in d.items() if a})



def divisions(X):
    """Yield (b, parts) for the finite list of divisions in K31.

    Encode a successful test by side, added class AND resulting product.
    Thus exact cover here tests the products, not just possible additions.
    """
    tests = {i: set() for i in X.rad}
    for (a, b), c in X.mul.items():
        if a in tests and b in tests:
            tests[a].add((1, b, c))
            tests[b].add((0, a, c))
    for b, adds in tests.items():
        if not adds:
            yield b, (b, b)
            continue
        if len(adds) == 1:
            continue
        by_test = defaultdict(list)
        for i, part in tests.items():
            if X.ends[b] == X.ends[i] and part < adds:
                for probe in part:
                    by_test[probe].append(i)
        stack = [(adds, ())]
        while stack:
            left, used = stack.pop()
            if not left:
                assert len(used) > 1
                yield b, tuple(sorted(used))
                continue
            key = min(left, key=lambda t: (len(by_test[t]), t))
            for i in by_test[key]:
                if tests[i] <= left:
                    stack.append((left - tests[i], used + (i,)))


def change(division):
    b, parts = division
    diff = Counter(parts)
    diff[b] -= 1
    return {i: a for i, a in diff.items() if a}


def injunctive(X):
    """Decide the Moore property / injunctivity of a countable sofic shift.

    Success gives ('weights', {class: lambda}) satisfying K32. Failure gives
    ('divide', (z, uses)), with uses[(b, tuple(parts))] the positive number
    of orbits on which to make that division. All classes involved in these
    divisions have height at least two. Check N*tau(z)-z*N = sum of changes.
    Omitted coefficients are zero.
    """
    from .stock_support import support
    cols = units_of_change(X)
    parts = {d: change(d) for d in divisions(X)}
    names = [(i, s) for i in X.rad for s in [1, -1]]
    def signed(row):
        return {(i, s): s*a for i, a in row.items() for s in [1, -1]}
    rows = [signed(col) for col in cols.values()]
    rows.extend({**signed(v), d: -1} for d, v in parts.items())
    w = support(names + list(parts), rows)
    def vector(sol):
        return {i: a for i in X.rad if (a := sol.get((i, 1), 0)-sol.get((i, -1), 0))}
    if all(d in w for d in parts):
        weights = vector(w)
        price = lambda v: sum(a*weights.get(i, 0) for i, a in v.items())
        assert all(price(v) > 0 for v in parts.values())
        assert all(price(col) == 0 for col in cols.values())
        return 'weights', weights
    # The substitution argument in K33 dispenses with all height-one terms.
    high = {d: v for d, v in parts.items() if all(X.degree[i] >= 2 for i in v)}
    rows = []
    for i in X.rad:
        row = signed({j: col[i] for j, col in cols.items() if i in col})
        row.update({d: -v[i] for d, v in high.items() if i in v})
        rows.append(row)
    w = support(names+list(high), rows)
    z = vector(w)
    uses = {d: w[d] for d in high if d in w}
    assert uses and min(uses.values()) > 0
    assert all(sum(cols[j].get(i, 0)*a for j, a in z.items()) ==
               sum(high[d].get(i, 0)*a for d, a in uses.items()) for i in X.rad)
    return 'divide', (z, uses)

