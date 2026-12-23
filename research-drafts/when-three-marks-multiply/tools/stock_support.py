"""Exact test for a bounded account price, from the two-end theorem.

Supply an Accounts instance from tools.stock_matrices. Only the supports of
nonnegative prices matter. This reference implementation uses rational
simplex with Bland's rule. The reduction has polynomial size and number
of LP calls. The pivot rule here, chosen for ease of checking, does not
carry a polynomial running time guarantee.
"""
from fractions import Fraction
from math import lcm


def support(columns, constraints):
    """Largest support of x >= 0 with Ax=0, witnessed by integer x.

    Each row of A is a dictionary keyed by column names. Write x_i
    as u_i+s_i, u_i<=1. Maximize sum u_i. A simultaneous optimum
    has u_i=1 everywhere x_i can be positive, by adding and scaling.
    """
    idx = {c: i for i, c in enumerate(columns)}
    n = len(idx)
    # Each basic variable b has formula beta + sum_j coeff[j] * x_j.
    basic = {}
    def add_row(rhs, row):
        basic[2*n+len(basic)] = (Fraction(rhs), row)
    for row in constraints:
        coef = {idx[c]+k: Fraction(v) for c, v in row.items() if v for k in (0, n)}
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
            y = out.get(j, 0)+f*a
            if y:
                out[j] = y
            else:
                out.pop(j, None)
        return b+rhs*f, out

    while any(y > 0 for y in cost[1].values()):
        entering = min(j for j, y in cost[1].items() if y > 0)
        _, leaving = min((-b/row[entering], j) for j, (b, row) in basic.items()
                         if row.get(entering, 0) < 0)
        b, row = basic.pop(leaving)
        inv = 1/row[entering]
        pivot = {j: -a*inv for j, a in row.items() if j != entering}
        pivot[leaving] = inv
        rhs = -b*inv
        for j, eq in basic.items():
            basic[j] = substitute(eq, entering, rhs, pivot)
        cost = substitute(cost, entering, rhs, pivot)
        basic[entering] = rhs, pivot
    assert all(v[0] >= 0 for v in basic.values())
    value = {i: v[0] for i, v in basic.items()}
    x = {c: value.get(i, 0)+value.get(n+i, 0) for c, i in idx.items()}
    assert cost[0] == sum(v > 0 for v in x.values())
    scale = lcm(*(v.denominator for v in x.values()))
    out = {c: int(v*scale) for c, v in x.items() if v}
    assert all(sum(a*out.get(c, 0) for c, a in row.items()) == 0 for row in constraints)
    return out


def components(g, E):
    """Strong components returned as sets of their internal edge labels."""
    points = {q for t in E for q in g.edges[t][:2]}
    forward = {u: {u} for u in points}
    for t in E:
        u, v = g.edges[t][:2]
        forward[u].add(v)
    for w in points:
        for u in points:
            if w in forward[u]:
                forward[u].update(forward[w])
    unseen = points.copy()
    while unseen:
        u = next(iter(unseen))
        block = {v for v in forward[u] if u in forward[v]}
        unseen -= block
        A = {t for t in E if set(g.edges[t][:2]) <= block}
        if A:
            yield A


def flow(g, E):
    for v in dict.fromkeys(u for t in sorted(E) for u in g.edges[t][:2]):
        yield {t: int(g.edges[t][0] == v)-int(g.edges[t][1] == v) for t in E}


def delta(g, E, i, sign=1):
    return {t: sign*g.edges[t][2][i] for t in E}


def total(g, E, Z):
    rows = list(flow(g, E))
    names = sorted(E)
    for i in range(len(g.a)):
        eq = delta(g, E, i)
        if i not in Z:
            if not g.a[i]:
                names.append(('X', i))
                eq['X', i] = 1
            if not g.z[i]:
                names.append(('Y', i))
                eq['Y', i] = -1
        rows.append(eq)
    for A in components(g, E):
        for i in sorted(Z):
            rows.append(delta(g, A, i))
    return support(names, rows)


def enlarge(g, E, Z, initial, sign):
    P = set(initial)
    while True:
        extra = set()
        todo = list(components(g, E))
        while todo:
            A = todo.pop()
            rows = list(flow(g, A))
            names = sorted(A)
            for i in range(len(g.a)):
                if i in P:
                    continue
                eq = delta(g, A, i, sign)
                if i not in Z:
                    names.append(('change', i))
                    eq['change', i] = -1
                rows.append(eq)
            sol = support(names, rows)
            K = A.intersection(sol)
            if K != A:
                todo.extend(components(g, K))
            else:
                extra.update(i for i in range(len(g.a)) if ('change', i) in sol)
        if not (extra-P):
            return P
        P.update(extra)


def bounded(g, trace=None):
    """True iff J_N is bounded. Optionally pass an empty list for a trace."""
    E = {t for t in g.labels if not g.edges[t][3]}
    Z = set()
    while E:
        sol = total(g, E, Z)
        K = E.intersection(sol)
        if K != E:
            if trace is not None:
                trace.append(('delete', sorted(E-K)))
            E = K
            continue
        coords = set(range(len(g.a)))
        P = enlarge(g, E, Z, {i for i in coords if ('X', i) in sol}, 1)
        Q = enlarge(g, E, Z, {i for i in coords if ('Y', i) in sol}, -1)
        forced = coords-(P & Q)-Z
        if trace is not None:
            trace.append(('supports', sorted(P), sorted(Q), sorted(forced)))
        if not forced:
            return True
        Z.update(forced)
    return False


def degree(g, trace=None):
    """Return s if J_N = Theta(N**(1/s)), None for O(log(2+N)).

    Call bounded(g) to separate bounded growth from divergent logarithmic
    or slower growth. A trace lists the critical levels, retained edges
    and newly bounded stocks at each level. Free-at-both-ends stocks are
    dropped as they have no price consequence.
    """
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
        for sign in ('-', '+'):
            names.extend((sign, t) for t in sorted(E))
            rows.extend({(sign, t): v for t, v in row.items()} for row in flow(g, E))
        for i in active:
            left = {('-', t): g.edges[t][2][i] for t in E}
            right = {('+', t): g.edges[t][2][i] for t in E}
            if i not in b:
                if not g.a[i]:
                    names.append(('X', i))
                    left['X', i] = 1
                if not g.z[i]:
                    names.append(('Y', i))
                    right['Y', i] = -1
                names.append(('M', i))
                left['M', i] = -1
                right['M', i] = 1
            else:
                layer = max(j for j in history if j <= level-b[i])
                for A in history[layer]:
                    for sign in ('-', '+'):
                        rows.append({(sign, t): g.edges[t][2][i] for t in E & A})
            rows.extend([left, right])
        sol = support(names, rows)
        K = {t for t in E if ('-', t) in sol or ('+', t) in sol}
        new = [i for i in active if i not in b and ('M', i) not in sol]
        if trace is not None:
            trace.append((level, sorted(K), new))
        if not K:
            return level
        if level == 1 or K != E:
            history[level] = list(components(g, K))
        E = K
        b.update({i: level for i in new})
        later = [p+j for p in b.values() for j in history if p+j > level]
        if not later:
            return None
        level = min(later)
