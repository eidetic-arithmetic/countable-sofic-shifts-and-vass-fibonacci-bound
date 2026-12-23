"""Direct and inverse local rules for When Three Marks Multiply.

No graph solver or expansion of the square is needed. The position of an
input in the finite part of the square is found by prefix sums, and the
inverse uses binary search. All large integers are exact.

A pattern is a cycle whose entries are variable indices or None. A sparse
input on a component is a tuple of (position, index) pairs with strictly
increasing integer positions. All other symbols are its blank background.
"""
from math import isqrt


def patterns(n, equations):
    """Compile signed product lists to cycles, then add a private cycle per unknown.

    equations is an iterable of lists of (integer coefficient, j, k) terms.
    Each list specifies the quadratic sum of coefficient*x[j]*x[k].
    """
    used = set()
    def pad(row):
        while len(row) < 7 or len(row) in used:
            row.append(None)
        used.add(len(row))
        return tuple(row)
    result = []
    for equation in equations:
        row = []
        for a, j, k in equation:
            assert 0 <= j < n and 0 <= k < n
            row += ([j, None, k, None, None] if a > 0 else [j, k, None, None])*abs(a)
        result.append(pad(row))
    return result+[pad([j]) for j in range(n)]


def square_number(t, u):
    """Zero based index of (t,u) in order of maximum, then lexicographic order."""
    q = max(t, u)
    return (q-1)**2+(t-1 if t < q else q-1+u-1)


def square_pair(n):
    q = 1+isqrt(n)
    j = n-(q-1)**2
    return (j+1, q) if j < q-1 else (q, j-q+2)


class Component:
    """One source background, one quadratic form and its m-fold part of the rule."""
    def __init__(self, pattern, x, k):
        self.pattern = tuple(pattern)
        self.x = tuple(x)
        self.m = m = len(pattern)
        assert m >= 7 and k >= 0 and x and min(x) >= 1
        self.L = L = sum(x)
        self.A = A = 8*L+2
        self.D = (20+m)*L
        self.radius = 6*self.D
        self.s = s = tuple(0 if j is None else x[j] for j in pattern)
        self.d = d = tuple(s[i]-s[(i+1) % m] for i in range(m))
        if sum(a*s[(i+2) % m] for i, a in enumerate(d)) != k:
            raise ValueError('quadratic equation not satisfied')
        self.k = k
        self.base = [0]
        for i in range(m):
            count = self.count(i, A+d[i])
            self.base.append(self.base[-1]+count)
        assert self.base[-1]+k == m*A*A

    def runs(self, i):
        """Multiplicity of pair lifts in consecutive intervals of output distances."""
        a, b = self.pattern[i], self.pattern[(i+1) % self.m]
        lo = 1
        for j, width in enumerate(self.x):
            yield lo, width, 1+int(a == j)-int(b == j)
            lo += width

    def pair_output(self, i, t):
        """H_i(t) in the direct construction."""
        assert t > 0
        if t > self.L+self.d[i]:
            return t-self.d[i]
        for lo, width, copies in self.runs(i):
            if t <= width*copies:
                return lo+(t-1)//copies
            t -= width*copies
        raise AssertionError('missing input pair')

    def pair_inputs(self, i, h):
        """Every t with H_i(t)=h, including the possibility of none."""
        assert h > 0
        if h > self.L:
            return (h+self.d[i],)
        start = 1
        for lo, width, copies in self.runs(i):
            if h < lo+width:
                first = start+(h-lo)*copies
                return tuple(range(first, first+copies))
            start += width*copies
        raise AssertionError('missing output distance')

    def prefix(self, i, t):
        """Sum of H_i(1),...,H_i(t), without expanding the copies."""
        acc = 0
        for lo, width, copies in self.runs(i):
            if not copies:
                continue
            used = min(t, width*copies)
            q, r = divmod(used, copies)
            acc += copies*(q*(2*lo+q-1)//2) + r*(lo+q)
            t -= used
            if not t:
                break
        return acc+t*(2*self.L+t+1)//2

    def count(self, i, t):
        """Number assigned to the square through first input gap t for type i."""
        assert 0 <= t <= self.A+self.d[i]
        return (t*(self.A+self.d[(i+1) % self.m]+self.d[i])
                - t*(t+1)//2+self.prefix(i, t))

    def delta(self, i, t):
        return t-self.d[i]-self.pair_output(i, t)

    def direct(self, points):
        """Output positions over one component. Caller supplies a legal configuration."""
        if not points:
            return ()
        p, i = points[0]
        out = p+self.s[i]
        if len(points) == 1:
            return (out,)
        q, j = points[1]
        t = q-p
        assert t > 0
        if len(points) == 2:
            assert j == (i+1) % self.m
            return out, out+self.pair_output(i, t)
        assert len(points) == 3
        r, l = points[2]
        u = r-q
        assert u > 0
        if i == j == l == 0:
            num = square_number(t, u)
            assert 0 <= num < self.k
            rank = self.base[-1]+num
        else:
            assert j == (i+1) % self.m and l == (j+1) % self.m
            h = self.pair_output(i, t)
            b = self.pair_output(j, u)+self.delta(i, t)
            if h > self.A or b > self.A:
                assert min(h, b) >= 1
                return out, out+h, out+h+b
            rank = self.base[i]+self.count(i, t-1)+u-1
            assert self.base[i] <= rank < self.base[i+1]
        h, b = divmod(rank % (self.A**2), self.A)
        return out, out+h+1, out+h+b+2

    def read(self, window):
        """One output bit from input coordinates in [-radius,radius], centre zero."""
        groups = []
        for p, i in window:
            if abs(p) > self.radius:
                continue
            if not groups or p-groups[-1][-1][0] > self.D:
                groups.append([])
            groups[-1].append((p, i))
        return int(any(0 in self.direct(G) for G in groups
                       if G[-1][0] >= -2*self.D and G[0][0] <= 2*self.D))

    def from_rank(self, rank):
        """(initial index, first distance, second distance, exceptional flag)."""
        if rank >= self.base[-1]:
            k = rank-self.base[-1]
            assert 0 <= k < self.k
            return 0, *square_pair(k), True
        i = next(i for i in range(self.m) if rank < self.base[i+1])
        rank -= self.base[i]
        lo, hi = 1, self.A+self.d[i]
        while lo < hi:
            t = (lo+hi)//2
            if self.count(i, t) > rank:
                hi = t
            else:
                lo = t+1
        return i, lo, rank-self.count(i, lo-1)+1, False

    def lifts(self, target):
        """Generate all preimages on this background, in absolute coordinates."""
        if not target:
            yield ()
            return
        if len(target) == 1:
            for i in range(self.m):
                yield ((target[0]-self.s[i], i),)
            return
        h = target[1]-target[0]
        if len(target) == 2:
            for i in range(self.m):
                p = target[0]-self.s[i]
                for t in self.pair_inputs(i, h):
                    yield ((p, i), (p+t, (i+1) % self.m))
            return
        assert len(target) == 3
        b = target[2]-target[1]
        def source(i, t, u, exceptional=False):
            p = target[0]-self.s[i]
            return ((p, i), (p+t, 0 if exceptional else (i+1) % self.m),
                    (p+t+u, 0 if exceptional else (i+2) % self.m))
        if h <= self.A and b <= self.A:
            for q in range(self.m):
                r = q*self.A**2+(h-1)*self.A+b-1
                yield source(*self.from_rank(r))
        else:
            for i in range(self.m):
                for t in self.pair_inputs(i, h):
                    for u in self.pair_inputs((i+1) % self.m, b-self.delta(i, t)):
                        yield source(i, t, u)


class Rule:
    """All cycles plus isolated periodic points. Inputs are (background, sparse marks)."""
    def __init__(self, cycles, x, k):
        assert len(cycles) == len(k)
        self.components = [Component(row, x, n) for row, n in zip(cycles, k)]
        self.M = sum(len(row) for row in cycles)
        self.radius = max(c.radius for c in self.components)

    def lifts(self, target):
        for i, c in enumerate(self.components):
            for points in c.lifts(target):
                yield i, points
        if not target:
            for i in range(len(self.components), self.M):
                yield i, ()

    def direct(self, config):
        i, points = config
        if i >= len(self.components):
            assert not points and i < self.M
            return ()
        return self.components[i].direct(points)

    def read(self, background, window):
        return (0 if background >= len(self.components) else
                self.components[background].read(window))

