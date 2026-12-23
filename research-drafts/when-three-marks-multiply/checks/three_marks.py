"""Check finite squares, both unbounded strips and window consistency."""
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.three_marks import Component, Rule, patterns, square_pair, square_number


def compare(f, y, *, windows=False):
    xs = set(f.lifts(y))
    assert len(xs) == f.M
    assert all(f.direct(x) == y for x in xs)
    if windows:
        for i, points in xs:
            check = set(y) | {x for x, _ in points} | {0, 1, -1}
            check |= {p+v for p in check for v in (-1, 0, 1, -f.radius, f.radius)}
            for centre in check:
                window = [(p-centre, j) for p, j in points if abs(p-centre) <= f.radius]
                assert f.read(i, window) == int(centre in y)
    if len(y) == 2:
        h = y[1]-y[0]
        counts = Counter((i, p[0][1]) for i, p in xs)
        for i, c in enumerate(f.components):
            color = None
            for k, n in enumerate(c.x):
                if h <= sum(c.x[:k+1]):
                    color = k
                    break
            for j in range(c.m):
                expected = 1
                if color is not None:
                    expected += (c.pattern[j] == color)-(c.pattern[(j+1) % c.m] == color)
                assert counts[i, j] == expected
    return len(xs)


def check_square(c):
    # Independently enumerate every possible input yielding the inner square.
    # A larger gap would force an output beyond the square by the strip law.
    tally = Counter()
    extra = Counter()
    for i in range(c.m):
        for t in range(1, c.A+c.L+1):
            for u in range(1, c.A+5*c.L+1):
                a, b, d = c.direct(((0, i), (t, (i+1) % c.m), (t+u, (i+2) % c.m)))
                h, k = b-a, d-b
                assert min(h, k) > 0
                if max(h, k) <= c.A:
                    tally[h, k] += 1
                else:
                    extra[h, k] += 1
    for q in range(c.k):
        t, u = square_pair(q)
        a, b, d = c.direct(((0, 0), (t, 0), (t+u, 0)))
        tally[b-a, d-b] += 1
    assert len(tally) == c.A**2 and set(tally.values()) == {c.m}
    assert max(extra.values()) <= c.m
    # Both unbounded strips eventually take one lift per remaining index.
    for i in range(c.m):
        expanded = [h for h in range(1, c.A+1)
                    for _ in range(len(c.pair_inputs(i, h)))]
        assert c.prefix(i, len(expanded)) == sum(expanded)
        for t in range(1, len(expanded)+1):
            assert c.pair_output(i, t) == expanded[t-1]
            assert c.count(i, t)-c.count(i, t-1) == c.A+c.d[(i+1) % c.m]-c.delta(i, t)
    return sum(tally.values())


def check_examples():
    for n in range(1_000):
        t, u = square_pair(n)
        assert square_number(t, u) == n and max(t, u) == 1+isqrt(n)
    E = [[(1, 0, 1)]]
    f = Rule(patterns(2, E), [2, 3], [6, 0, 0])
    assert f.M == 24
    print('2 x 3: isolated extra orbits:', f.components[0].k, 'constant degree:', f.M)
    tally = sum(check_square(c) for c in f.components)
    A = f.components[0].A
    totals = compare(f, (), windows=True)+compare(f, (-9,), windows=True)
    for h in [*range(1, A+4), 3000]:
        totals += compare(f, (0, h), windows=True)
        for b in [*range(1, A+4), 5000]:
            totals += compare(f, (0, h, h+b),
                              windows=(h in [1, 2, 8, 43, 3000] and b in [1, 3, 42, 5000]))
    print('Forward square count:', tally, 'individual lifts checked including strips:', totals)
    try:
        Rule(patterns(2, E), [2, 3], [5, 0, 0])
        raise AssertionError('incorrect isolated count accepted')
    except ValueError:
        pass
    # Equalities involving signed monomials, squares, constants and unused cycles.
    E = [[(1, 0, 1), (-1, 2, 3)], [(1, 0, 0), (1, 1, 1), (-2, 0, 1)], []]
    for x in [(2, 3, 2, 3), (3, 4, 2, 5), (1, 4, 1, 3)]:
        a, b, c, d = x
        f = Rule(patterns(4, E), x, [a*b-c*d, (a-b)**2, 0, 0, 0, 0, 0])
        for y in [(), (0,), (3, 7), (2, 4, 6), (0, 5, 9000), (0, 6000, 6001)]:
            compare(f, y, windows=True)
        print('Signed products:', x, 'degree', f.M,
              'extra counts', [c.k for c in f.components[:2]])


def huge():
    a, b = 10**25+17, 2**79+5
    f = Rule(patterns(2, [[(1, 0, 1)]]), [a, b], [a*b, 0, 0])
    A = f.components[0].A
    rng = random.Random(2014913)
    for _ in range(24):
        h, k = [rng.randint(1, 2*A) for _ in [0, 1]]
        compare(f, (0, h, h+k))
    for y in [(0, 1, 2), (0, A, 2*A), (0, 2, 4*f.radius), (0, a), (0, b)]:
        compare(f, y, windows=True)
    for n in [0, a*b//2, a*b-1]:
        t, u = square_pair(n)
        config = 0, ((0, 0), (t, 0), (t+u, 0))
        y = f.direct(config)
        assert config in set(f.lifts(y))
    print('Large product via prefix counts:', a*b, 'bits:', (a*b).bit_length())


if __name__ == '__main__':
    check_examples()
    huge()

