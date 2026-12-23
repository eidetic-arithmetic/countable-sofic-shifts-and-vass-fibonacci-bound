"""Exact pair matchings, their minimum support and the square of distances.

Use Reading([('a','b','c'), ...]) for cyclic readings. Each position in
the flattened list is a distinct input type. The output alphabet is
hashable. For the factor theorem each three-letter reading occurs once.
The constructor also allows repeated readings, with the number of copies
of a triple used as its required multiplicity (the bounded examples).

rule = Reading.hexagon().rule(Reading.hex_motions((2,0,3,0,0,0)))  # or see tests
Only the integer search needs z3. Large runs of identical matchings are
stored by length, without enumerating distances or the interior square.
"""
from collections import Counter, defaultdict
from math import isqrt
from .three_marks import square_number, square_pair


def changes(s, nxt):
    return tuple(x - s[j] for x,j in zip(s,nxt))


def colour(blocks, degree):
    """Decompose an integer regular bipartite multigraph into matching runs.

    blocks[(u,v)] is a list of (label, positive integer multiplicity).
    Each run has the longest length with its chosen edges still available.
    This is a constructive version of König's theorem using augmenting paths.
    """
    graph = defaultdict(dict)
    for (u,v), stack in blocks.items():
        if stack:
            graph[u][v] = list(stack)
    for u in graph:
        assert sum(t for stack in graph[u].values() for _,t in stack) == degree
    while degree:
        owner = {}
        def extend(u,seen):
            for v in graph[u]:
                if v not in seen:
                    seen.add(v)
                    if v not in owner or extend(owner[v],seen):
                        owner[v] = u
                        return True
            return False
        for u in graph:
            if not extend(u,set()):
                raise ValueError('no matching in the remaining support')
        keep = min(graph[u][v][-1][1] for v,u in owner.items())
        labels = []
        for v,u in owner.items():
            stack = graph[u][v]
            label, count = stack.pop()
            labels.append(label)
            if count > keep:
                stack.append((label,count - keep))
            if not stack:
                del graph[u][v]
        degree -= keep
        yield keep, tuple(sorted(labels))


class Reading:
    """One vertex. Input indices run consecutively within each cycle."""
    def __init__(self, cycles):
        self.cycles = tuple(map(tuple,cycles))
        if not self.cycles or not all(self.cycles):
            raise ValueError('need a nonempty list of nonempty cycles')
        self.letters = a = sum(self.cycles, ())
        self.n = n = len(a)
        self.indices = I = range(n)
        self.next, self.prev = [], []
        for row in self.cycles:
            start = len(self.next)
            for i in range(len(row)):
                self.next.append(start+(i+1)%len(row))
                self.prev.append(start+(i-1)%len(row))
        self.words = tuple((a[i],a[j]) for i,j in enumerate(self.next))
        self.left = tuple(a[j] for j in self.prev)
        self.right = tuple(a[self.next[j]] for j in self.next)
        self.triples = tuple(w+(r,) for w,r in zip(self.words,self.right))
        places = defaultdict(list)
        for i,w in enumerate(self.words):
            places[w].append(i)
        self.base = {w:tuple(ids) for w,ids in places.items()}
        self.endpoints = {w:self.outside(ids) for w,ids in self.base.items()}
        self.edges = {w:tuple(i for i in I if self.left[i] in L and self.right[i] in R)
                      for w,(L,R) in self.endpoints.items()}
        self.unique = len(set(self.triples)) == n

    @classmethod
    def hexagon(cls):
        return cls([range(6), reversed(range(6))])

    @classmethod
    def switch(cls):
        return cls(['cabe0cghf1dabf2djke3',range(6),reversed(range(6))])

    @classmethod
    def capped(cls,q):
        if q < 2:
            raise ValueError('cap must be at least two')
        return cls([tuple(range(4))*2] + [range(4)]*(q-2))

    @staticmethod
    def hex_motions(s, offset=0):
        # s^-_i = s^+_{i-3}+offset; the minus cycle runs from 5 down to 0.
        if len(s) != 6:
            raise ValueError('need six plus motions')
        return tuple(s)+tuple(s[(i-3)%6]+offset for i in reversed(range(6)))

    @staticmethod
    def switch_motions(x):
        return tuple(x if (2 <= i <= 6 or 12 <= i <= 16) else 0 for i in range(20)) + \
               Reading.hex_motions((x,0,x,0,0,0))

    def outside(self,indices):
        return (Counter(self.left[i] for i in indices),
                Counter(self.right[i] for i in indices))

    def price(self,s):
        return sum(s[i]*(s[self.next[j]]-s[j]) for i,j in enumerate(self.next))

    def solve(self,s):
        """Minimize the common number of exceptional distances for given motions.

        Return (B, z) with tuple keys (word, input index), or None if impossible.
        A constructive upper bound is obtained from the first feasible model.
        """
        from z3 import Int, Solver, Sum, sat, unsat
        if len(s) != self.n:
            raise ValueError('need one motion per input position')
        d = changes(s,self.next)
        model = Solver()
        z = {(w,i):Int('c_%d_%d'%(j,i))
             for j,(w,edges) in enumerate(self.edges.items()) for i in edges}
        for (w,i),var in z.items():
            if self.words[i] != w:
                model.add(var >= 0)
        for w,edges in self.edges.items():
            for side in [self.left,self.right]:
                for c in dict.fromkeys(side[i] for i in edges):
                    model.add(Sum([z[w,i] for i in edges if side[i] == c]) == 0)
        for i in self.indices:
            model.add(Sum([v for (_,j),v in z.items() if i == j]) == int(d[i]))
        def solution():
            status = model.check()
            if status == unsat:
                return None
            if status != sat:
                raise RuntimeError('integer search returned '+str(status))
            witness = model.model()
            a = {wi:witness.eval(v,model_completion=True).as_long() for wi,v in z.items()}
            return max(-a[self.words[i],i] for i in self.indices), a
        best = solution()
        if best is None:
            return None
        low = 0
        while low < best[0]:
            mid = (low+best[0])//2
            model.push()
            model.add([z[w,i] >= -mid for i,w in enumerate(self.words)])
            attempt = solution()
            model.pop()
            if attempt is None:
                low = mid+1
            else:
                best = attempt
        return best

    def lists(self,w,B,z):
        """Runs of matchings for one output word, splitting repeated endpoints."""
        if not B:
            return []
        # Endpoint a of weight m is split into m copies of degree B.
        left, right = Counter(), Counter()
        graph = defaultdict(list)
        for i in self.edges[w]:
            a,b = self.left[i], self.right[i]
            count = z.get((w,i),0)+B*(self.words[i] == w)
            if count < 0:
                raise ValueError('negative multiplicity after adding the baseline')
            while count:
                keep = min(count, B-left[a]%B, B-right[b]%B)
                graph[(a,left[a]//B),(b,right[b]//B)].append((i,keep))
                left[a] += keep
                right[b] += keep
                count -= keep
        for actual,required in zip((left,right),self.endpoints[w]):
            assert actual == Counter({a:B*b for a,b in required.items()})
        return list(colour(graph,B))

    def schedule(self,s,certificate=None):
        """Return (width, slots), with slots a run list per output word."""
        if certificate is None:
            certificate = self.solve(s)
        if certificate is None:
            raise ValueError('motions cannot be realized by matchings')
        B,z = certificate
        table = {w:self.lists(w,B,z) for w in self.base}
        self.verify(s,B,table)
        return B,table

    def verify(self,s,B,table):
        if set(table) != set(self.base):
            raise ValueError('incorrect list of output pairs')
        row = Counter()
        for w,runs in table.items():
            if sum(k for k,_ in runs) != B:
                raise ValueError('wrong total list length')
            for k,S in runs:
                if k <= 0 or self.outside(S) != self.endpoints[w]:
                    raise ValueError('incorrect matching')
                for i in S:
                    row[i] += k
        if tuple(row[i]-B for i in self.indices) != changes(s,self.next):
            raise ValueError('wrong changes at input indices')

    def rule(self,s,k=None,certificate=None):
        B,table = self.schedule(s,certificate)
        return DistanceRule(self,tuple(s),B,table,k)


def histogram(reading,runs):
    """Nonordinary index sets, counted across all output pairs and distances."""
    if not reading.unique:
        raise ValueError('the invariant here requires distinct triples')
    ordinary = set(reading.base.values())
    counts = Counter()
    for word in runs:
        for length,ids in runs[word]:
            if tuple(sorted(ids)) not in ordinary:
                counts[tuple(sorted(ids))] += length
    return counts


def surplus_classes(reading,x,e,finite=False):
    """Count classes at a single vertex of a realizable lower record, by TM26."""
    if e < 0:
        return 0
    if not reading.unique:
        raise ValueError('the partition formula requires distinct triples')
    a = [1]+[0]*e
    def add(j):
        for i in range(j,e+1):
            a[i] += a[i-j]
    for _ in range(len(set(reading.letters))+int(not finite)):
        add(1)
    for lim in [e]*(len(reading.base)+1)+list(x.values()):
        for j in range(1,min(lim,e)+1):
            add(j)
    return a[e]

class DistanceRule:
    """The local rule for a vertex, allowing additions and deletions of triples.

    Use single(i), pair(i,t), triple(i,t,u) for input representatives with
    first letter at zero. Index -1 specifies one of the added triples.
    Output = (position of first letter, word, distances) or None for blank.
    Any surplus at this vertex is sent to blank. The inverse on ordinary
    nonblank outputs is lifts(word,gaps,position=0). It yields
    (first position of input, first index, distances).
    """
    def __init__(self,reading,s,B,table,k=None):
        self.reading = a = reading
        self.B = B
        self.table = table
        a.verify(s,B,table)
        self.s = s
        self.d = changes(s,a.next)
        self.price = a.price(s)
        self.k = self.price if k is None else k
        if self.k < self.price:
            raise ValueError('shortage of input triple orbits')
        self.surplus = self.k-self.price
        self.removed = max(0,-self.k)
        self.added = max(0,self.k)
        self.T = B + max(map(abs,self.d)) + isqrt(abs(self.k)) + 1
        self.A = 3*self.T
        self.span = 5*self.T+max(map(abs,s))
        self.radius = 8*self.span
        # Split the runs at all common endpoints. No loop up to B.
        cuts = {0,B}
        for runs in table.values():
            h = 0
            for count,_ in runs:
                h += count
                cuts.add(h)
        cuts = sorted(cuts)
        self.rows = [[] for _ in a.indices]
        seen = Counter()
        pos = {w:(0,0) for w in a.base}
        for lo,hi in zip(cuts,cuts[1:]):
            slots = defaultdict(list)
            for w,runs in table.items():
                before,j = pos[w]
                while before+runs[j][0] <= lo:
                    before += runs[j][0]
                    j += 1
                pos[w] = before,j
                assert hi <= before+runs[j][0]
                for i in runs[j][1]:
                    slots[i].append(w)
            for i,words in slots.items():
                self.rows[i].append((seen[i],lo,hi,tuple(words)))
                seen[i] += (hi-lo)*len(words)
        for i in a.indices:
            assert seen[i] == B+self.d[i]
        self.cumulative = [0]
        for i in a.indices:
            self.cumulative.append(self.cumulative[-1]+self.count(i,self.A+self.d[i]))
        assert self.cumulative[-1]+self.added == a.n*self.A**2+self.surplus

    def single(self,i):
        return self.s[i], (self.reading.letters[i],), ()

    def pair(self,i,t):
        assert t >= 1
        if t > self.B+self.d[i]:
            return self.s[i], self.reading.words[i], (t-self.d[i],)
        for start,lo,hi,words in self.rows[i]:
            j,r = divmod(t-start-1,len(words))
            if 0 <= j < hi-lo:
                return self.s[i], words[r], (lo+j+1,)
        raise AssertionError('missing pair place')

    def pair_inputs(self,i,w,h):
        if h > self.B:
            if self.reading.words[i] == w:
                yield h+self.d[i]
            return
        for start,lo,hi,words in self.rows[i]:
            if lo < h <= hi:
                for r,entry in enumerate(words):
                    if w == entry:
                        yield start+(h-lo-1)*len(words)+r+1
                break

    def prefix(self,i,t):
        """Sum of the first t output distances for index i."""
        result = 0
        for start,lo,hi,words in self.rows[i]:
            if t <= start:
                break
            width = len(words)
            q,r = divmod(min(t-start,(hi-lo)*width),width)
            result += q*(2*lo+q+1)//2*width+r*(lo+q+1)
        q = max(0,t-self.B-self.d[i])
        return result+q*(2*self.B+q+1)//2

    def deleted(self,t):
        """Number of removed orbits in the first t rows at index zero."""
        a = isqrt(self.removed)
        b = self.removed - a*a
        return min(a,t)*a + min(a,t,b) + (max(0,b-a) if t>a else 0)

    def count(self,i,t):
        """Remaining input orbits in the square through first distance t."""
        assert 0 <= t <= self.A+self.d[i]
        return (t*(self.A+self.d[i]+self.d[self.reading.next[i]]) - t*(t+1)//2
                + self.prefix(i,t) - (0 if i else self.deleted(t)))

    def triple(self,i,t,u):
        a = self.reading
        assert t > 0 and u > 0
        if i == -1:
            num = square_number(t,u)
            if num >= self.added:
                raise ValueError('absent exceptional triple')
            rank = self.cumulative[-1]+num
            shift = self.s[0]
        else:
            if i == 0 and square_number(t,u) < self.removed:
                raise ValueError('deleted triple')
            j = a.next[i]
            shift,w,(h,) = self.pair(i,t)
            _,v,(base,) = self.pair(j,u)
            b = base+t-self.d[i]-h
            if h > self.A:
                assert b > 0 and w == a.words[i]
                return shift, (a.letters[i],)+v, (h,b)
            if b > self.A:
                assert v == a.words[j]
                return shift, w+(a.right[i],), (h,b)
            missing = self.deleted(t)-self.deleted(t-1) if i == 0 else 0
            rank = self.cumulative[i]+self.count(i,t-1)+u-1-missing
            assert self.cumulative[i] <= rank < self.cumulative[i+1]
        place,point = divmod(rank,self.A*self.A)
        if place >= a.n:
            return None
        h,b = divmod(point,self.A)
        return shift,a.triples[place],(h+1,b+1)

    def direct(self,i,gaps):
        if not gaps:
            return self.single(i)
        if len(gaps) == 1:
            return self.pair(i,*gaps)
        return self.triple(i,*gaps)

    def from_rank(self,rank):
        assert 0 <= rank < self.cumulative[-1]+self.added
        if rank >= self.cumulative[-1]:
            return -1, square_pair(rank-self.cumulative[-1])
        i = next(i for i in self.reading.indices if rank < self.cumulative[i+1])
        rank -= self.cumulative[i]
        lo,hi = 1,self.A+self.d[i]
        while lo < hi:
            mid = (lo+hi)//2
            if self.count(i,mid) > rank:
                hi = mid
            else:
                lo = mid+1
        missing = self.deleted(lo)-self.deleted(lo-1) if i == 0 else 0
        return i,(lo,1+rank-self.count(i,lo-1)+missing)

    def lifts(self,word,gaps,position=0):
        """All lifts of a nonblank target, in absolute input positions."""
        a = self.reading
        word = tuple(word)
        assert 1 <= len(word) <= 3 and len(gaps) == len(word)-1 and all(t>0 for t in gaps)
        if len(word) == 1:
            for i in a.indices:
                if a.letters[i] == word[0]:
                    yield position-self.s[i],i,()
        elif len(word) == 2:
            for i in a.indices:
                for t in self.pair_inputs(i,word,gaps[0]):
                    yield position-self.s[i],i,(t,)
        else:
            h,b = gaps
            if max(h,b) <= self.A:
                for q,v in enumerate(a.triples):
                    if word == v:
                        rank = q*self.A**2+(h-1)*self.A+b-1
                        i,ts = self.from_rank(rank)
                        yield position-self.s[max(i,0)],i,ts
            elif h > self.A:
                for i in a.indices:
                    if word[0] == a.letters[i]:
                        for u in self.pair_inputs(a.next[i],word[1:],b):
                            yield position-self.s[i],i,(h+self.d[i],u)
            else:
                for i in a.indices:
                    if word[-1] == a.right[i]:
                        for t in self.pair_inputs(i,word[:2],h):
                            delta = t-self.d[i]-h
                            yield position-self.s[i],i,(t,b+self.d[a.next[i]]-delta)

    def collapsed(self):
        """Input triple representatives giving infinite fibres over blank."""
        for r in range(self.surplus):
            yield self.from_rank(self.reading.n*self.A**2+r)

    def read(self,window):
        """One letter or None (blank) from sparse input in [-radius,radius].

        Ordinary marks are identified by flattened index. Use -1 on all three
        added marks. The caller supplies a window of a legal configuration.
        """
        groups = []
        for p,i in window:
            if abs(p) > self.radius:
                continue
            if not groups or p-groups[-1][-1][0] > self.span:
                groups.append([])
            groups[-1].append((p,i))
        for marks in groups:
            p,i = marks[0]
            if p > 2*self.span or marks[-1][0] < -2*self.span:
                continue
            gaps = tuple(y-x for (x,_),(y,_) in zip(marks,marks[1:]))
            ans = self.direct(i,gaps)
            if ans is not None:
                shift,word,distances = ans
                j = p+shift
                for letter,inc in zip(word,(0,)+distances):
                    j += inc
                    if j == 0:
                        return letter
        return None

