"""Finite presentations of the arithmetic reduction by pair comparisons.

A template gives the backgrounds before, between, and after its letters.
Its internal distances can be arbitrary, fixed, or bounded below. A system
is the union of the bi-infinite paths of its templates. Different templates
have private states even when letters or entire readings coincide.

Example: build the graphs testing x*y=6, with unrestricted integers.
    p = Calculation(['x','y'])
    p.product_sum([(1,'x','y')], 6)
    X,Y = p.factors()
    X1,Y1 = p.preinjective()
    Z = p.self_test()
Use S.edges() for a graph as (from, label, to), with successive integers
for states. The staged tests use the smaller binary naming construction
of the manuscript. The shifts use tuple labels until binary_pair is called.
"""
from dataclasses import dataclass
from itertools import combinations, count, product
from math import isqrt
from .pair_readings import Reading
from .three_marks import square_pair


@dataclass(frozen=True)
class Pattern:
    ends: tuple
    letters: tuple
    gaps: tuple  # +t means exactly t. -t means distance at least t.

    def edges(self,ids):
        assert len(self.ends) == len(self.letters)+1
        assert len(self.gaps) == max(0,len(self.letters)-1)
        p = next(ids)
        yield p,self.ends[0],p
        for i,letter in enumerate(self.letters):
            q = next(ids)
            yield p,letter,q
            p = q
            if i == len(self.letters)-1:
                yield p,self.ends[-1],p
                return
            g = self.gaps[i]
            assert g
            for _ in range(abs(g)-1):
                q = next(ids)
                yield p,self.ends[i+1],q
                p = q
            if g < 0:
                yield p,self.ends[i+1],p


def surviving(k):
    """A disjoint description of distance pairs after k initial deletions."""
    m = isqrt(k)
    r = k-m*m
    for t in range(1,m+1):
        yield (t,-(m+1+int(t<=r)))
    if r>m:
        yield (m+1,-(1+r-m))
    yield (-(m+1+int(r>m)),-1)


class System:
    def __init__(self):
        self.patterns = set()

    def add(self,ends,letters,gaps=None):
        if gaps is None:
            gaps = [-1]*(len(letters)-1)
        self.patterns.add(Pattern(tuple(ends),tuple(letters),tuple(gaps)))

    def arc(self,a,b):
        assert a != b
        self.add([a,b],[('test',a,b)])

    def tie(self,a,b):
        self.arc(a,b)
        self.arc(b,a)

    def edges(self):
        ids = count()
        for pat in sorted(self.patterns,key=repr):
            yield from pat.edges(ids)

    def alphabet(self):
        return {s for t in self.patterns for s in t.ends+t.letters}

    def combine(self,other):
        result=System()
        result.patterns = self.patterns | other.patterns
        return result

    def backgrounds(self):
        return {b for t in self.patterns for b in t.ends}


def binary_pair(*systems):
    """Return the common dictionary and a lazy edge list per system."""
    alphabet = sorted(set().union(*(a.alphabet() for a in systems)),key=repr)
    r = max(1,(len(alphabet)-1).bit_length())
    codes = {a:(1,1,0)+tuple(c for j in range(r) for c in ((i>>j)&1,0))
             for i,a in enumerate(alphabet)}
    def expand(system):
        ids = count(-1,-1)
        for src,a,dst in system.edges():
            for bit in codes[a][:-1]:
                p = next(ids)
                yield src,bit,p
                src = p
            yield src,codes[a][-1],dst
    return codes,[expand(a) for a in systems]


def next_start(b,negative):
    role,v,r,p = b
    if r is None:
        return b
    return role,v,(r+1)%6,(None if p is None else (p+negative)%3)


def ordinary(reading,reverse,k,b,i):
    """One pattern with all its prefixes and all allowed changes."""
    ends,letters = [b],[]
    source = b[0]=='X'
    for length in range(1,4):
        letters.append(('ordinary',ends[-1],i if source else reading.letters[i]))
        ends.append(next_start(ends[-1],i in reverse))
        yield tuple(ends),tuple(letters)
        i = reading.next[i]


def vertex(system,reading,reverse,k,b):
    source = b[0]=='X'
    for i in reading.indices:
        for ends,letters in ordinary(reading,reverse,k,b,i):
            if k<0 and source and len(letters)==3 and i==0:
                for gaps in surviving(-k):
                    system.add(ends,letters,gaps)
            else:
                system.add(ends,letters)
    if source and k>0:
        ends = [b]
        for _ in range(3):
            ends.append(next_start(ends[-1],False))
        if b[2] is None:
            assert len(reading.cycles[0])>=3
            labels = [('ordinary',b,0)]*3
        else:
            labels = [('added',b,j) for j in range(3)]
        for t in range(k):
            system.add(ends,labels,square_pair(t))


def comparison(system,a,b):
    """Each argument consists of start, single mark, finish."""
    for (p,m,q),(r,n,s) in ((a,b),(b,a)):
        label = ('bridge',q,r)
        system.add([q,r],[label])
        system.add([p,q,r],[m,label])
        system.add([q,r,s],[label,n])


def pin(X,Y,pi,self_mode):
    """Use distinct bit strings for projected vertices. No quadratic tournament."""
    selector_x,selector_y = ('select','X'),('select','Y')
    if self_mode:
        for x in list(pi):
            X.arc(selector_x,x)
        for y in set(pi.values()):
            Y.arc(selector_y,y)
        pi = {**pi, selector_x:selector_y}
    targets = sorted(set(pi.values()),key=repr)
    h = max(1,(len(targets)-1).bit_length())
    anchors = [('anchor',i) for i in range(2*h+42)]
    for a,b in combinations(anchors,2):
        X.arc(a,b)
        Y.arc(a,b)
    tags = {y:tuple(anchors[2*j+((i>>j)&1)] for j in range(h))
            for i,y in enumerate(targets)}
    for y in targets:
        for a in tags[y]:
            Y.tie(y,a)
        if self_mode:
            Y.tie(y,anchors[2*h+3])
    for x,y in pi.items():
        for a in tags[y]:
            X.tie(x,a)
        if self_mode:
            a = anchors[2*h+(0 if x==selector_x else x[3])]
            X.tie(x,a)
            Y.tie(y,a)
    if self_mode:
        return X.combine(Y)
    return X,Y


def _hex(labels,subscript):
    return tuple((subscript,i) for i in labels)


class Calculation:
    """Compile shared integer variables and equations into both directions.

    None is the origin. Negative coefficients are supported. The natural
    number tests use the twenty-letter cycle and belong to factors only.
    """
    def __init__(self,names):
        self.names = (None,)+tuple(names)
        assert len(self.names)==len(set(self.names))
        self.vertices = []
        self.natural = False
        for name in self.names:
            self._vertex([([name]+[None]*5,[name]+[None]*5)],0)

    def _vertex(self,slots,k):
        assert slots
        rows,uses,reverse = [],[],set()
        for j,(plus,opposite) in enumerate(slots):
            assert len(plus)==len(opposite)==6
            rows.extend([_hex(range(6),j),_hex(reversed(range(6)),j)])
            uses.extend(plus)
            reverse.update(range(len(uses),len(uses)+6))
            uses.extend(opposite[(i-3)%6] for i in reversed(range(6)))
        assert set(uses)<=set(self.names)
        self.vertices.append((Reading(rows),reverse,tuple(uses),k))

    def difference(self,A,C,B,D):
        """Impose A-C = B-D."""
        self._vertex([([A]+[C]*5,[B]+[D]*5)],0)

    def product_sum(self,terms,rhs):
        """Require the sum of c*x*y over terms (c,x,y) to equal rhs."""
        terms = list(terms)
        for sign in (1,-1):
            slots = []
            for c,x,y in terms:
                row = [x,None,y,None,None,None] if sign*c>0 else [x,y,None,None,None,None]
                slots += [(row,row)]*abs(c)
            self._vertex(slots,2*sign*rhs)

    def nonnegative(self,name):
        assert name in self.names
        self.natural = True
        uses = tuple(name if a else None for a in Reading.switch_motions(1))
        self.vertices.append((Reading.switch(),set(range(26,32)),uses,0))

    def rules(self,solution):
        """Check a proposed integral solution and give the direct square rules."""
        if set(solution)!=set(self.names[1:]):
            raise ValueError('give exactly the named variables')
        solution = {**solution,None:0}
        result = []
        for a,_,uses,k in self.vertices:
            r=a.rule(tuple(solution[u] for u in uses),k)
            if r.surplus:
                raise ValueError('a required equality has slack')
            result.append(r)
        return result

    def diagram(self,staged=False):
        if self.natural and staged:
            raise ValueError('the staged reduction uses only hexagons')
        nodes = [(a,reverse,k) for a,reverse,uses,k in self.vertices]
        loop=Reading([('*',)])
        def add():
            nodes.append((loop,set(),0))
            return len(nodes)-1
        hub = {name:add() for name in self.names}
        ref = (0,0) if staged else (None,None)
        copies = list(product(range(6),range(3))) if staged else [ref]
        links=[]
        for v,(_,_,uses,_) in enumerate(self.vertices):
            for i,name in enumerate(uses):
                for r,p in copies:
                    new=(add(),*ref,0)
                    links.append(((v,r,p,i),new))
                    links.append((new,(hub[name],*ref,0)))
        return nodes,links

    def systems(self,staged,self_mode=False):
        nodes,links = self.diagram(staged)
        X,Y = System(),System()
        pi = {}
        starts = product(range(6),range(3)) if staged else [(None,None)]
        starts = list(starts)
        for v,(a,reverse,k) in enumerate(nodes):
            for r,p in starts:
                x,y=('X',v,r,p),('Y',v,r,None)
                pi[x]=y
                vertex(X,a,reverse,k,x)
                if p in (0,None):
                    vertex(Y,a,reverse,k,y)
        def mark(role,tag):
            v,r,p,i=tag
            s=(role,v,r,p if role=='X' else None)
            a,reverse,k=nodes[v]
            ends,letters=next(ordinary(a,reverse,k,s,i))
            return s,letters[0],ends[1]
        for left,right in links:
            comparison(X,mark('X',left),mark('X',right))
            comparison(Y,mark('Y',left),mark('Y',right))
        if staged:
            return pin(X,Y,pi,self_mode)
        # Only the ordered anchors have one-directional incidences.
        h = max(1,(len(nodes)-1).bit_length())
        anchors = [('anchor',i) for i in range(2*h+2)]
        for S,old in ((X,list(pi)),(Y,list(pi.values()))):
            for a,b in combinations(anchors,2):
                S.arc(a,b)
            for i,v in enumerate(old):
                for j in range(h):
                    S.tie(v,anchors[2*j+((i>>j)&1)])
        return X,Y

    def factors(self):
        return self.systems(False)

    def preinjective(self):
        return self.systems(True)

    def self_test(self):
        return self.systems(True,True)

