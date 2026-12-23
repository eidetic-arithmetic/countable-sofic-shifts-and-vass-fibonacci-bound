"""Independent finite searches and direct orbit checks for TM13--TM29."""
from collections import Counter, defaultdict
from itertools import product, combinations
from pathlib import Path
from math import isqrt
import random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from tools.pair_readings import Reading, changes, histogram, surplus_classes
from tools.three_marks import square_number, square_pair


def direct_words(cycles):
    return [tuple(row[(i+j)%len(row)] for j in range(3))
            for row in cycles for i in range(len(row))]


def direct_lists(a):
    """All matching choices at one distance by subsets, ignoring the solver."""
    assert a.unique
    words = direct_words(a.cycles)
    options = []
    for w in set(t[:2] for t in words):
        left = set(t[0] for t in words if t[1:] == w)
        right = set(t[-1] for t in words if t[:2] == w)
        choices = [S for S in combinations(a.indices,len(left))
                   if set(a.left[i] for i in S)==left and set(words[i][-1] for i in S)==right]
        assert choices
        options.append(choices)
    totals = set()
    for sets in product(*options):
        counts = Counter(i for S in sets for i in S)
        totals.add(tuple(counts[i]-1 for i in a.indices))
    return totals


def test_minimum():
    cases = 0
    rng = random.Random(41716)
    for row in ['00010111','001011','000111','abcdcbd','abcdef','0011012']:
        a = Reading([row])
        assert a.unique
        one = direct_lists(a)
        through = {(0,)*a.n:0}
        for change in one:
            through.setdefault(change,1)
        for x,y in product(one,repeat=2):
            through.setdefault(tuple(i+j for i,j in zip(x,y)),2)
        for d in rng.sample(sorted(through),min(15,len(through))):
            s = [0]
            for delta in d[:-1]:
                s.append(s[-1]-delta)
            assert sum(d)==0
            B,matches = a.schedule(s)
            assert B==through[d]
            cases += 1
        for _ in range(8):
            s = [rng.randrange(-1,2) for _ in a.indices]
            d = changes(s,a.next)
            result = a.solve(s)
            assert (None if result is None or result[0]>2 else result[0])==through.get(d)
            cases += 1
    print('Matching minima checked against direct subset enumeration:',cases)


def placed(pos,gaps):
    return [pos+sum(gaps[:j]) for j in range(len(gaps)+1)]


def window_test(f,p,i,gaps,output):
    a = f.reading
    source = []
    for at in placed(p,gaps):
        source.append((at,i))
        if i>=0:
            i=a.next[i]
    target = {}
    if output:
        start,word,dist = output
        target.update(zip(placed(start,dist),word))
    samples = {0,*target,*(t for t,j in source)}
    for centre in {t+q for t in samples for q in (0,1,-1,f.radius,-f.radius)}:
        win = [(t-centre,j) for t,j in source if abs(t-centre)<=f.radius]
        assert f.read(win)==target.get(centre)
    return len(samples)


def check_squares(f,stage=False):
    """Check all output slots, then count inputs independently in a larger box."""
    a = f.reading
    A = f.A
    triples = direct_words(a.cycles)
    base = Counter(triples)
    assert Counter(a.triples)==base
    def check(v,gaps,m,windows=False):
        pos=-91
        xs=set(f.lifts(v,gaps,pos))
        assert len(xs)==m
        ends=set()
        for p,i,g in xs:
            assert f.direct(i,g)==(pos-p,v,gaps)
            if windows:
                window_test(f,p,i,g,(pos,v,gaps))
            if stage:
                # v is on a hexagon with plus indices 0..5 and minus 6..11.
                # All further starts translate these residues and stages.
                assert -1<=i<12
                end=(len(v)%6, (int(i>=6)*len(v))%3)
                assert end not in ends
                ends.add(end)
                if len(v)==3:
                    assert end==(3,0)
        return m
    tally=0
    for letter,m in Counter(a.letters).items():
        tally+=check((letter,),(),m,True)
    for w,m in Counter(a.words).items():
        for h in [*range(1,A+4),101*f.radius]:
            tally+=check(w,(h,),m,h in (1,A,101*f.radius))
    distances=[*range(1,A+4),347*f.radius+1]
    for word,m in base.items():
        for t,u in product(distances,repeat=2):
            windows=t in (1,A+1,distances[-1]) and u in (1,2,distances[-1])
            tally+=check(word,(t,u),m,windows)
    found=Counter()
    erased=set()
    def receive(i,t,u):
        y=f.triple(i,t,u)
        if y is None:
            erased.add((i,(t,u)))
            window_test(f,0,i,(t,u),None)
            return
        pos,w,(h,b)=y
        assert w in base and min(h,b)>0
        if max(h,b)<=A:
            found[w,h,b]+=1
    q=isqrt(f.removed)+1
    # Give the removed pairs directly by the specified order.
    deleted=set(sorted(product(range(1,q+1),repeat=2),key=lambda z:(max(z),z))[:f.removed])
    for i in a.indices:
        for t in range(1,A+f.T+1):
            for u in range(1,A+2*f.T+1):
                if i==0 and (t,u) in deleted:
                    try:
                        f.triple(i,t,u)
                        raise AssertionError('deleted triple was used')
                    except ValueError:
                        continue
                receive(i,t,u)
    for j in range(f.added):
        receive(-1,*square_pair(j))
    assert len(found)==len(base)*A*A
    assert all(n==base[w] for (w,h,b),n in found.items())
    assert len(erased)==f.surplus and erased==set(f.collapsed())
    return tally,sum(found.values())


def test_hexagons():
    a=Reading.hexagon()
    b=Reading.switch()
    assert a.unique and b.unique
    assert len(set(zip(b.left[:20],b.right[:20])))==20
    assert set(w for w,m in Counter(b.words).items() if m>1)=={('a','b')}
    assert surplus_classes(a,{},1)==20 and surplus_classes(a,{},1,True)==19
    # For 2 extra units, 20 equal-or-mixed destinations plus a second
    # partition of 2 at every pair or triple destination (13 more).
    assert surplus_classes(a,{},2)==20*21//2+13
    m=0
    for s in product(range(-1,2),repeat=6):
        saved=a.hex_motions(s,-3)
        p=sum(v*(s[(i+2)%6]-s[(i+1)%6]) for i,v in enumerate(s))
        assert a.price(saved)==2*p
        for i in range(6):
            w=a.words[i]
            rival=11-(i+4)%6
            assert set(a.edges[w])=={i,rival}
            d=changes(saved,a.next)
            assert d[i]+d[rival]==0
        if m%61==0:
            B,L=a.schedule(saved)
            assert B==max(map(abs,d))
            assert not histogram(a,L)
            broken=list(saved)
            broken[6]+=1
            assert a.solve(broken) is None
        m+=1
    print('Two readings of six positions, all small motion vectors:',m)
    print('Classes with 1 surplus (all, finite), 2 surplus (all):',
          surplus_classes(a,{},1),surplus_classes(a,{},1,True),surplus_classes(a,{},2))
    for x in [-10,-2,-1,0,1,2,3,7,10**30+7]:
        s=b.switch_motions(x)
        assert b.price(s)==0
        sol=b.solve(s)
        if x<0:
            assert sol is None
        else:
            B,L=b.schedule(s,sol)
            assert B==x and histogram(b,L)==Counter({(6,16):x})
    print('Nonnegative witness by matching, including a 31-digit solution: passed')
    rules=[a.rule(a.hex_motions((2,0,3,0,0,0),-2)),
           a.rule(a.hex_motions((2,3,0,0,0,0),4)),
           a.rule(a.hex_motions((0,0,-1,0,0,0)),3),
           a.rule(a.hex_motions((2,3,0,0,0,0)),-5),
           b.rule(b.switch_motions(3))]
    return [check_squares(f,stage=f.reading is a) for f in rules]


def test_caps():
    count=0
    for x,y,z,w in product(range(-2,3),repeat=4):
        a=Reading.capped(2)
        for sign in (1,-1):
            main=(x,sign*y,z,sign*w,-x,-sign*y,-z,-sign*w)
            assert a.price(main)==sign*2*((x-z)*w-(x+z)*y)
        u=2
        gate=(u+x,z,u-x,y,-u-x,-z,x-u,-y)
        assert a.price(gate)==4*(x*y-u*z)
        count+=1
    print('Opposite motions and multiplication gate, integer examples:',count)
    out=[]
    for q in [2,3,5]:
        a=Reading.capped(q)
        s=[2,0,-1,1,-2,0,1,-1]+[3]*(4*(q-2))
        assert a.price(s)==6
        f=a.rule(s)
        assert set(Counter(a.triples).values())=={q}
        out.append(check_squares(f))
        if q==2:
            s[0]+=1
            assert a.solve(s) is None
    return out


def test_huge():
    rng=random.Random(19025)
    a=Reading.hexagon()
    x,y=2**120+17,3**71+11
    for positive in (True,False):
        s=a.hex_motions((x,0,y,0,0,0) if positive else (x,y,0,0,0,0),7)
        f=a.rule(s)
        assert f.price==(1 if positive else -1)*2*x*y
        assert f.B==max(x,y)
        assert sum(len(runs) for runs in f.table.values())<=3*a.n
        for i in range(800):
            w=rng.choice(a.triples)
            h=rng.choice([1,f.B,f.A,f.A+1,10**100,rng.randrange(1,f.A)])
            b=rng.choice([1,12,f.A,f.A+1,10**105,rng.randrange(1,f.A)])
            [(p,j,d)]=list(f.lifts(w,(h,b)))
            assert f.direct(j,d)==(-p,w,(h,b))
            if i<8:
                window_test(f,p,j,d,(0,w,(h,b)))
    print('Signed square prices, bit length:',abs(f.price).bit_length(),'sampled inverse images:',1600)


if __name__=='__main__':
    test_minimum()
    tested=test_hexagons()+test_caps()
    print('All squares and both strips, lifts tested:',sum(t[0] for t in tested))
    print('Direct count at all interior slots:',sum(t[1] for t in tested))
    test_huge()

