"""Read the arithmetic examples as distinct paths and compare projections."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from tools.reading_graphs import Calculation, Pattern, System, vertex, binary_pair, surviving
from tools.pair_readings import Reading
from tools.sofic import labelled


def language(graph):
    step=defaultdict(lambda:defaultdict(set))
    for u,a,v in graph:
        step[a][u].add(v)
    def has(seq):
        p=set(step[seq[0]])
        for symbol in seq:
            p=set().union(*(step[symbol].get(src,()) for src in p))
            if not p:
                return False
        return bool(p)
    return has


def gaps():
    order=sorted(product(range(1,13),repeat=2),key=lambda p:(max(p),p))
    for k in range(100):
        for n,pair in enumerate(order):
            ways=0
            for pack in surviving(k):
                ways+=all(v==t if v>0 else t>=-v for v,t in zip(pack,pair))
            assert ways==int(n>=k)
    print('Gap pairs after 0 through 99 deletions:',100*len(order))


def records():
    for role,k in [('X',-1),('X',1),('Y',0)]:
        S=System()
        vertex(S,Reading.hexagon(),set(range(6,12)),k,(role,0,None,None))
        a=labelled(S.edges(),audit=1)
        n=12 if role=='X' else 6
        assert Counter(a.degree)=={0:1,1:n,2:n,3:1}
        assert [a.step[i] for i,h in enumerate(a.degree) if h==3]==[k]
        print('Recovered %s incidence sizes: %d singles, %d pairs, terminal charge %+d'
              %(role,n,n,k))


def witness():
    p=Calculation(['x','y'])
    p.product_sum([(1,'x','y')],6)
    for x,y in ((2,3),(-3,-2),(6,1)):
        assert [r.k for r in p.rules(dict(x=x,y=y))]==[0,0,0,12,-12]
    for x,y in ((2,-3),(3,3),(0,0)):
        try:
            p.rules(dict(x=x,y=y))
            raise AssertionError('incorrect product was accepted')
        except ValueError:
            pass
    X,Y=p.factors()
    assert len(X.backgrounds())==len(Y.backgrounds())==84
    print('Factor graph backgrounds, X edges, Y edges:',
          len(X.backgrounds()),sum(1 for _ in X.edges()),sum(1 for _ in Y.edges()))
    has=language(X.edges())
    ordering=sorted(product(range(1,10),repeat=2), key=lambda q:(max(q),q))
    for v in (3,4):
        b=('X',v,None,None)
        a=[('ordinary',b,i) for i in range(3)]
        for n,(t,u) in enumerate(ordering):
            for repeated in (True,False):
                i,j,l=[a[0]]*3 if repeated else a
                seq=[b]*8+[i]+[b]*(t-1)+[j]+[b]*(u-1)+[l]+[b]*8
                good=(v==3 and n<12) if repeated else (v==3 or n>=12)
                assert has(seq)==good
    codes,pair=binary_pair(X,Y)
    assert len(set(codes.values()))==len(codes)
    assert len(set(map(len,codes.values())))==1
    r=len(next(iter(codes.values())))
    for word in codes.values():
        assert [i for i in range(r) if (word+word)[i:i+2]==(1,1)]==[0]
    assert sum(1 for _ in pair[0])==r*sum(1 for _ in X.edges())
    print('Triple path tests:',2*2*len(ordering),'common binary code length:',r)
    p.difference('x',None,'y',None)
    try:
        p.rules(dict(x=2,y=3))
        raise AssertionError('linear test failed to separate two variables')
    except ValueError:
        pass
    q=Calculation(['x'])
    q.nonnegative('x')
    q.rules({'x':4})
    try:
        q.rules({'x':-4})
        raise AssertionError('negative value accepted')
    except ValueError:
        pass


def background(b):
    if b[0]=='X':
        return 'Y',b[1],b[2],None
    if b==('select','X'):
        return 'select','Y'
    return b


def letter(m,nodes):
    if m[0]=='ordinary':
        kind,b,i=m
        return (kind,background(b),nodes[b[1]][0].letters[i]) if b[0]=='X' else m
    assert m[0] in ['bridge','test']
    return m[0],background(m[1]),background(m[2])


def incidence(S):
    outgoing=defaultdict(set)
    byends=Counter()
    for p in S.patterns:
        a,b=p.ends[0],p.ends[-1]
        assert a!=b
        outgoing[a].add(b)
        if p.letters[0][0]=='test' or any(m[0]=='bridge' for m in p.letters):
            byends[a,b]+=1
    assert set(byends.values())=={1}
    tabs={v:set(z for z in outgoing[v] if z[0]=='anchor' and v in outgoing[z])
          for v in S.backgrounds() if v[0]!='anchor'}
    anchors=[v for v in S.backgrounds() if v[0]=='anchor']
    for a,b in product(anchors,repeat=2):
        assert (b in outgoing[a])==(a[1]<b[1])
    assert 37+max(map(len,tabs.values()))<len(anchors)
    return outgoing,tabs


def staged(self_mode):
    # One complete comparison with all 216 occurrences of a hexagon.
    p=Calculation([])
    nodes,links=p.diagram(True)
    assert len(nodes)==218 and len(links)==432
    assert len({frozenset((a[0],b[0])) for a,b in links})==len(links)
    if self_mode:
        X=Y=p.self_test()
    else:
        X,Y=p.preinjective()
    A,U=incidence(X)
    B,V=(A,U) if self_mode else incidence(Y)
    reverse=defaultdict(set)
    for y,code in V.items():
        for z in code:
            reverse[z].add(y)
    for x,code in U.items():
        allowed=set.intersection(*(reverse[z] for z in code))
        assert allowed==({x,background(x)} if self_mode else {background(x)})
    if self_mode:
        for x in U:
            if x[0]=='X':
                assert x in A['select','X']
                assert background(x) in A['select','Y']
                assert background(x) not in A['select','X']
                assert x not in A['select','Y']
    # In this case every occurrence has motion zero. Compare the whole
    # one-letter projection, including gaps, and each input pair of ends.
    used=set()
    covered=set()
    for pat in X.patterns:
        assert all(t==-1 for t in pat.gaps)
        new=Pattern(tuple(map(background,pat.ends)),
                    tuple(letter(m,nodes) for m in pat.letters),pat.gaps)
        assert new in Y.patterns
        tag=(pat.ends[0],pat.ends[-1],new)
        assert tag not in used
        used.add(tag)
        if self_mode:
            assert all(background(b)==b for b in new.ends)
            assert all(letter(m,nodes)==m for m in new.letters)
        covered.add(new)
    if self_mode:
        assert covered < Y.patterns
        assert covered == {pat for pat in Y.patterns if all(background(b)==b for b in pat.ends)}
    else:
        assert covered == Y.patterns
    print(('Retraction' if self_mode else 'Pre-injective projection')+
          ' on all patterns: %d to %d, input backgrounds %d'
          %(len(used),len(covered),len(X.backgrounds())))


if __name__=='__main__':
    gaps()
    records()
    witness()
    staged(False)
    staged(True)

