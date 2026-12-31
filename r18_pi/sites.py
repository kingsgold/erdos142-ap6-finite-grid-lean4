"""Common projections. Inputs are the historical banks and site domains."""
from gate import R,need,json,triple,encode
from r05_pi.rows import candidates
from itertools import product,combinations
from collections import Counter

DIRECTIONS=((0,3),(0,4),(1,3))
# d=10*u+v.  Never use v alone: 03 and 13 have different fixed columns.
U={10*u+v:u for u,v in DIRECTIONS}
V={10*u+v:v for u,v in DIRECTIONS}
need(set(U)==set(V)=={3,4,13},'pair codes')
SIZE={d:2312 for d in U}
COLS={d:tuple(sorted(set(range(5))-{U[d],V[d]})) for d in U}
need(COLS=={3:(1,2,4),4:(1,2,3),13:(0,2,4)},'fixed columns')


def sites(v): return list(range(1+U[v],149,5))


def sources(v):
    path=R.parent/'r02/run/dual.txt'
    short,long=[list(map(int,u.split('|')[1].split())) for u in path.read_text().splitlines()[:2]]
    need((len(long),len(short))==(34,2),'bank lengths')
    return product(*(long if c<3 else short for c in COLS[v]))


def points(c,m):
    return [1+c+5*i for i in range(30) if m>>i&1]


def fixed(v,abc):
    return {x for c,m in zip(COLS[v],abc,strict=True) for x in points(c,m)}


def mixed(code):
    for d in range(1,30):
        if d%5==0:
            continue
        for a in range(1,149-5*d):
            seq=set(range(a,a+6*d,d))
            pins=frozenset(x for x in seq if (x-1)%5==U[code])
            rem=frozenset(x for x in seq if (x-1)%5==V[code])
            yield pins, sum(1<<((x-1)//5) for x in rem),seq-pins-rem


def conditions(base,edges):
    result={}
    for pins,mask,required in edges:
        if required<=base:
            result.setdefault(pins,set()).add(mask)
    return result


def banned(conditions,chosen):
    singles=0
    pairs=set()
    for pins,z in conditions.items():
        if pins<=chosen:
            for mask in z:
                if mask.bit_count()==1:
                    singles|=mask
                else:
                    pairs.add(mask)
    return singles,sorted(m for m in pairs if not m&singles)


from functools import lru_cache


@lru_cache(None)
def counts(k):
    raw=list(candidates(k))
    short=[z for z in raw if z<1<<29]
    need(len(set(raw))==len(raw),'row domain duplicates')
    return len(raw),short


@lru_cache(None)
def short_rows(k):
    n,pool=counts(k)
    expected={20:185778,21:13193,22:311,23:2}
    need(len(pool)==expected[k],'domain count')
    index=[int(''.join('0' if row>>i&1 else '1' for row in reversed(pool)),2) for i in range(30)]
    need(index[29]==(1<<len(pool))-1 and 0<index[28]<index[29],'last row')
    return pool,index


def project(code,k=20):
    need(code in V and V[code] in (3,4),'short coordinate')
    return short_rows(k)


def filtered(ban,index,n):
    mask=(1<<n)-1
    singles,pairs=ban
    while singles:
        i=singles.bit_length()-1
        singles^=1<<i
        mask&=index[i]
    for pair in pairs:
        mask&=index[pair.bit_length()-1]|index[(pair&-pair).bit_length()-1]
    return mask


def ids(word):
    while word:
        j=word.bit_length()-1
        yield j
        word^=1<<j


def tint(edges,n,points):
    adj={x:set() for x in points}
    for x,y in edges:
        if x in adj and y in adj:
            adj[x].add(y)
            adj[y].add(x)
    colors=[[] for i in range(n)]
    def go(xs):
        if not xs: return True
        def key(x): return sum(bool(adj[x].intersection(c)) for c in colors),len(adj[x]),-x
        x=max(xs,key=key)
        new=False
        for c in sorted(colors,key=len):
            if not c:
                if new: continue
                new=True
            if adj[x].intersection(c): continue
            c.append(x)
            if go(xs-{x}): return True
            c.pop()
        return False
    if go(set(points)): return [sorted(c) for c in colors]


def cliques(adj,n,points):
    if not n:
        yield ()
        return
    for i,x in enumerate(points[:len(points)-n+1]):
        tail=[y for y in points[i+1:] if (x,y) in adj]
        if len(tail)>=n-1:
            for t in cliques(adj,n-1,tail): yield (x,*t)



