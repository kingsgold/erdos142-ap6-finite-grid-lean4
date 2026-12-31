"""Simultaneous greedy row packing with a per-template counter. No proof relies on the heuristic."""
from cost import *


def more(acc,m):
    for j in range(len(acc)):
        acc[j],m=acc[j]^m,acc[j]&m
        if not m: break
    need(not m,'counter overflow')


def lack(acc,v):
    # Ten real charges plus the forced absence of the short column's row 29.
    return FULL[v]&~(acc[4]|(acc[3]&(acc[2]|acc[1])))


def greedy_bits(v,obs):
    used=[0]*30
    acc=[0]*5
    stats=[]
    for seq in [sorted(t for t in obs if t.bit_count()==1), sorted(t for t in obs if t.bit_count()==2),AP[v]]:
        for t in seq:
            m=obs.get(t,FULL[v])
            for x in ids(t): m&=~used[x]
            if m:
                for x in ids(t): used[x]|=m
                more(acc,m)
        left=lack(acc,v)
        stats.append(left.bit_count())
    return stats,left


def describe(v,pins):
    obs=obligations(v,pins)
    stats,left=greedy_bits(v,obs)
    us={}
    for i in ids(left):
        s=sum(z for z,w in obs.items() if z.bit_count()==1 and w>>i&1)
        pairs=tuple(sorted(z for z,w in obs.items() if z.bit_count()==2 and not z&s and w>>i&1))
        if (s,pairs) in us: continue
        us[s,pairs]=fit(v,s,pairs)
        if len(us)>64: return [*stats,99,99,99]
    hard=[s.bit_count() for (s,p),g in us.items() if g is None]
    return [*stats,len(us),len(hard),sum(n<4 for n in hard)]


def scores(v):
    SITES=sites(v)
    g=json.loads((R/f'run/pair{v:02d}.json').read_text())
    alive=set(g['singles'])
    edges=set(map(tuple,g['edges']))
    info={}
    for x in SITES:
        if x not in alive: info[x,]=describe(v,(x,))
        for y in SITES:
            if y>x and (x,y) not in edges:
                info[x,y]=describe(v,(x,y))
    print('direction',v,'rules',len(info),'success',[(j,sum(not x[j] for x in info.values())) for j in range(6)],flush=True)
    for j in (2,4,5):
        graph=edges|{p for p,z in info.items() if len(p)==2 and z[j]}
        take=[x for x in SITES if x in alive or info[x,][j]]
        qs=list(cliques(graph,7,take))
        print('at',j,'edges',len(graph),'K7',len(qs),qs[:4],'six',False if qs else bool(tint(graph,6,take)),flush=True)
    return {key(p):a for p,a in info.items()}


if __name__=='__main__':
    prices={v:scores(v) for v in SIZE}
    with (R/'run/prices.json').open('x') as f: json.dump(prices,f,separators=(',',':'))
