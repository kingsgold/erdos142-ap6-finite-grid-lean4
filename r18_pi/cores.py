"""Candidate prices only. A guard requires the same template and the same dense column."""
from bundles import *
from compare import internal


def bill(v,pins,proj):
    obs=obligations(v,pins)
    stats,left=greedy_bits(v,obs)
    extra=overlap=branches=0
    while left:
        bit=left&-left
        s=sum(z for z,w in obs.items() if z.bit_count()==1 and w&bit)
        pairs=tuple(sorted(z for z,w in obs.items() if z.bit_count()==2 and not z&s and w&bit))
        pick=fit(v,s,pairs)
        if pick is None:
            if s.bit_count()<4: return None
            if filtered((s,pairs),proj[1],len(proj[0])): return None
            pick=head(v,s,pairs)
            branches+=pick[4].bit_count()*pick[5].bit_count()
            overlap+=1
        extra+=1
        if extra>26 or branches>20: return None
        paid=reduce(and_,(obs.get(t,FULL[v]) for t in pick),left)
        need(paid&bit,'supplement')
        left&=~paid
    a,b,c=stats
    return 100+15*(a>0)+20*(b>0)+12*extra+55*overlap+40*branches


def analyze(v):
    pts=sites(v)
    pool=project(v)
    graph=json.loads((R/f'run/pair{v:02d}.json').read_text())
    edges=set(map(tuple,graph['edges']))
    pairs={p:bill(v,p,pool) for p in combinations(pts,2) if p not in edges}
    base={p:c for p,c in pairs.items() if c}
    live=set(combinations(pts,2))-set(base)
    seven=list(cliques(live,7,pts))
    pivots=Counter(z for q in seven for z in q)
    print('base',v,len(base),'reject',len(pairs)-len(base),'seven',len(seven),'pivots',pivots.most_common(),flush=True)
    print('real cliques',len(graph['cliques']),'distinct edges',len({p for q in graph['cliques'] for p in combinations(q,2)}),'internal',Counter(len(internal(q)) for q in graph['cliques']),flush=True)
    cuts=[]
    full=(1<<len(seven))-1
    hit={x:sum(1<<j for j,q in enumerate(seven) if x in q) for x in pivots}
    for n in range(9):
        for omit in combinations(sorted(pivots),n):
            if reduce(or_,(hit[z] for z in omit),0)!=full: continue
            if tint(live,6,[x for x in pts if x not in omit]): cuts.append(omit)
        if cuts: break
    need(cuts,'no small hitting set')
    print('covers',v,len(cuts),cuts[:14],flush=True)
    raw=dict(base)
    relevant={x for q in cuts for x in q}|{x for x,k in pivots.most_common(8)}
    for triple in combinations(pts,3):
        if relevant.isdisjoint(triple): continue
        if all(base.get(p,1000)<=115 for p in combinations(triple,2)): continue
        cost=bill(v,triple,pool)
        if cost: raw[triple]=cost
    viable=[]
    for p in sorted(relevant):
        rest=[x for x in pts if x!=p]
        link={(x,y) for x,y in live if p not in (x,y) and tuple(sorted((p,x,y))) not in raw}
        six=list(cliques(link,6,rest))
        ok=not six and bool(tint(link,5,rest))
        if ok: viable.append(p)
        print('link',v,p,len(link),len(six),ok,six[:1],flush=True)
    lookup.cache_clear()
    fit.cache_clear()
    return dict(cuts=cuts,viable=viable,fees={key(p):c for p,c in raw.items()})


if __name__=='__main__':
    results={v:analyze(v) for v in SIZE}
    with (R/'run/cores.json').open('x') as f: json.dump(results,f,separators=(',',':'))
