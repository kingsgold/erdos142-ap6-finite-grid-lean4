"""Measure true joint support before selecting a branch at the 20-point threshold."""
from sites import *
import sys


def internal(xs):
    return [t for t in combinations(xs,6) if all(b-a==t[1]-t[0] for a,b in zip(t,t[1:]))]


def probe(v,proj):
    SITES=sites(v)
    rows,index=proj
    edges=list(mixed(v))
    singles=set()
    records=[]
    maxima=Counter()
    graph=set()
    hist=Counter()
    full=(1<<len(rows))-1
    for ms in sources(v):
        active=conditions(fixed(v,ms),edges)
        word={}
        for x in SITES:
            sole=frozenset([x])
            word[x]=filtered(banned({sole:active.get(sole,())},sole),index,len(rows))
        singles.update(x for x in SITES if word[x])
        at_least=[full,0]
        for n,m in enumerate(word.values(),1):
            if not m: continue
            for k in range(len(at_least)-1,0,-1): at_least[k]|=m&at_least[k-1]
            if at_least[-1]: at_least.append(0)
        hist.update({i:(m&~n).bit_count() for i,(m,n) in enumerate(zip(at_least,at_least[1:]+[0])) if m!=n})
        pair={}
        live=[x for x in SITES if word[x]]
        for x,y in combinations(live,2):
            w=word[x]&word[y]
            if not w: continue
            for z in active.get(frozenset((x,y)),()):
                need(z.bit_count()==1,'two sparse points')
                w&=index[z.bit_length()-1]
            if w: graph.add((x,y))
            pair[x,y]=w
        highest=max(i for i,m in enumerate(at_least) if m)
        maxima[highest]+=1
        if highest<5: continue
        for j in sorted(ids(at_least[5])):
            pool=[x for x in live if word[x]>>j&1]
            bad=[p for p in combinations(pool,2) if not (pair[p]>>j)&1]
            need(len(pool)<14,'structural stop')
            six=internal(pool)
            def choose(m):
                return [u for u in combinations(pool,m) if all(x not in u or y not in u for x,y in bad) and
                        not any(set(t).issubset(u) for t in six)]
            records.append(dict(abc=ms,v=rows[j],pool=pool,conflicts=bad,internal=six,fives=choose(5),sixes=choose(6),sevens=choose(7)))
    need(sum(hist.values())==SIZE[v]*len(rows) and sum(maxima.values())==SIZE[v],'coverage')
    sevens=list(cliques(graph,7,SITES))
    return dict(u=U[v],coordinate=V[v],code=v,support=hist,maxima=maxima,singles=sorted(singles),
                edges=sorted(graph),large=records,cliques=sevens,six=None if sevens else tint(graph,6,sorted(singles)))


if __name__=='__main__':
    need(json.loads((R/'gate/result.json').read_text())['all_passed'],'gate')
    out=R/'run'
    out.mkdir(exist_ok=True)
    branches=list(map(int,sys.argv[1:])) or list(SIZE)
    domains={k:[counts(k)[0],len(counts(k)[1])] for k in [20,21,22,23]}
    need(domains=={20:[972037,185778],21:[99856,13193],22:[3943,311],23:[34,2]},'row counts')
    with (out/'domains.json').open('x') as f: json.dump(domains,f)
    print('row counts',domains,flush=True)
    proj={v:project(v) for v in branches}
    for v in branches:
        print('domain',v,len(proj[v][0]),len(list(sources(v))),flush=True)
    for v in branches:
        d=probe(v,proj[v])
        print(v,'templates',d['maxima'],'pools',d['support'],'graph',len(d['singles']),len(d['edges']),
              'seven-cliques',len(d['cliques']),'six colors',d['six'],flush=True)
        for key in ('fives','sixes','sevens','internal','conflicts'):
            totals=Counter(t for row in d['large'] for t in row[key])
            print(key,sum(totals.values()),totals.most_common(6),flush=True)
        with (out/f'pair{v:02d}.json').open('x') as f: json.dump(d,f,separators=(',',':'))
        print('saved',U[v],V[v],d['cliques'][:8],flush=True)
