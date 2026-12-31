"""Cold arithmetic path. Independent parity-split domain and pair-census verifier."""
from ast import literal_eval
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import re

ROOT=Path(__file__).resolve().parents[1]


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def ap(m,n=148):
    # A complete stride-d progression satisfies both alternating triples.
    for d in range((n-1)//5,0,-1):
        t=m & (m<<(2*d)) & (m<<(4*d))
        if t & (t<<d):
            return True
    return False


def odd_even():
    # The producer splits [0,29] into [0,14] and [15,29]. Here each half
    # is instead a parity class. Even strides are checked inside each class.
    small=[[] for _ in range(16)]
    for i in range(32768):
        if i.bit_count()>=5 and not ap(i,15):
            small[i.bit_count()].append(i)
    allbits=(1<<32768)-1
    odd=[]
    for i in range(15):
        half=1<<i
        odd.append((allbits//((1<<half)+1))<<half)
    rules=[]
    for d in (5,3,1):
        for a in range(30-5*d):
            seq=range(a,a+6*d,d)
            even=sum(1<<(z//2) for z in seq if z%2==0)
            x,y,z=[q//2 for q in seq if q%2]
            rules.append((even,odd[x]&odd[y]&odd[z]))
    weights=[sum(1<<j for j in pool) for pool in small]
    def interleave(x):
        return sum(1<<(2*j) for j in range(15) if x>>j&1)
    spread=[interleave(x) for x in range(32768)]
    out={20:[],21:[],22:[],23:[]}
    for m,evens in enumerate(small):
        for x in evens:
            valid=allbits
            for even,mask in rules:
                if (even&x)==even:
                    valid&=~mask
            for k in out:
                if k-m>15:
                    continue
                good=valid & weights[k-m]
                while good:
                    j=good.bit_length()-1
                    good^=1<<j
                    out[k].append(spread[x]|(spread[j]<<1))
    stats={}
    for k,items in out.items():
        require(len(items)==len(set(items)) and all(x.bit_count()==k and x<1<<30 for x in items),'domain')
        stats[str(k)]=[len(items)]*3+[sum(x<1<<29 for x in items)]*2
    require(stats['20']==[972037]*3+[185778]*2,'20-site domain')
    require(json.loads((ROOT/'run/domains.json').read_text())=={k:[x[0],x[-1]] for k,x in stats.items()},'domain binding')
    require(stats['21']==[99856]*3+[13193]*2,'21-site domain')
    require(stats['22']==[3943]*3+[311]*2,'22-site domain')
    require(stats['23']==[34]*3+[2]*2,'23-site domain')
    return {k:sorted(v) for k,v in out.items()}


def banks():
    def bank(f,pattern):
        return literal_eval(re.search(pattern,(ROOT/'lean'/f).read_text())[1])
    a=bank('Domain.lean',r'def bank : List Nat := (\[[^\]]+\])')
    b=bank('Residual.lean',r'def shortBank := (\[[^\]]+\])')
    require(len(set(a))==34 and [m for m in a if m<1<<29]==b and len(set(b))==2,'imported masks')
    require(all(m.bit_count()==23 and not ap(m,30) for m in a),'mask validity')
    return a,b


def inflate(c,m):
    return sum(1<<(1+c+5*i) for i in range(30) if m>>i&1)


def positions(m):
    return [i for i in range(1,149) if m>>i&1]



VS=(3,4,13)


# Independent direction dictionary; the dense coordinate cannot serve as key.
def source(v): return {3:0,4:0,13:1}[v]


def partner(v): return {3:3,4:4,13:3}[v]


def sparse(v): return range(1+source(v),149,5)


def permanent(v): return sorted(set(range(5))-{source(v),partner(v)})


def templates(dense):
    long,short=banks()
    cols=permanent(dense)
    return {t:sum(inflate(z,m) for z,m in zip(cols,t,strict=True))
            for t in product(*(long if i<3 else short for i in cols))}


def all_lines(dense):
    # Generate from the two endpoints. For each AP remember the integer
    # bitmask needed on the three known columns (not a template bitset).
    for x,y in combinations(range(1,149),2):
        if (y-x)%5 or not (y-x)%25: continue
        six=range(x,y+1,(y-x)//5)
        known=sum(1<<i for i in six if (i-1)%5 not in {source(dense),partner(dense)})
        u=tuple(i for i in six if (i-1)%5==source(dense))
        v=tuple((i-1)//5 for i in six if (i-1)%5==partner(dense))
        yield known,u,v


def occupancy(rows):
    # One bit per V. Pack presence, not absence as in the generator.
    return [int(''.join('1' if v>>j&1 else '0' for v in reversed(rows)),2) for j in range(30)]


def by_size(words,full):
    # Parallel binary counters, independent of the generator's descending
    # recurrence for the nested "at least k" masks.
    acc=[0]*5
    for carry in words:
        for j,x in enumerate(acc):
            acc[j]=carry^x
            carry&=x
        require(not carry,'counter overflow')
    result={0:full}
    for i,w in enumerate(acc):
        result={k+b*(1<<i):mask&(w if b else ~w)
                for k,mask in result.items() for b in [0,1]}
    return {n:z for n,z in result.items() if z}


def mask(xs): return sum(1<<i for i in xs)


def indices(word):
    while word:
        j=word.bit_length()-1
        word^=1<<j
        yield j


def fixture(name,n):
    lim,count,*xs=map(int,(ROOT/name).read_text().split())
    require((lim,count)==(148,n) and len(set(xs))==len(xs)==n and min(xs)>=1 and max(xs)<=lim,name)
    return mask(xs)


def census_one(dense,k,rows):
    SPARSE=sparse(dense)
    bases=templates(dense)
    champions={}
    present=occupancy(rows)
    full=(1<<len(rows))-1
    obs=[]
    for known,u,v in all_lines(dense):
        m=full
        for r in v: m&=present[r]
        obs.append((known,u,m))
    hist=Counter()
    maxima=Counter()
    singles=set()
    pairs=set()
    large=[]
    results={}
    failures=[]
    for abc,base in bases.items():
        require(not ap(base) and base.bit_count()==69,'bad triple')
        active={x:full for x in SPARSE}
        bad={}
        for known,u,m in obs:
            if base&known!=known: continue
            if len(u)==1: active[u[0]]&=~m
            else: bad[u]=bad.get(u,0)|m
        viable=[x for x in SPARSE if active[x]]
        singles.update(viable)
        for x,y in combinations(viable,2):
            if active[x]&active[y]&~bad.get((x,y),0): pairs.add((x,y))
        buckets=by_size(active.values(),full)
        maxima[max(buckets)]+=1
        for n,bits in buckets.items():
            hist[n]+=bits.bit_count()
            take=25-k
            if n<take: continue
            for j in indices(bits):
                row=rows[j]
                fixed=base|inflate(partner(dense),row)
                group=[x for x in SPARSE if not ap(fixed|1<<x)]
                require(not ap(fixed) and len(group)==n,'single support inconsistency')
                if k==20:
                    conflicts=[list(t) for t in combinations(group,2) if ap(fixed|mask(t))]
                    def valid(r): return [list(t) for t in combinations(group,r) if not ap(fixed|mask(t))]
                    internal=[list(t) for t in combinations(group,6) if ap(mask(t))]
                    large.append(dict(abc=list(abc),v=row,pool=group,conflicts=conflicts,internal=internal,
                                      fives=valid(5),sixes=valid(6),sevens=valid(7)))
                require(all(ap(fixed|mask(t)) for t in combinations(group,take+2)),'96 candidate')
                for t in combinations(group,take+1):
                    z=fixed|mask(t)
                    if ap(z): failures.append(z)
                    else:
                        require(z.bit_count()==95 and z not in champions,'bad champion')
                        champions[z]=t
                for u in combinations(group,take):
                    z=fixed|mask(u)
                    ok=not ap(z)
                    if not ok:
                        failures.append(z)
                        continue
                    require(z not in results and z.bit_count()==69+k+take,'repeated photo')
                    results[z]=u
    require(sum(hist.values())==len(bases)*len(rows),'pair census')
    if k==20:
        doc=json.loads((ROOT/f'run/pair{dense:02d}.json').read_text())
        require(doc['support']=={str(k):v for k,v in hist.items()} and
                doc['maxima']=={str(k):v for k,v in maxima.items()} and doc['u']==source(dense) and doc['coordinate']==partner(dense) and doc['code']==dense,'wrong maxima')
        # Producers enumerate row masks in two different orders. Sort by
        # template and V, comparing the *entire* records, not just keys.
        def joint(x): return x['abc'],x['v']
        require(sorted(doc['large'],key=joint)==sorted(large,key=joint) and doc['singles']==sorted(singles) and
                doc['edges']==list(map(list,sorted(pairs))),'coordinate graph')
        seven=[list(t) for t in combinations(sorted(singles),7) if all(p in pairs for p in combinations(t,2))]
        require(seven==doc['cliques'],'clique support')
    info=dict(code=dense,u=source(dense),column=partner(dense),size=k,templates=len(bases),rows=len(rows),pairs=sum(hist.values()),
              histogram=dict(sorted(hist.items())),vertices=len(singles),edges=len(pairs),
              n94=len(results),n95=len(champions),rejected94=sum(z.bit_count()==94 for z in failures),
              rejected95=sum(z.bit_count()==95 for z in failures),
              tops={str(t):n for t,n in sorted(Counter(champions.values()).items())},
              U={str(t):n for t,n in sorted(Counter(results.values()).items())})
    return info,results,failures,champions


def reflect(z):
    return mask([149-x for x in positions(z)])


def profile(z):
    return [sum((x-1)%5==c for x in positions(z)) for c in range(5)]


def census(domains):
    stats={}
    accepted=set()
    rejected=set()
    winners=set()
    docs=json.loads((ROOT/'run/photos.json').read_text())
    require(set(docs)==set(map(str,VS)),'all long pairs')
    pure_cliques=0
    for v in VS:
        meta=docs[str(v)]
        require((meta['u'],meta['v'])==(source(v),partner(v)),'fixture direction')
        for k in (20,21,22,23):
            rows=[x for x in domains[k] if x<1<<29]
            require(all(not ap(z,29) for z in rows),'intra-column progression')
            info,ys,ns,ts=census_one(v,k,rows)
            stats[f'{v}_{k}']=info
            print('checked',v,k,len(ys),len(ns),len(ts),info['tops'],flush=True)
            if k==23: require(len(ys)==44 and not ts,'four full columns')
            if k==22: require(not ts and len(ys)=={3:1605,4:1078,13:714}[v],'22-site regression')
            if k==21: require(len(ts)=={3:6,4:0,13:6}[v] and len(ys)=={3:528,4:137,13:285}[v],'21-site regression')
            accepted.update(ys)
            accepted.update(ts)
            rejected.update(ns)
            winners.update(ts)
            if k!=20: continue
            require(len(ys)=={3:311,4:466,13:631}[v] and len(ts)=={3:0,4:0,13:6}[v],'20-site counts')
            full=[fixture(f'run/{name}.txt',95) for name in meta['full']]
            require(len(full)==len(ts) and set(full)==set(ts),'all top witnesses')
            top=ts if v==13 else ys
            cards=[]
            for desc in meta['photos']:
                z=fixture('run/'+desc['name']+'.txt',desc['length'])
                require(z in top and top[z]==tuple(desc['pins']),'Lean photo source')
                cards.append(z)
            require(len(cards)==len(set(top.values())) and {top[x] for x in cards}==set(top.values()),'shapes')
            failed=meta['failure']
            graph=json.loads((ROOT/f'run/pair{v:02d}.json').read_text())
            require(failed in graph['large'] and failed['conflicts'],'failure key')
            m=fixture(f'run/conflict{v}.txt',89+len(failed['pool']))
            require(m==templates(v)[tuple(failed['abc'])]|inflate(partner(v),failed['v'])|mask(failed['pool']) and m in ns,'conflict')
            require(meta['cliques']==graph['cliques'] and len(meta['cliques'])=={3:683,4:30,13:163}[v],'seven lists')
            edges={t for q in meta['cliques'] for t in combinations(q,2)}
            require(meta['edges']==list(map(list,sorted(edges))),'edge list')
            for a,b in sorted(edges):
                z=fixture(f'run/edge{v}_{a}_{b}.txt',91)
                sizes=[23]*5
                sizes[source(v)]=2
                sizes[partner(v)]=20
                require(z&mask((a,b))==mask((a,b)) and profile(z)==sizes,'pair photo')
                accepted.add(z)
            core=cards[0]^mask(top[cards[0]])
            for i,q in enumerate(meta['cliques']):
                z=fixture(f'run/clique{v}_{i}.txt',96)
                require(z==core|mask(q) and not ap(core),'same template and V')
                pure_cliques+=int(ap(mask(q)))
                rejected.add(z)
            for z,t in ts.items(): rejected.update(z|1<<i for i in sparse(v) if i not in t)
    for u,r in product((0,1),range(7)):
        pure=fixture(f'run/pure{u}_{r}.txt',7)
        fix=fixture(f'run/repair{u}_{r}.txt',7)
        hits=[i for i,x in enumerate(positions(pure)) if ap(pure^(1<<x))]
        require(profile(pure)[u]==7 and profile(fix)[u]==7 and (pure^fix).bit_count()==2 and hits==[r],'seven U subsets')
        rejected.add(pure)
        accepted.add(fix)
    require(len(winners)==18 and len({reflect(z) for z in winners}|winners)==36,'reflected census')
    require(pure_cliques>0,'pure cliques')
    require(all(not ap(z) and not ap(reflect(z)) and reflect(reflect(z))==z and
                profile(reflect(z))==[profile(z)[i] for i in (2,1,0,4,3)] for z in accepted),'reflection')
    require(all(ap(z) for z in rejected) and not accepted&rejected,'negative sign')
    stats.update(total_95=len(winners),reflected_union_95=36,new_95=sum(stats[f'{v}_20']['n95'] for v in VS),
                 pure_U=14,pure_cliques=pure_cliques,first_layer_pairs=sum(stats[f'{v}_20']['pairs'] for v in VS),
                 false_cliques=sum(len(c['cliques']) for c in docs.values()),edge_photos=sum(len(c['edges']) for c in docs.values()))
    return stats,list(map(positions,sorted(accepted))),list(map(positions,sorted(rejected)))


if __name__=='__main__':
    stats,good,bad=census(odd_even())
    print('corpus',len(good),len(bad),stats['first_layer_pairs'],flush=True)
