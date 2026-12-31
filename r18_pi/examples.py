"""Retain concrete joint extensions, false six-cliques and every real edge behind them."""
from cost import *
from compare import internal


def store(name,xs,ok):
    xs=sorted(xs)
    raw=encode(148,xs)
    triple(R/'gate/verify',raw,148,len(xs),ok)
    with (R/'run'/f'{name}.txt').open('xb') as f: f.write(raw)


def sample(v,p,proj,templates):
    rows,idx=proj
    obs=obligations(v,p)
    left=FULL[v]
    while left:
        bit=left&-left
        singles=sum(t for t,w in obs.items() if w&bit and t.bit_count()==1)
        pairs=[t for t,w in obs.items() if w&bit and t.bit_count()==2 and not t&singles]
        available=filtered((singles,pairs),idx,len(rows))
        if available:
            ms=templates[bit.bit_length()-1]
            return fixed(v,ms)|set(points(V[v],rows[next(ids(available))]))|set(p)
        stronger=reduce(and_,(w for t,w in obs.items() if w&bit),left)
        need(stronger&bit,'projection exclusion')
        left&=~stronger
    raise ValueError('missing edge')


def base(v,item): return fixed(v,item['abc'])|set(points(V[v],item['v']))


def examples(v):
    data=json.loads((R/f'run/pair{v:02d}.json').read_text())
    photos=[]
    # Archive every length-95 extension. Keep one proof photo for each top support.
    top=6 if v==13 else 5
    kind='fives' if top==5 else 'sixes'
    kept=set()
    full=[]
    for z in data['large']:
        for us in z[kind]:
            w=base(v,z)|set(us)
            if top==6:
                name=f'top{v}_{len(full)}'
                store(name,w,True)
                full.append(name)
            if tuple(us) in kept: continue
            kept.add(tuple(us))
            name=f'photo{v}_{len(photos)}'
            store(name,w,True)
            if not photos: anchor=base(v,z)
            photos.append(dict(name=name,pins=us,length=len(w)))
    need(len(full)==(6 if v==13 else 0) and len(photos)=={3:3,4:6,13:1}[v],'joint support')
    failure=next(z for z in data['large'] if z['conflicts'])
    store(f'conflict{v}',base(v,failure)|set(failure['pool']),False)
    edges={p for q in data['cliques'] for p in combinations(q,2)}
    proj=project(v)
    templates=list(sources(v))
    for p in sorted(edges):
        x,y=p
        store(f'edge{v}_{x}_{y}',sample(v,p,proj,templates),True)
    for i,q in enumerate(data['cliques']):
        store(f'clique{v}_{i}',anchor|set(q),False)
    print('fixtures',v,len(photos),len(full),len(edges),len(data['cliques']),sum(bool(internal(q)) for q in data['cliques']),flush=True)
    return dict(u=U[v],v=V[v],photos=photos,full=full,cliques=data['cliques'],edges=sorted(edges),failure=failure)


def pure():
    for u in (0,1):
        for r in range(7):
            # Exactly one six-term progression in a seven-set, obtained
            # by omitting the r-th point. Its ends are not always global ends.
            seq=tuple(1+u+5*i for i in (2,4,6,8,10,12))
            extra=1+u+5*(1+2*r)
            ys=sorted([*seq,extra])
            fix=sorted([*seq[:-1],extra,146+u])
            need(internal(ys)==[seq] and ys[r]==extra and not internal(fix),'U-only subsets')
            store(f'pure{u}_{r}',ys,False)
            store(f'repair{u}_{r}',fix,True)


if __name__=='__main__':
    pure()
    out={v:examples(v) for v in SIZE}
    with (R/'run/photos.json').open('x') as f: json.dump(out,f,indent=1)
