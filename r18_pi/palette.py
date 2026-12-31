"""Six colors after splitting on the first pivot actually present, paying binary rules once."""
from cores import *
from random import Random


def coloring(vertices,n,fees,rng):
    high=10**8
    # A failed triple/edge certificate creates a separation constraint, not a ban.
    toll={(x,y):fees.get((min(x,y),max(x,y)),high) for x in vertices for y in vertices if x!=y}
    adj={x:{y for y in vertices if x!=y and toll[x,y]>=high} for x in vertices}
    bags=[[] for i in range(n)]
    def put(x,g): return sum(toll[x,y] for y in g)
    def order(x): return sum(bool(adj[x].intersection(g)) for g in bags),len(adj[x]),rng.random()
    def fill(xs):
        if not xs: return True
        x=max(xs,key=order)
        opts=[g for g in bags if g and not adj[x].intersection(g)]
        if [] in bags: opts.append(bags[bags.index([])])
        for g in sorted(opts,key=lambda b:put(x,b)+rng.randint(0,30)):
            g.append(x)
            if fill(xs-{x}): return True
            g.pop()
        return False
    if not fill(set(vertices)): return None
    seq=list(vertices)
    for _ in range(4):
        rng.shuffle(seq)
        for x in seq:
            for g in bags:
                if x in g: g.remove(x)
            min(bags,key=lambda b:put(x,b)).append(x)
        for a,b in combinations(range(n),2):
            for x in list(bags[a]):
                u=[z for z in bags[a] if z!=x]
                for y in list(bags[b]):
                    w=[z for z in bags[b] if z!=y]
                    if put(y,u)+put(x,w)<put(x,u)+put(y,w):
                        bags[a],bags[b]=u+[y],w+[x]
                        break
    return sorted(sorted(g) for g in bags)


def choose(v,entry):
    pts=sites(v)
    raw={tuple(map(int,k.split(','))):c for k,c in entry['fees'].items()}
    rng=Random(v+1818)
    trials=[]
    def solve(order):
        paid=set()
        # Build the all-missing branch first, then prepend individual guards.
        tree={}
        for i in range(len(order),-1,-1):
            guard=order[i:i+1]
            take=[x for x in pts if x not in order[:i+1]]
            fees={}
            which={}
            for pair in combinations(take,2):
                opts=[]
                for p in (pair,guard+pair):
                    t=tuple(sorted(p))
                    if t in raw: opts.append((1 if p in paid else raw[t]+(6 if len(t)==3 else 0),p))
                if opts: fees[pair],which[pair]=min(opts)
            bags=coloring(take,6-len(guard),fees,rng)
            if not bags: return
            paid.update(which[p] for g in bags for p in combinations(g,2))
            if guard:
                tree=dict(split=guard[0],yes=dict(bags=[list(guard)]+bags),no=tree)
            else: tree=dict(bags=bags)
        score=sum(raw[tuple(sorted(p))] for p in paid)
        trials.append((score,order,dict(tree=tree,labels=sorted(paid))))
    viable=entry['viable']
    def options(cut):
        # Restrict to orders whose present cases can each be five-colored.
        def visit(order,left):
            if not left:
                yield order
                return
            for p in sorted(left):
                if p not in viable:
                    xs=[x for x in pts if x!=p and x not in order]
                    links={(x,y) for x,y in combinations(xs,2)
                           if (x,y) not in raw and tuple(sorted((p,x,y))) not in raw}
                    if next(cliques(links,6,xs),None) or not tint(links,5,xs): continue
                yield from visit(order+(p,),left-{p})
        yield from visit((),set(cut))
    for cut in sorted(entry['cuts'],key=lambda c:sum(p not in viable for p in c)):
        for order in options(cut):
            for i in range(2 if len(order)>=3 else 5): solve(order)
            if len(trials)>=72: break
        if len(trials)>=72: break
    need(trials,f'no six-color cover {v}')
    cost,order,best=min(trials,key=lambda x:x[0])
    print('cover',v,order,cost,len(best['labels']),Counter(map(len,best['labels'])),flush=True)
    return best


if __name__=='__main__':
    costs=json.loads((R/'run/cores.json').read_text())
    result={v:choose(v,costs[str(v)]) for v in SIZE}
    with (R/'run/colors.json').open('x') as f: json.dump(result,f,indent=1)
