"""Discardable hints. Greedy matching for common lanes, explicit covers for the remainder."""
from price import *


def head(v,s,p):
    h=tuple(1<<i for i in sorted(ids(s)))
    k=4
    need(len(h)>=k,'missing forced head')
    fill=6-len(h)
    if fill<=0: return h+p
    opts=sorted([*p,*(z for z in AP[v] if not z&s)],key=int.bit_count)
    fs=packs(opts,fill,s)
    need(fs is not None,'no disjoint heads')
    return h+fs+tuple(z for z in p if z not in fs)


def schedule(v,obs,alt):
    used=[0]*30
    acc=[0]*5
    active=[]
    left=FULL[v]
    for stage,seq in enumerate([sorted(z for z in obs if z.bit_count()==1),
                               sorted(z for z in obs if z.bit_count()==2),list(AP[v])]):
        while seq and left:
            def claim(t):
                m=obs.get(t,FULL[v])&left
                for x in ids(t): m&=~used[x]
                return m
            if stage==0 or alt:
                t=max(seq,key=lambda z:claim(z).bit_count())
                seq.remove(t)
            else:
                t=seq.pop(0)
            m=claim(t)
            if m:
                active.append((t,m))
                for x in ids(t): used[x]|=m
                more(acc,m)
                left=lack(acc,v)
    return active,left


def finish(v,pins,obs,mask):
    extras=[]
    while mask:
        bit=mask&-mask
        s=sum(z for z,w in obs.items() if z.bit_count()==1 and w&bit)
        pairs=tuple(sorted(z for z,w in obs.items() if z.bit_count()==2 and not z&s and w&bit))
        group=fit(v,s,pairs) or head(v,s,pairs)
        active=reduce(and_,(obs.get(z,FULL[v]) for z in group),mask)
        need(active&bit,'supplement gap')
        extras.append((group,active))
        mask&=~active
    return extras


def rule(v,pins):
    obs=obligations(v,pins)
    active,left=schedule(v,obs,False)
    other,miss=schedule(v,obs,True)
    if not miss or not miss&~left and len(other)<len(active): active,left=other,miss
    extra=finish(v,pins,obs,left)
    def atom(t,w):
        rs=sorted(ids(t))
        if t in AP[v]:
            a,b=rs[:2]
            return rs,[(1+V[v]+5*a,5*(b-a))]
        return rs,[h for h,m in greedy(lookup(v,pins)[t],w)]
    border=[([29],[])]
    main=border+[atom(t,w) for t,w in active]
    fallback=[border+[atom(t,w) for t in g] for g,w in extra]
    return pins,main,fallback


def basic(gs):
    rows=sum([g for g,lines in gs],[])
    return len(gs)==11 and len(rows)==len(set(rows))


def measure(card):
    p,active,extra=card
    counts=Counter(rules=1,groups=len(active),lines=sum(len(h) for g,h in active),
                   ap=sum(len(g)==6 for g,h in active))
    for group in extra:
        counts['extra_groups']+=len(group)
        counts['extra_lines']+=sum(len(h) for g,h in group)
        if basic(group): counts['ordinary']+=1
        else:
            counts['overlap']+=1
            counts['branches']+=len(group[5][0])*len(group[6][0])
    return counts


def weight(card):
    c=measure(card)
    return c['groups']**2//65+c['lines']+c['extra_lines']+14*c['branches']


if __name__=='__main__':
    data=json.loads((R/'run/colors.json').read_text())
    result={}
    for v in SIZE:
        cards=[rule(v,tuple(p)) for p in data[str(v)]['labels']]
        print(v,dict(sum(map(measure,cards),Counter())),sum(map(weight,cards)),flush=True)
        print('heavy',sorted([(weight(c),c[0],len(c[1]),len(c[2])) for c in cards],reverse=True)[:5],flush=True)
        result[v]=cards
    with (R/'run/commands.json').open('x') as f: json.dump(result,f,separators=(',',':'))
