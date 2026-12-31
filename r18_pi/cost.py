"""Costs of certificates for 20-point short partners. Reserve row 29 before matching."""
from sites import *
from functools import lru_cache,reduce
from operator import and_,or_


def greedy(ap,needbits):
    chosen=[]
    while needbits:
        v=max(ap,key=lambda row:(row[1]&needbits).bit_count(),default=None)
        if not v or not v[1]&needbits: return None
        needbits&=~v[1]
        chosen.append(v)
    return chosen


AP={v:[sum(1<<(a+i*d) for i in range(6)) for d in range(1,6) for a in range(29-5*d)] for v in SIZE}
FULL={v:(1<<n)-1 for v,n in SIZE.items()}


def packs(opts,n,used=0):
    if n==0: return ()
    if len(opts)<n: return None
    space=30-used.bit_count()
    if sum(x.bit_count() for x in opts[:n])>space: return None
    for i,x in enumerate(opts):
        if x.bit_count()*n>space: break
        t=packs([z for z in opts[i+1:] if not z&x],n-1,used|x)
        if t is not None: return (x,*t)


@lru_cache(None)
def fit(v,s,pr):
    k=10
    ss=tuple(1<<i for i in range(30) if s>>i&1)
    if len(ss)>=k: return ss[:k]
    more=packs([*pr,*(x for x in AP[v] if not x&s)],k-len(ss),s)
    if more is not None: return ss+more


@lru_cache(None)
def stock(v):
    present=[0]*149
    for j,abc in enumerate(sources(v)):
        for x in fixed(v,abc): present[x]|=1<<j
    lines=[]
    for u,t,others in mixed(v):
        cov=reduce(and_,(present[x] for x in others),FULL[v])
        if not cov: continue
        xs=sorted(list(u)+[1+V[v]+5*i for i in ids(t)]+list(others))
        need(len(xs)==6 and xs[5]-xs[0]==5*(xs[1]-xs[0]),'coordinate')
        lines.append((u,t,(xs[0],xs[1]-xs[0]),cov))
    return lines


@lru_cache(None)
def lookup(v,pins):
    choices={}
    for u,t,line,cov in stock(v):
        if u.issubset(pins): choices.setdefault(t,[]).append((line,cov))
    return choices


def obligations(v,pins):
    return {t:reduce(or_,(cc for line,cc in opts)) for t,opts in lookup(v,pins).items()}


def key(p): return ','.join(map(str,p))
