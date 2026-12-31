"""Cold verification. No imports from generators, palette search or developmental tests."""
from population import ROOT,VS,sparse,permanent,source,Counter,combinations,json,require,banks,inflate,mask,odd_even,census
from copy import deepcopy
from itertools import product
from math import prod
from population import occupancy,partner


def panels(v,defect=''):
    # Enumerate the third digit as complete blocks, independently of the producer's order.
    long,short=banks()
    a,b,d=permanent(v)
    middle=long
    last=short
    pitch=1156
    if defect=='wrong_column': a=source(v)
    bases=[]
    for k,z in enumerate(last):
        for j,y in enumerate(middle):
            for i,x in enumerate(long):
                ix=len(bases)
                require((ix%34,ix//34%len(middle),ix//pitch)==(i,j,k),'lane number')
                if defect=='rotate': x=long[(i+1)%34]
                bases.append(inflate(a,x)|inflate(b,y)|inflate(d,z))
    if defect=='missing_band': bases=bases[:-pitch]
    if defect=='reuse_band': bases[-pitch:]=bases[:pitch]
    if defect=='bad_pitch': bases[pitch-1]=bases[pitch]
    n=2312
    require(len(bases)==len(set(bases))==n,'lane coverage')
    require(all(z.bit_count()==69 and z<1<<149 for z in bases),'real sites only')
    pixels=[int(''.join('1' if z>>x&1 else '0' for z in reversed(bases)),2) for x in range(149)]
    return pixels,(1<<n)-1


def binding(v,board):
    # A bijection of ALL lanes does not change a universal constraint. Check
    # the declared digit-to-point mapping separately, including row 29.
    long,short=banks()
    cols=permanent(v)
    pixels,full=board
    for z,stride in zip(cols,(1,34,1156),strict=True):
        bank=short if z>=3 else long
        block=(1<<stride)-1
        factor=full//((1<<(stride*len(bank)))-1)
        for i in range(30-(z>=3)):
            tile=sum(block<<(j*stride) for j,r in enumerate(bank) if r>>i&1)
            require(pixels[1+z+5*i]==tile*factor,'wrong digit binding')


def test(v,pins,atom,pixels,full):
    rows,lines=atom
    if rows==[29]:
        require(not lines and 1+partner(v)+5*29>148,'border')
        return full
    require(lines and len(rows)==len(set(rows))>0 and all(0<=r<29 for r in rows),'row validity')
    points=set(pins)|{1+partner(v)+5*r for r in rows}
    active=0
    for a,d in lines:
        require(a>=1 and d>=1 and a+5*d<=148,'invalid progression')
        bits=full
        for x in range(a,a+6*d,d):
            if x not in points: bits&=pixels[x]
        require(bits!=0,'line without a real template')
        active|=bits
    return active


def examine(v,plan,board,domain):
    pins,main,supp=plan
    pixels,full=board
    require(all(x in sparse(v) for x in pins),'wrong sparse coordinate')
    # Per-row occupancy, independent of the recursive allocator.
    used=[0]*30
    at_least=[full]+[0]*11
    info=Counter(rules=1,atoms=len(main),supplements=len(supp))
    for atom in main:
        rows,lines=atom
        pay=test(v,pins,atom,pixels,full)
        info['lines']+=len(lines)
        for x in rows: pay&=~used[x]
        for x in rows: used[x]|=pay
        for n in range(11,0,-1): at_least[n]|=at_least[n-1]&pay
    require(used[29]==full,'missing short border')
    info['main_lanes']=at_least[11].bit_count()
    info['ten_only']=(at_least[10]&~at_least[11]).bit_count()
    info['supplement_lanes']=(full^at_least[11]).bit_count()
    info['last_row_charged']=used[29].bit_count()
    covered=at_least[11]
    for group in supp:
        info['extra_atoms']+=len(group)
        ready=full
        for atom in group:
            ready&=test(v,pins,atom,pixels,full)
            info['extra_lines']+=len(atom[1])
        require(ready,'empty supplement')
        rows=sum((g for g,seq in group),[])
        if len(group)==11 and len(rows)==len(set(rows)):
            info['ordinary']+=1
        else:
            require(len(group)>=7,'short head')
            sizes=[a[0] for a in group[:7]]
            require(all(len(set(t))==7 for t in product(*sizes)),'non-distinct head')
            # Independent full-domain test, not the kernel's three-digit encoding.
            allowed=(1<<185778)-1
            for rows,lines in group:
                occupied=allowed
                for x in rows: occupied&=domain[x]
                allowed^=occupied
            require(not allowed,'overlap survivor')
            info['overlap']+=1
            info['branches']+=prod(map(len,sizes))
        covered|=ready
    require(covered==full,'matching misses templates')
    return info


def palette(v,cfg,plans):
    labels={tuple(p) for p in cfg['labels']}
    require(len(labels)==len(plans) and cfg['labels']==[p[0] for p in plans],'rule binding')
    pts=set(sparse(v))
    require(all(len(z)==len(set(z)) and set(z)<=pts for z in labels),'pin domain')
    possible=set()
    def visit(node,yes,no):
        if 'split' in node:
            x=node['split']
            require(set(node)=={'split','yes','no'} and x in pts-no-set(yes),'invalid decision')
            return visit(node['yes'],yes+[x],no)+visit(node['no'],yes,no|{x})
        require(set(node)=={'bags'},'leaf label')
        bags=node['bags']
        xs=sum(bags,[])
        require(len(bags)==6 and len(xs)==len(set(xs)) and set(xs)==pts-no,'incomplete leaf')
        for bag in bags:
            require(bag==sorted(bag),'pair order')
            for p in combinations(bag,2):
                opts={prefix+p for r in range(len(yes)+1) for prefix in combinations(yes,r)}
                require(labels&opts,'conditional pair unpaid')
                possible.update(opts)
        return 1
    leaves=visit(cfg['tree'],[],set())
    require(labels<=possible and leaves>1,'unrelated rule or no cases')
    return leaves


def overlap(g):
    rows=sum((a[0] for a in g),[])
    return len(g)!=11 or len(set(rows))!=len(rows)


def failures(v,cfg,plans,board,domain):
    cases=['unpaid_edge','wrong_U','zero_difference','eleventh_missing','same_group_eleven_times',
           'no_supplement','deleted_head','wrong_coordinate','out_of_range','duplicate_row','wrong_digit',
           'missing_band','reuse_band','bad_pitch','wrong_column','merged_lanes','missing_table',
           'no_border','wrong_border','misassigned_guard','reversed_branches','collapsed_seventh']
    if v!=4: cases+=['v_only_key']
    base=next(p for p in plans if any(overlap(g) for g in p[2]))
    rotated=panels(v,'rotate')
    require(examine(v,base,rotated,domain)==examine(v,base,board,domain),'global bijection must preserve counts')
    rejected=[]
    for tag in cases:
        try:
            if tag in ('wrong_U','missing_table','unpaid_edge','misassigned_guard','reversed_branches'):
                c=deepcopy(cfg)
                tree=c['tree']
                if tag=='wrong_U':
                    while 'split' in tree: tree=tree['no']
                    next(g for g in tree['bags'] if g)[0]=149
                if tag=='missing_table': del tree['no']
                if tag=='misassigned_guard': tree['split']=next(z for z in sparse(v) if z!=tree['split'])
                if tag=='reversed_branches': tree['yes'],tree['no']=tree['no'],tree['yes']
                palette(v,c,plans if tag!='unpaid_edge' else plans[:-1])
            elif tag=='v_only_key':
                # Codes 03 and 13 share V, not their U or fixed columns.
                binding(16-v,board)
            elif tag in ('missing_band','reuse_band','bad_pitch','wrong_column'):
                binding(v,panels(v,tag))
            elif tag=='wrong_digit': binding(v,rotated)
            elif tag=='merged_lanes':
                # Pooling templates makes every point seen in any one template available in all.
                binding(v,([board[1] if z else 0 for z in board[0]],board[1]))
            else:
                p=deepcopy(base)
                i=1
                col=v
                if tag=='zero_difference': p[1][i][1][0][1]=0
                if tag=='eleventh_missing': p[1]=p[1][:10]; p[2]=[]
                if tag=='same_group_eleven_times': p[1]=[p[1][i]]*11; p[2]=[]
                if tag=='no_supplement': p[2]=[]
                if tag=='deleted_head':
                    p[2]=[g for g in p[2] if not overlap(g)]
                if tag=='collapsed_seventh':
                    extra=next(g for g in p[2] if overlap(g))
                    extra[6]=extra[5]
                if tag=='wrong_coordinate': col=4 if v!=4 else 3
                if tag=='out_of_range': p[1][i][0][0]=29
                if tag=='duplicate_row': p[1][i][0].append(p[1][i][0][0])
                if tag=='no_border': p[1]=p[1][1:]
                if tag=='wrong_border': p[1][0]=[[28],[]]
                examine(col,p,board,domain)
        except ValueError:
            rejected.append(tag)
    require(rejected==cases,'mutation escaped '+str((v,set(cases)-set(rejected))))
    return rejected


def audit_cards(domains):
    data=json.loads((ROOT/'run/commands.json').read_text())
    colors=json.loads((ROOT/'run/colors.json').read_text())
    out={}
    domain=occupancy([x for x in domains[20] if x<1<<29])
    for v in VS:
        grid=panels(v)
        binding(v,grid)
        plans=data[str(v)]
        cfg=colors[str(v)]
        leaves=palette(v,cfg,plans)
        total=Counter(leaves=leaves)
        for plan in plans: total+=examine(v,plan,grid,domain)
        require(total['main_lanes']+total['supplement_lanes']==len(plans)*grid[1].bit_count(),'totals')
        require(total['last_row_charged'] and total['ten_only'] and total['overlap'],'missing regression')
        print('proof checks',v,dict(total),flush=True)
        out[str(v)]=dict(**total,rejected=failures(v,cfg,plans,grid,domain))
    return out


if __name__=='__main__':
    report=audit_cards(odd_even())
    print('controls',sum(len(info['rejected']) for info in report.values()))
