"""Generate complete proofs of the point restrictions and the coexisting witnesses."""
from bench import *

SPLIT={3:36,4:32,13:36}


def parts(v,data):
    bins=[[] for _ in range(SPLIT[v])]
    for card in sorted(data[str(v)],key=weight,reverse=True):
        min(bins,key=lambda b:sum(map(weight,b))).append(card)
    return bins


def name(v,i): return f'Flank{v}Part{i}'


def tree(case):
    if 'bags' in case:
        return f"(.leaf {case['bags']})"
    return f"(.split {case['split']} {tree(case['yes'])} {tree(case['no'])})"


def tail(v,cfg):
    return f'''def route : Eleven.Cases := {tree(cfg['tree'])}

theorem covers : Eleven.certify (shade {v}) route labels=true := by decide +kernel

theorem bound : Limit {v} := guarded (by unfold Valid; decide) covers pass

#print axioms covers
#print axioms bound
end Flank.V{v}
'''


def last(v,cfg):
    n=SPLIT[v]
    imports='\n'.join('import '+name(v,i) for i in range(n))
    labels='cards0.map Prod.fst'
    proof='chapter h ok0'
    for i in range(1,n):
        labels=f'({labels} ++ cards{i}.map Prod.fst)'
        proof=f'join ({proof}) (chapter h ok{i})'
    return f'''import FlankRoute
{imports}
namespace Flank.V{v}
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := {labels}

theorem pass {{l V : List Nat}} (h : Wide {v} l V) : Avoid l labels :=
  {proof}

#print axioms pass

'''+tail(v,cfg)


def examples(v,meta):
    result=f'''import FlankMargin
namespace Flank.V{v}
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
'''
    for i,item in enumerate(meta['photos']):
        label=item['name']
        _,n,*xs=map(int,(R/'run'/f'{label}.txt').read_text().split())
        m=sum(1<<x for x in xs)
        subset=[x for x in xs if (x-1)%5==U[v]]
        need(n==item['length'] and subset==item['pins'],'photo binding')
        a,b,c=COLS[v]
        result+=f'''
def sample{i} := photo {m}

theorem good{i} : Eleven.Dense {U[v]} {V[v]} sample{i} ∧ sample{i}.length={n} ∧
    column sample{i} {V[v]}=20 ∧ {subset} ⊆ sample{i} := by
  have g : Good sample{i} := check 148 {m} (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z={a} ∨ z={b} ∨ z={c} := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good{i}
'''
    return result+f'end Flank.V{v}\n'


def all_files():
    data=read()
    cfg=json.loads((R/'run/colors.json').read_text())
    photos=json.loads((R/'run/photos.json').read_text())
    files={}
    for v in SPLIT:
        for i,part in enumerate(parts(v,data)):
            need(part,'empty module')
            files[name(v,i)]=section(v,i,part)
        files[f'Flank{v}End']=last(v,cfg[str(v)])
        files[f'Flank{v}Examples']=examples(v,photos[str(v)])
    return files


if __name__=='__main__':
    data=read()
    for v in SPLIT:
        print('heavy',v,sorted([(sum(map(weight,b)),len(b),i) for i,b in enumerate(parts(v,data))],reverse=True)[:5])
    for mod,src in all_files().items():
        with (R/'lean'/(mod+'.lean')).open('x') as f: f.write(src)
