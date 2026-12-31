"""Check all split trees and the complete dispatch with explicit hypotheses for the cards."""
from emit import *


def test():
    top=(R/'lean/FlankEnd.lean').read_text()
    data=read()
    cfg=json.loads((R/'run/colors.json').read_text())
    body='import FlankLayer\n'+''.join(f'import Flank{v}Examples\n' for v in SPLIT)
    for v in SPLIT:
        mod=last(v,cfg[str(v)])
        body+=mod[mod.index('namespace'):mod.index('def labels')]
        xs=[p for part in parts(v,data) for p,t,s in part]
        body+=f'def labels : Groups := {xs}\n'
        frag=tail(v,cfg[str(v)])
        frag=frag.replace('theorem bound :',f'example (pass : ∀ {{l V}}, Wide {v} l V → Avoid l labels) :')
        body+=frag[:frag.index('#print axioms')]+f'end Flank.V{v}\n'
    body+=top[top.index('namespace'):top.index('theorem complete')]
    dispatch=top[top.index('theorem complete'):top.index('theorem reduce')]
    dispatch=dispatch.replace('theorem complete :','example (a : Limit 3) (b : Limit 4) (c : Limit 13) :')
    for v,name0 in zip((3,4,13),'abc'): dispatch=dispatch.replace(f'V{v}.bound ',name0+' ')
    body+=dispatch
    body+=top[top.index('theorem attains'):top.index('theorem sharp3')]
    body+='section\nvariable (complete : Finish)\ninclude complete\n'
    frag=top[top.index('theorem reduce'):top.index('theorem attains')]
    body+=frag.replace('(reduce rem)','(reduce complete rem)')
    body+=top[top.index('theorem sharp3'):top.index('#print axioms')].replace('=> upper (by','=> upper complete (by')
    return body+'end\nend Flank\n'


if __name__=='__main__':
    dst=R/'dev'/sys.argv[1]
    dst.mkdir()
    (dst/'Trial.lean').write_text(test())
