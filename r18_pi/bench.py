"""Test reduction costs one isolated plan at a time. These modules are not imported."""
from bundles import *
import sys


def atom(a): return f'({a[0]},{list(map(tuple,a[1]))})'


def atoms(gs): return '['+','.join(map(atom,gs))+']'


def show(r):
    pins,main,supp=r
    return '  ('+str(pins)+',\n    '+atoms(reversed(main))+',\n    ['+',\n     '.join(map(atoms,supp))+'])'


def section(v,k,rs):
    data=',\n'.join(map(show,rs))
    return f'''import FlankMeter
namespace Flank.V{v}
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def cards{k} : List Trays.Plan := [
{data}]

theorem ok{k} : cards{k}.all (passes {v})=true := by decide +kernel
#print axioms ok{k}
end Flank.V{v}
'''


def read(): return json.loads((R/'run/commands.json').read_text())


if __name__=='__main__':
    dst=R/'dev'/sys.argv[1]
    dst.mkdir()
    v=int(sys.argv[2])
    cards=sorted(read()[str(v)],key=weight,reverse=True)
    picked=[cards[int(i)] for i in sys.argv[3:]]
    print('bench',v,[(p[0],weight(p),len(p[1])) for p in picked],flush=True)
    (dst/'Trial.lean').write_text(section(v,0,picked))
