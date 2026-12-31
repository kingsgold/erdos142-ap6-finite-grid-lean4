"""Development probes only. Does not update any prior verdict or import a development proof for audit."""
from pathlib import Path
from subprocess import run
import sys

R=Path(__file__).resolve().parent
sys.path.insert(0,str(R/'lead_audit'))


def command(*args):
    run(['python3','-B',*args],cwd=R,check=True)


def smoke():
    import emit
    data=emit.read()
    trial=[]
    for v in emit.SPLIT:
        bundles=emit.parts(v,data)
        heavy=max(range(len(bundles)),key=lambda i:sum(map(emit.weight,bundles[i])))
        for i in dict.fromkeys([0,heavy]): trial.append(emit.name(v,i))
    prior=sys.argv[-1]
    run_id=sys.argv[-2]
    command('dev.py','smoke'+run_id,prior,*(f'Flank{v}Examples' for v in emit.SPLIT),*trial)
    command('interface.py','iface'+run_id)
    command('trial.py','if'+run_id,'smoke'+run_id+','+prior,'Trial','iface'+run_id)


def check_graph():
    import check,gate
    check.bindings()
    graph=check.kernel.GRAPH
    gate.need(not set(graph)&set(gate.old()),'shadow')
    print('manifest',len(graph),sum(len(s.split()) for _,_,s in graph.values()),flush=True)


if __name__=='__main__':
    import independent
    if 'batch' in sys.argv:
        from subprocess import CalledProcessError
        command('emit.py')
        check_graph()
        failed=[]
        for script in ['proofs','census','lean']:
            try:
                if script=='proofs': command('lead_audit/independent.py')
                elif script=='census': command('lead_audit/population.py')
                else:
                    command('dev.py','core2','core1','AfterFlank','FlankMargin','FlankLayer')
                    smoke()
            except CalledProcessError as e:
                print('failed step',script,e,flush=True)
                failed.append(script)
        if failed: raise SystemExit('failures: '+', '.join(failed))
    if 'emit' in sys.argv: command('emit.py')
    if 'graph' in sys.argv: check_graph()
    if 'sample' in sys.argv: smoke()
    if 'proofs' in sys.argv: command('lead_audit/independent.py')
    if 'census' in sys.argv: command('lead_audit/population.py')
