"""Sequential development tasks. Independent failures retained and returned together."""
from pathlib import Path
from subprocess import CalledProcessError,run
import sys

ROOT=Path(__file__).resolve().parent
CORE='FlankRows FlankMeter FlankRoute AfterFlank FlankMargin FlankLayer'.split()


def command(*args):
    run(['python3','-B',*args],cwd=ROOT,check=True)


if __name__=='__main__':
    failures=[]
    for task in sys.argv[1:]:
        print('stage',task,flush=True)
        try:
            if task=='core': command('dev.py','core1','',*CORE)
            elif task=='tables':
                command('cores.py')
                command('palette.py')
                command('bundles.py')
            else: command(task+'.py')
        except CalledProcessError as e:
            print('failed step',task,e,flush=True)
            failures.append(task)
    if failures: raise SystemExit('failed: '+', '.join(failures))
