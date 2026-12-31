"""Short single-file developmental Lean checks. The cold build never reads these oleans."""
from pathlib import Path
import subprocess
import os
import sys
import shutil
from gate import R, old, json, need

if __name__=='__main__':
    need(json.loads((R/'gate/result.json').read_text())['all_passed'],'gate')
    dst=R/'dev'/sys.argv[1]
    dst.mkdir(parents=True)
    libs=old()
    previous=[str(dst)]+[str(R/'dev'/x) for x in sys.argv[2].split(',') if x]
    previous+=list(dict.fromkeys(str(f.parent) for f in libs.values()))
    env={**os.environ,'LEAN_PATH':os.pathsep.join(previous)}
    for mod in sys.argv[3:4]:
        filename=mod+'.lean'
        src=R/'dev'/sys.argv[4]/filename
        shutil.copyfile(R/'lean/lean-toolchain',src.parent/'lean-toolchain')
        shutil.copyfile(src,dst/filename)
        print('check',mod,flush=True)
        p=subprocess.run(['prlimit','--cpu=20','--','lean','-j1','-s8192','-o',dst/(mod+'.olean'),filename],
                         cwd=R/'dev'/sys.argv[4],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=120)
        (dst/(mod+'.log')).write_text(p.stdout)
        print(p.stdout,flush=True)
        if p.returncode:
            sys.exit(p.returncode)
