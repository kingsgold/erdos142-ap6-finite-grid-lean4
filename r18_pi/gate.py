"""r18 entry. Verify all prior archives plus the r17 k=7 fixtures."""
from pathlib import Path
import hashlib
import json
import os
import sys

R=Path(__file__).resolve().parent
sys.path.insert(0,str(R.parent))
from r17_pi import gate as previous
from r17_pi.gate import need,encode,triple
PREV=R.parent/'r17_pi'
AUDIT=PREV/'lead_audit'


def frozen():
    data={}
    for top in sorted(R.parent.iterdir()):
        if top==R or top.name in ('.git','.env') or top.name.startswith('.env.'):
            continue
        for f in (sorted(top.rglob('*')) if top.is_dir() else [top]):
            if f.name.startswith('.env') or not f.is_file():
                continue
            need(not f.is_symlink(),'symlink')
            st=f.stat()
            with f.open('rb') as file:
                code=hashlib.file_digest(file,'blake2b').hexdigest()
            data[str(f.relative_to(R.parent))]=[st.st_size,st.st_mtime_ns,st.st_mode,code]
    return data


def old():
    result=json.loads((AUDIT/'audit_r17_pi.json').read_text())
    root=AUDIT/result['cold']
    need(json.loads((root/'result.json').read_text())==result and result['all_passed'] is True and
         result['residual_check']=='conditional on Eleven.Rest' and result['all_k7_closed'] is False and
         result['remaining_k7']==[[0,3],[0,4],[1,3],[3,0],[3,1],[3,2],[3,4]] and
         result['open_k']==list(range(7,14)) and result['auto_submit'] is False,
         'r17 verdict')
    libs=previous.old()
    need(list(libs)==result['prior_imports'],'prior imports')
    stage=root/'proof/.lake/build/lib/lean'
    for f in libs.values():
        need(f.read_bytes()==(stage/f.name).read_bytes(),'prior library drift')
    for name in result['lean']['replayed']:
        f=name+'.lean'
        need((PREV/'lean'/f).read_bytes()==(root/'proof'/f).read_bytes(),f)
        replay=(root/('replay_'+name+'.log')).read_text()
        need([s for s in replay.splitlines() if s.startswith('replaying ')]==['replaying '+name]
             and not any(x in replay for x in ['warning:','error:','sorryAx']),'replay '+name)
        libs[name]=stage/(name+'.olean')
        need(libs[name].is_file(),name)
    need(len(libs)==843,'imports')
    return libs


def run(out):
    libs=old()
    result=previous.run(out)
    exe=out/'verify'
    samples=json.loads((PREV/'run/photos.json').read_text())
    need(set(samples)==set('012'),'r17 directions')
    pos=neg=0
    for v,c in samples.items():
        for item in c['photos']:
            triple(exe,(PREV/'run'/(item['name']+'.txt')).read_bytes(),148,item['length'],True)
            pos+=1
        for name in c['full']:
            triple(exe,(PREV/'run'/(name+'.txt')).read_bytes(),148,95,True)
            pos+=1
        for pair in c['edges']:
            x,y=pair
            triple(exe,(PREV/f'run/edge{v}_{x}_{y}.txt').read_bytes(),148,91,True)
            pos+=1
        for i in range(len(c['cliques'])):
            triple(exe,(PREV/f'run/clique{v}_{i}.txt').read_bytes(),148,96,False)
            neg+=1
        if c['failure']:
            triple(exe,(PREV/f'run/conflict{v}.txt').read_bytes(),148,89+len(c['failure']['pool']),False)
            neg+=1
    for u in (0,1):
        for d in range(7):
            triple(exe,(PREV/f'run/pure{u}_{d}.txt').read_bytes(),148,7,False)
            triple(exe,(PREV/f'run/repair{u}_{d}.txt').read_bytes(),148,7,True)
            pos+=1
            neg+=1
    need(result['positive_each']==356 and result['rejected_each']==91 and (pos,neg)==(222,187),'corpus')
    return dict(positive_each=578,rejected_each=278,prior_modules=list(libs))


if __name__=='__main__':
    dest=R/'gate'
    dest.mkdir(exist_ok=True)
    need(not any(dest.iterdir()),'entry directory must be empty')
    before=frozen()
    prior=json.loads((PREV/'gate/baseline.json').read_text())
    need(len(prior)==10253 and all(before.get(name)==value for name,value in prior.items()),'frozen prior')
    (dest/'baseline.json').write_text(json.dumps(before,indent=1)+'\n')
    answer=run(dest)
    need(before==frozen(),'baseline drift')
    answer.update(protected=len(before),all_passed=True)
    (dest/'result.json').write_text(json.dumps(answer,indent=2)+'\n')
    print('gate',len(before),len(answer['prior_modules']),answer['positive_each'],answer['rejected_each'])
