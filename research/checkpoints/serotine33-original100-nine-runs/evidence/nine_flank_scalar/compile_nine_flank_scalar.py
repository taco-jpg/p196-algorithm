#!/usr/bin/env python3
"""Compile only the new NineFlankScalar target; record real command and outcome."""
import hashlib,json,os,resource,subprocess,time
from pathlib import Path
ROOT=Path('/workspace/scratch/28b42a0e9b1e/work')
MODULE=ROOT/'lean/P196/Direct196History100/NineFlankScalar.lean'
OBJECT=MODULE.with_suffix('.olean')
LOGROOT=ROOT/'nine_flank_scalar'
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3))
assert MODULE.with_name('NineBoundary.olean').is_file(),'Scalar object is not available; no compilation started.'
existing=list(LOGROOT.glob('compile[0-9][0-9].json'))
attempt=len(existing)+1
stem=f'compile{attempt:02}'
cmd=['timeout','1200','/tmp/lean419-r11/bin/lean','-j1','-DwarningAsError=true','-o',str(OBJECT),str(MODULE)]
env=os.environ.copy()
env.update({'LEAN_PATH':str(ROOT/'lean'),'LEAN_NUM_THREADS':'1'})
start=time.monotonic()
with (LOGROOT/(stem+'.log')).open('wb') as log:
    process=subprocess.run(cmd,cwd=ROOT/'lean',env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=limits)
receipt={'command':cmd,'cwd':str(ROOT/'lean'),'environment':{'LEAN_PATH':str(ROOT/'lean'),'LEAN_NUM_THREADS':'1'},'address_space_limit_bytes':3*1024**3,'source_sha256':digest(MODULE),'dependency_boundary_source_sha256':digest(MODULE.with_name('NineBoundary.lean')),'dependency_boundary_object_sha256':digest(MODULE.with_name('NineBoundary.olean')),'elapsed_seconds':time.monotonic()-start,'returncode':process.returncode,'object_sha256':digest(OBJECT) if process.returncode==0 and OBJECT.exists() else None,'status':'compiled_only' if process.returncode==0 else 'failed'}
(LOGROOT/(stem+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
print((LOGROOT/(stem+'.log')).read_text())
raise SystemExit(process.returncode)
