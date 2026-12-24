#!/usr/bin/env python3
"""Capture only two unfinished818 module diagnostics; no official proof gate."""
from pathlib import Path
import hashlib, json, os, resource, subprocess, time, traceback

ROOT=Path.cwd()
LEAN=ROOT/'lean'
OUT=Path(os.environ['RUNNER_TEMP'])/'d64b-prefix818-failed-module-diagnostics'
OUT.mkdir(parents=True,exist_ok=True)
SOURCE='d145243713997a74564ad1f1c2a27866aab58f8b'
BRANCH='research/d64b-prefix818-gates'
MANIFEST=ROOT/'research/checkpoints/d64b-prefix818-gates/manifest.json'
MANIFEST_SHA='813b7149fe5240ed2dedc12e849558f881ff1d7af95d3387a731f343391e124d'
CACHE='d64b-prefix818-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-d145243713997a74564ad1f1c2a27866aab58f8b-51578825036-1'
TARGETS={
 'P196.N228RootPrefix818.MinimumWidth':'94adea13d6a800e15fde058d28ea7e144174473744a89a0974b6e3cdd6f382e2',
 'P196.N228RootPrefix818.Phase15':'1dd94f560237f96cbe7490ffd224568ffb03b69d3f28114a7b45da4f56e4e01a'}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def git(*args):
 return subprocess.run(['git',*args],cwd=ROOT,check=True,capture_output=True,text=True).stdout.strip()
def save():
 body=json.dumps(record,indent=2,sort_keys=True)+'\n'
 tmp=OUT/'diagnostics.json.tmp';tmp.write_text(body);os.replace(tmp,OUT/'diagnostics.json')
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(600,600))
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
record={'status':'INCOMPLETE_DIAGNOSTICS_ONLY','source_commit':SOURCE,
 'diagnostic_commit':os.environ.get('GITHUB_SHA'),'branch':BRANCH,
 'run_id':os.environ.get('GITHUB_RUN_ID'),'run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),
 'original_failed_run':51578825036,'original_failed_artifact':17766435267,
 'exact_cache_key':CACHE,'targets':{},'Lean_launches':0,'original_queries':0,
 'official_replays':0,'P196_status':'UNRESOLVED',
 'canonical_gate_claimed':False,'completed_module_checks_repeated':False}
save()
try:
 assert os.environ['GITHUB_REF_NAME']==BRANCH
 assert os.environ['GITHUB_EVENT_NAME']=='push'
 assert git('rev-parse','HEAD')==os.environ['GITHUB_SHA']
 assert git('merge-base',SOURCE,'HEAD')==SOURCE
 assert os.environ.get('EXACT_CACHE_HIT')=='true','Required exact partial cache missing; no Lean launched'
 assert sha(MANIFEST)==MANIFEST_SHA
 m=json.loads(MANIFEST.read_text())
 for name,row in m['modules'].items():
  assert sha(ROOT/row['path'])==row['sha256'],name
 for name,expected in m['unchanged_tools_git_blobs'].items():
  assert git('hash-object','tools/'+name)==expected,name
 for name,expected in m['unchanged_lean_inputs_git_blobs'].items():
  assert git('hash-object','lean/'+name)==expected,name
 assert not os.environ.get('LEAN4CHECKER')
 assert (LEAN/'lean-toolchain').read_text().strip()==m['toolchain']
 for path in git('diff','--name-only',SOURCE,'HEAD').splitlines():
  assert path in {'.github/workflows/research-d64b-prefix818-failed-module-diagnostics.yml','.github/workflows/research-d64b-prefix818-gates.yml'} or path.startswith('research/checkpoints/d64b-prefix818-failed-module-diagnostics/'),path
 # A missing dependency stops diagnostics; Lake is never asked to rebuild it.
 dependencies=set();pending=list(TARGETS)
 while pending:
  name=pending.pop()
  for imp in m['modules'][name]['imports']:
   if imp.startswith('P196.') and imp not in dependencies:
    dependencies.add(imp);pending.append(imp)
 for name in sorted(dependencies):
  assert name not in TARGETS,'Target dependency requires a separate reviewed diagnostic order'
  p=LEAN/'.lake/build/lib/lean'/Path(*name.split('.'))
  assert p.with_suffix('.olean').is_file(),name
 record['dependency_objects_present']=len(dependencies);save()
 version=subprocess.run(['lake','env','lean','--version'],cwd=LEAN,capture_output=True,text=True,timeout=120)
 assert version.returncode==0 and '4.19.0' in version.stdout
 record['compiler_version']=version.stdout.strip()
 for module,expected in TARGETS.items():
  source=ROOT/m['modules'][module]['path'];assert sha(source)==expected
  short=module.rsplit('.',1)[1]
  log=OUT/(short+'.full.log');obj=OUT/(short+'.diagnostic.olean')
  cmd=['lake','env','lean','-j1','-o',str(obj),str(source.relative_to(LEAN))]
  item={'source_sha256':expected,'command':cmd,'status':'STARTED','started_ns':time.time_ns()}
  record['targets'][module]=item;record['Lean_launches']+=1;save()
  started=time.monotonic()
  with log.open('wb') as output:
   try:
    process=subprocess.run(cmd,cwd=LEAN,stdout=output,stderr=subprocess.STDOUT,
      timeout=1200,preexec_fn=limits)
    item['returncode']=process.returncode;item['status']='COMPLETED'
   except subprocess.TimeoutExpired:
    item['returncode']=None;item['status']='WALL_TIMEOUT'
  item['elapsed_seconds']=time.monotonic()-started
  item['log']={'path':log.name,'sha256':sha(log),'bytes':log.stat().st_size}
  if obj.exists():item['diagnostic_object']={'sha256':sha(obj),'bytes':obj.stat().st_size}
  item['official_replay_claimed']=False;save()
  print('BEGIN_EXACT_DIAGNOSTICS '+module,flush=True)
  print(log.read_text(errors='replace'),flush=True)
  print('END_EXACT_DIAGNOSTICS '+module,flush=True)
 record['status']='COMPLETED_FAILED_MODULE_DIAGNOSTICS_ONLY';save()
 print(json.dumps(record),flush=True)
except BaseException:
 record['status']='FAILED_OR_INTERRUPTED_DIAGNOSTICS_ONLY';record['error']=traceback.format_exc();save()
 raise
