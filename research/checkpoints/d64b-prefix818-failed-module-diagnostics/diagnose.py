#!/usr/bin/env python3
"""Recover missing dependency objects and capture two unfinished818 targets; no proof gate."""
from pathlib import Path
import hashlib, json, os, resource, shutil, subprocess, time, traceback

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
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
record={'status':'INCOMPLETE_DIAGNOSTICS_ONLY','source_commit':SOURCE,
 'diagnostic_commit':os.environ.get('GITHUB_SHA'),'branch':BRANCH,
 'run_id':os.environ.get('GITHUB_RUN_ID'),'run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),
 'original_failed_run':51578825036,'original_failed_artifact':17766435267,
 'original_unavailable_cache_key':CACHE,'targets':TARGETS,'compiler_invocation_count':'Not inferred from one Lake build','original_queries':0,
 'official_replays':0,'P196_status':'UNRESOLVED',
 'canonical_gate_claimed':False,'dependency_object_recovery_may_rebuild_unchanged_sources':True,
 'source_proof_checks_are_not_new_mathematical_results':True}
save()
try:
 assert os.environ['GITHUB_REF_NAME']==BRANCH
 assert os.environ['GITHUB_EVENT_NAME']=='push'
 assert git('rev-parse','HEAD')==os.environ['GITHUB_SHA']
 assert git('merge-base',SOURCE,'HEAD')==SOURCE
 record['cache_restore']={'cache_hit':os.environ.get('CACHE_HIT'),'matched_key':os.environ.get('MATCHED_CACHE_KEY')}
 save()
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
 # Lake reconstructs only missing or stale prerequisites of these exact targets.
 dependencies=set();pending=list(TARGETS)
 while pending:
  name=pending.pop()
  for imp in m['modules'][name]['imports']:
   if imp.startswith('P196.') and imp not in dependencies:
    dependencies.add(imp);pending.append(imp)
 assert not set(TARGETS)&dependencies
 def object_state(module):
  prefix=LEAN/'.lake/build/lib/lean'/Path(*module.split('.'))
  return {suffix:{'sha256':sha(prefix.with_suffix(suffix)),'bytes':prefix.with_suffix(suffix).stat().st_size}
   for suffix in ['.olean','.trace'] if prefix.with_suffix(suffix).is_file()}
 record['dependency_modules']=sorted(dependencies)
 record['objects_before']={n:object_state(n) for n in sorted(dependencies|set(TARGETS))}
 record['missing_dependency_objects_before']=[n for n in sorted(dependencies)
   if '.olean' not in record['objects_before'][n]]
 save()
 version=subprocess.run(['lake','env','lean','--version'],cwd=LEAN,capture_output=True,text=True,timeout=120)
 assert version.returncode==0 and '4.19.0' in version.stdout
 record['compiler_version']=version.stdout.strip()
 for module,expected in TARGETS.items():
  assert sha(ROOT/m['modules'][module]['path'])==expected
 command=['lake','build',*sorted(TARGETS)]
 record['command']=command;record['build_invocations']=1
 record['status']='BUILD_STARTED_DIAGNOSTICS_ONLY';save()
 log=OUT/'two_targets.full.log';started=time.monotonic()
 with log.open('wb') as output:
  try:
   process=subprocess.run(command,cwd=LEAN,stdout=output,stderr=subprocess.STDOUT,
     timeout=3600,preexec_fn=limits)
   record['returncode']=process.returncode;record['status']='COMPLETED_BUILD_DIAGNOSTICS_ONLY'
  except subprocess.TimeoutExpired:
   record['returncode']=None;record['status']='BUILD_WALL_TIMEOUT_DIAGNOSTICS_ONLY'
 record['elapsed_seconds']=time.monotonic()-started
 record['full_log']={'path':log.name,'sha256':sha(log),'bytes':log.stat().st_size}
 record['objects_after']={n:object_state(n) for n in sorted(dependencies|set(TARGETS))}
 record['exported_files']=[]
 # Exact project-object exports survive later cache eviction; no import/replay claim is attached.
 for module in sorted(dependencies|set(TARGETS)):
  prefix=LEAN/'.lake/build/lib/lean'/Path(*module.split('.'))
  for p in sorted(prefix.parent.glob(prefix.name+'.*')):
   if not p.is_file():continue
   target=OUT/'project_objects'/p.relative_to(LEAN/'.lake/build/lib/lean')
   target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,target)
   record['exported_files'].append({'path':str(target.relative_to(OUT)),
      'sha256':sha(target),'bytes':target.stat().st_size,'module':module,
      'source_sha256':m['modules'][module]['sha256']})
 save()
 print('BEGIN_EXACT_TWO_TARGET_BUILD_DIAGNOSTICS',flush=True)
 print(log.read_text(errors='replace'),flush=True)
 print('END_EXACT_TWO_TARGET_BUILD_DIAGNOSTICS',flush=True)
 print('DIAGNOSTIC_RESULT='+json.dumps({k:record.get(k) for k in
   ['status','returncode','elapsed_seconds','cache_restore','missing_dependency_objects_before',
    'full_log','canonical_gate_claimed','official_replays','original_queries']}),flush=True)

except BaseException:
 record['status']='FAILED_OR_INTERRUPTED_DIAGNOSTICS_ONLY';record['error']=traceback.format_exc();save()
 raise
