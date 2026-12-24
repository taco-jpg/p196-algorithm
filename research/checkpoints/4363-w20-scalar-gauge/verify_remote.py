"""Isolated remote build/replay. Existing project verifier and main are untouched.
All prerequisite source bytes are pinned. No solver or candidate search runs.
"""
from pathlib import Path
import hashlib,json,os,re,resource,shutil,subprocess,sys,time
root=Path(__file__).resolve().parent
repo=root.parents[2]
deps=root/'deps'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
pins={
 'P196.PaperCarryCentralizer.Classification':'e67679e6c5b101bed52d54a7ff0c63a80796f227df38e3f7cbba1c9940bdb99c',
 'P196.Drafts.Agent120NeutralBandCalibration.A120Base':'48ef6e2a65172a13d85a93692cee067086189583d71dfd7dc8b477c6db87160a',
 'P196.PaperCarryCentralizer.Words':'74871f299d5be24065c763ed3094202999719303388104f0b016ec920a840e6a'}
for module,expected in pins.items():
 rel=Path(*module.split('.')).with_suffix('.lean');src=repo/'lean'/rel
 assert sha(src)==expected,(module,'prerequisite source mismatch')
 dst=deps/rel;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
spec=root.parent/'4363-w20-t240'/'T240Spec.lean'
assert sha(spec)=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
shutil.copyfile(spec,root/'T240Spec.lean')
env=os.environ.copy();env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(root)+':'+str(deps)
version=subprocess.check_output(['lean','--version'],cwd=root,env=env,text=True)
assert 'version 4.19.0' in version,version
checker=Path(os.environ['P196_GAUGE_CHECKER']).resolve()
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
 os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
def run(module,action,args,cwd,source):
 log=root/(module.replace('.','_')+'-'+action+'.log')
 receipt=root/(module.replace('.','_')+'-'+action+'.json')
 data={'module':module,'action':action,'status':'RUNNING','source_sha256':sha(source),'lean_version':version.strip(),'args':args,'limits':{'address_bytes':8*1024**3,'cpu_seconds':1200,'wall_seconds':1200,'lean_threads':1,'cpu_affinity_count':1}}
 if action=='replay':data['checker_sha256']=sha(checker)
 receipt.write_text(json.dumps(data,indent=2)+'\n');start=time.monotonic();result=None
 try:
  with log.open('w') as out:
   result=subprocess.run(args,cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=limit,timeout=1200)
  data.update(exit_code=result.returncode,status='PASS' if result.returncode==0 else 'FAIL')
  obj=source.with_suffix('.olean')
  if result.returncode==0 and obj.exists():data['object_sha256']=sha(obj)
 except Exception as error:
  data.update(status='FAILED_EXCEPTION',error=repr(error))
  raise
 finally:
  data.update(seconds=time.monotonic()-start,log_sha256=sha(log),source_unchanged=data['source_sha256']==sha(source))
  receipt.write_text(json.dumps(data,indent=2)+'\n');print(json.dumps(data),flush=True);print(log.read_text(),flush=True)
 if result.returncode:sys.exit(result.returncode)
def export_verified(module,audit_module):
 out=root/'verified';out.mkdir(exist_ok=True)
 chosen=[('T240Spec',root),('GaugeDraft',root),(module,root)]+[(m,deps) for m in pins]
 for name,base in chosen:
  rel=Path(*name.split('.'))
  for suffix in ['.lean','.olean']:
   src=base/rel.with_suffix(suffix)
   dest=out/('deps' if base==deps else '')/rel.with_suffix(suffix)
   dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dest)
  for suffix in ['compile.json','compile.log','replay.json','replay.log']:
   src=root/(name.replace('.','_')+'-'+suffix)
   if src.exists():
    dest=out/'receipts'/src.name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dest)
 for suffix in ['compile.json','compile.log','axiom-audit.json']:
  src=root/(audit_module+'-'+suffix)
  if src.exists():shutil.copyfile(src,out/'receipts'/src.name)
 manifest=out/'MANIFEST.json'
 old=json.loads(manifest.read_text()) if manifest.exists() else {'verified_modules':[]}
 verified=sorted(set(old['verified_modules']+[module]))
 data={'status':'ONLY_SUCCESSFULLY_REPLAYED_NEW_MODULES','verified_modules':verified,
  'commit':os.environ.get('GITHUB_SHA'),'run_id':os.environ.get('GITHUB_RUN_ID'),
  'lean_version':version.strip(),'checker_sha256':sha(checker),
  'dependency_scope':'Pinned existing Spec, Draft and three published normalization dependencies, compiled with identical objects; new modules have their own successful official replay and axiom audit.',
  'files':{str(p.relative_to(out)):sha(p) for p in out.rglob('*') if p.is_file() and p!=manifest}}
 manifest.write_text(json.dumps(data,indent=2)+'\n')
for module in pins:
 rel=Path(*module.split('.')).with_suffix('.lean')
 run(module,'compile',['lean','-o',str(rel.with_suffix('.olean')),str(rel)],deps,deps/rel)
modules=['T240Spec','GaugeDraft','GaugeLists','GaugeListsAudit','GaugeFrame','GaugePhysical','GaugeCycle']
audit_endpoints={
 'GaugeListsAudit':['norm_eq_repository','norm_append','norm_complement','rawR_window','window_prefix','window_suffix','edge_raw_eq'],
 'GaugeFrame':['frame_checked','scalar_checked'],
 'GaugePhysical':['forward_physical','reverse_physical'],
 'GaugeCycle':['cycle_transport_of_edge','forward_cycles','reverse_cycles','exists_rotation_zero_iff_one']}
axioms={};allowed={'propext','Classical.choice','Quot.sound'}
for module in modules:
 run(module,'compile',['lean','-o',module+'.olean',module+'.lean'],root,root/(module+'.lean'))
 if module not in audit_endpoints:continue
 text=(root/(module+'-compile.log')).read_text()
 current={}
 for name,names in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text):
  current[name]=[x.strip() for x in names.split(',') if x.strip()]
 required={'W20ScalarGauge.'+n for n in audit_endpoints[module]}
 audit={'expected':sorted(required),'axioms':current,'status':'PASS' if required<=current.keys() and all(set(a)<=allowed for a in current.values()) else 'FAIL'}
 (root/(module+'-axiom-audit.json')).write_text(json.dumps(audit,indent=2)+'\n')
 assert audit['status']=='PASS',audit
 axioms.update(current)
 target='GaugeLists' if module=='GaugeListsAudit' else module
 run(target,'replay',[str(checker),target],root,root/(target+'.lean'))
 export_verified(target,module)
expected={'W20ScalarGauge.'+n for n in ['frame_checked','scalar_checked','forward_physical','reverse_physical','cycle_transport_of_edge','forward_cycles','reverse_cycles','exists_rotation_zero_iff_one']}
audit={'expected':sorted(expected),'axioms':axioms,'status':'PASS' if expected<=axioms.keys() and all(set(a)<=allowed for a in axioms.values()) else 'FAIL'}
(root/'REMOTE_AXIOM_AUDIT.json').write_text(json.dumps(audit,indent=2)+'\n')
assert audit['status']=='PASS',audit
summary={'status':'PASS','scope':'Isolated new gauge modules; no full-repository main gate or cap witness','prerequisite_source_pins':pins,'modules':{m:{'source_sha256':sha(root/(m+'.lean')),'object_sha256':sha(root/(m+'.olean'))} for m in modules}}
(root/'REMOTE_VERIFICATION.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary),flush=True)
