#!/usr/bin/env python3
"""Accepted-input binding only; never executes Lean."""
from pathlib import Path
import hashlib, importlib.util, json, re
PACKET=Path(__file__).resolve().parent
PREFIX='P196.Actual196NongrowthAdjacency.'
TARGETS=[PREFIX+n for n in ('TwoNongrowthPrefix','TwoNongrowthAncestry','TwoNongrowthBeforeNine')]
ENDPOINTS={TARGETS[0]:['double_prefix','prefix_bounds','two_nongrowth_prefix'],TARGETS[1]:['coarse_prefix_inverse','no_two_step_coarse_prefix','numeric_two_step_coarse_prefix_impossible','numeric_after_two_coarse_prefix_impossible'],TARGETS[2]:['two_nongrowth_before_two_nines','canonical_001000_prefix','actual196_001000_prefix','actual196_001000_excludes_palindrome']}
SOURCE_HASHES=dict(zip(TARGETS,('53cdba87d9668b2469cde8a6fe5879a7a2dd3f353a20f8eacf203b5d7eb5ebc5','acb56d6f788e1db2df2f1d4c3572fdf716f094f4dc7b6346a67a1a8c70ee4580','7838798d356aeb271d65ccfdebca37c46f664eac31749b1dedb593af33f01f72')))
TOOLCHAIN='leanprover/lean4:v4.19.0'
CACHE_KEY='lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-5b334ea028bc39250d906c2248188b7db70b8539-51659011572-1'
ALLOWED={'propext','Classical.choice','Quot.sound'}
def sha(path):
 h=hashlib.sha256()
 with Path(path).open('rb') as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()
def read(path):return json.loads(Path(path).read_text())
def relative_file(name):
 assert isinstance(name,str) and name and not Path(name).is_absolute()
 p=(PACKET/name).resolve()
 assert p.is_relative_to(PACKET.resolve()) and p.is_file(),'missing or escaping input: '+name
 return p
def bound_file(e,kind,optional=False):
 name,digest=e.get(kind+'_path'),e.get(kind+'_sha256')
 if name is None or digest is None:
  assert optional and name is None and digest is None,'incomplete binding: '+kind
  return None
 assert re.fullmatch(r'[0-9a-f]{64}',digest)
 p=relative_file(name);assert sha(p)==digest,'input hash changed: '+name
 return p
def check_receipt(e,source,obj,trace):
 a=e['acceptance'];p=bound_file(a,'receipt');d=read(p);m=e['module'];sh=sha(source);oh=sha(obj)
 if a['kind']=='canonical_report':
  assert trace is not None,'canonical key requires the actual Lake trace'
  assert d['status']=='passed' and d['errors']==[] and d['toolchain']==TOOLCHAIN
  assert d['source_modules_sha256'][m]==sh and d['phases']['kernel_replay']['status']=='passed'
  key=hashlib.sha256(TOOLCHAIN.encode()+obj.read_bytes()+trace.read_bytes()).hexdigest()
  assert d['phases']['kernel_replay']['accepted_module_keys'][m]==key
  return {'kind':a['kind'],'receipt_sha256':sha(p),'source_commit':d['source_commit'],'accepted_key':key}
 if a['kind']=='r73_direct_result':
  assert trace is None,'no invented trace for direct Lean'
  assert d['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
  if m==d['module']:
   assert d['source_sha256']==sh and d['object_sha256']==oh
   records=d['records'];assert [r['stage'] for r in records]==['compile','replay','audit']
   for r in records:
    assert r['exit_code']==0 and r['status']=='PASS' and r['source_sha256']==sh and r['object_sha256']==oh
    if r['stage']!='compile':assert r['input_object_sha256']==oh
  else:
   assert m in {'P196.N152CarrySeparation.'+n for n in ('CarrySeparation','TraceExit','NeutralRunInverse')}
   records=[r for r in d['dependency_replay_records'] if r['command'][-1]==m];assert len(records)==1
   r=records[0];assert r['exit_code']==0 and r['status']=='PASS' and r['source_sha256']==sh
   assert r['input_object_sha256']==r['object_sha256']==oh
  return {'kind':a['kind'],'receipt_sha256':sha(p),'source_commit':d['source_commit'],'workflow_run':d['workflow_run'],'accepted_key':None,'basis':'actual source-bound object replay; no Lake trace/key claimed'}
 raise ValueError('unreviewed original receipt schema: '+str(a['kind']))
def preflight():
 c=read(PACKET/'control.json');assert c['toolchain']==TOOLCHAIN and c['checker_cache_key']==CACHE_KEY
 archive=relative_file(c['input_archive']['path']);assert archive.stat().st_size==c['input_archive']['bytes'] and sha(archive)==c['input_archive']['sha256']
 identity_path=bound_file({'receipt_path':c['checker_identity_receipt'],'receipt_sha256':c['checker_identity_receipt_sha256']},'receipt');identity=read(identity_path)
 assert identity['cache_key']==CACHE_KEY and identity['source_commit']==c['checker_source_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f'
 assert identity['binary_sha256']==c['checker_binary_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
 assert identity['binary_bytes']==c['checker_binary_bytes']==154840392 and identity['tracked_changes']==[]
 assert identity['local_runtime_identity_substituted'] is False
 assert sha(PACKET/'source_closure.json')==c['source_closure_sha256']
 assert sha(PACKET/'lean_source.py')==c['rules_sha256']=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
 spec=importlib.util.spec_from_file_location('original_p196_rules',PACKET/'lean_source.py');rules=importlib.util.module_from_spec(spec);spec.loader.exec_module(rules)
 closure=read(PACKET/'source_closure.json');assert closure['targets']==TARGETS and len(closure['modules'])==19
 sources={}
 for m in TARGETS:
  p=relative_file('sources/'+m.split('.')[-1]+'.lean.txt');assert sha(p)==SOURCE_HASHES[m]==closure['modules'][m]['source_sha256']
  text=p.read_text();clean=rules.strip(text);assert rules.imports(text)==closure['modules'][m]['imports']
  assert not list(rules.banned_matches(clean)) and not list(rules.meta_matches(clean))
  assert not re.search(r'set_option\s+(?:autoImplicit\s+true|warningAsError\s+false|Elab\.async\s+true)',clean)
  assert re.findall(r'^#print axioms\s+(\S+)',text,re.M)==ENDPOINTS[m]
  sources[m]=str(p)
 if c['status']!='READY' or c['dependencies_manifest_sha256'] is None:
  return {'status':'BLOCKED_PENDING_ACCEPTED_INPUTS','native_proof_executions':0,'targets':TARGETS,'blocked_modules':c['blocked_modules'],'source_review':'three exact source files checked; no new theorem acceptance'}
 manifest_path=relative_file(c['dependencies_manifest']);assert sha(manifest_path)==c['dependencies_manifest_sha256'];manifest=read(manifest_path)
 assert manifest['status']=='READY' and manifest['toolchain']==TOOLCHAIN
 records=manifest['records'];expected=set(closure['modules'])-set(TARGETS)
 assert len(records)==16 and {r['module'] for r in records}==expected
 identities=[]
 for e in records:
  assert e['status']=='accepted';m=e['module'];src=bound_file(e,'source');obj=bound_file(e,'object');trace=bound_file(e,'trace',True)
  assert sha(src)==closure['modules'][m]['source_sha256'];imports=rules.imports(src.read_text());assert imports==closure['modules'][m]['imports']
  assert all(x in expected or x=='Std' for x in imports)
  accepted=check_receipt(e,src,obj,trace)
  identities.append({'module':m,'source_path':str(src),'source_sha256':sha(src),'object_path':str(obj),'object_sha256':sha(obj),'trace_path':str(trace) if trace else None,'trace_sha256':sha(trace) if trace else None,'acceptance':accepted})
 available=set(expected)
 for m in TARGETS:
  assert set(closure['modules'][m]['imports'])<=available;available.add(m)
 packet_bindings={str(p):sha(p) for p in PACKET.rglob('*') if p.is_file() and '__pycache__' not in p.parts}
 return {'status':'READY','native_proof_executions':0,'control_sha256':sha(PACKET/'control.json'),'dependencies_manifest_sha256':sha(manifest_path),'sources':sources,'dependencies':identities,'targets':TARGETS,'endpoint_count':11,'packet_bindings':packet_bindings,'checker_identity':identity,'checker_identity_receipt_sha256':sha(identity_path)}
