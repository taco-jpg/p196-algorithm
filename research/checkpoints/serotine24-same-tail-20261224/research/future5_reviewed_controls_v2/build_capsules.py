#!/usr/bin/env python3
"""Reconstruct new consumer bindings from preserved originals; no proof process.
The former 58-file controls were lost. New identities are intentional.
"""
from pathlib import Path
import ast, copy, difflib, hashlib, json, re
ROOT=Path('/workspace/scratch/ee28969dc423')
BASE=ROOT/'evidence/future5_controls_v2'
REF=ROOT/'evidence/future5_reconstruction'
ACCEPTED=ROOT/'evidence/depth2_run_51668827495'
BASELINE_SHA='11dcd0a991f7dc26100d4d6fb007e53a3225473bdf64d38ec866999131b544f6'
CERT_MODULE='P196.NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion'
CERT_SOURCE='a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d'
CERT_OBJECT='d14fddbb7ae49d35f03bdd6eafc824e8d56649a69f78b4f842ea0085491c1d5c'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def canonical(x):return (json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def pin(p):return {'path':str(p),'sha256':sha(p),'bytes':Path(p).stat().st_size}
def put(p,b):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b, 'Refusing changed frozen file: '+str(p)
 else:p.write_bytes(b)
 return p
def save(p,x):return put(p,canonical(x))
def copied(p,q,expected=None):
 if expected:assert sha(p)==expected,str(p)
 return put(q,Path(p).read_bytes())
def functions(text):
 lines=text.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
def replace_functions(text,replacements,remove=()):
 lines=text.splitlines(keepends=True)
 nodes=[n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)]
 for n in sorted(nodes,key=lambda n:n.lineno,reverse=True):
  if n.name in replacements:lines[n.lineno-1:n.end_lineno]=[replacements[n.name]+'\n']
  elif n.name in remove:lines[n.lineno-1:n.end_lineno]=[]
 return ''.join(lines)
def replace_assignments(text,replacements):
 lines=text.splitlines(keepends=True)
 for n in sorted([n for n in ast.parse(text).body if isinstance(n,ast.Assign)],key=lambda n:n.lineno,reverse=True):
  if len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in replacements:
   name=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[name+' = '+replacements[name]+'\n']
 return ''.join(lines)
BASE.mkdir(parents=True,exist_ok=True)
baseline=copied(REF/'reference11dc/gate.py',BASE/'reference/engine11dc.py',BASELINE_SHA).read_text()
original_functions=functions(baseline)
binding_text=(BASE/'binding_functions.py').read_text()
binding_functions=functions(binding_text)
refs={}
for key,p,expected in [
 ('original103_input',REF/'reference11dc/input_manifest.json','8833fb8acec4d3c8e6a69eba11c66fe685e094d5b796ae1131f7122adc9e13da'),
 ('original154_dependency',REF/'original154_dependencies.json','3ace14248f2572eb2981d5836fa8d2d71675cd64d7542bcad5d332a17d129527'),
 ('original155_input',REF/'original155_input_manifest.json','b3cb57232c2e962ad75ae66b3b41922759e2df76b2cbb55197c7cc91118f0a7d'),
 ('source_closure_review',REF/'physical_consumer_review.json','c273f061d0aafbfbabd71a2ba405ce433753549dc3f4573c236c47007043f2f2')]:
 q=copied(p,BASE/'reference'/p.name,expected);refs[key]=pin(q)
for p in sorted((REF/'accepted41e3').rglob('*')):
 if p.is_file():copied(p,ACCEPTED/p.relative_to(REF/'accepted41e3'))
old103={x['module']:x for x in read(refs['original103_input']['path'])['imports']}
old154={x['module']:x for x in read(refs['original154_dependency']['path'])['accepted_imports']}
old155={x['module']:x for x in read(refs['original155_input']['path'])['imports']}
source_review=read(refs['source_closure_review']['path'])
approved=source_review['dependency_closure']['accepted_project_sources']
assert len(old103)==103 and len(old154)==154 and len(old155)==155 and len(approved)==112
accepted=[]
for x in approved:
 name=x['module'];original=old103.get(name) or old154[name]
 assert original['source_sha256']==x['source_sha256']
 if name not in old103:
  assert all(original[k]==old155[name][k] for k in ['source_sha256','object_sha256','imports'])
 entry={k:original[k] for k in ['module','source_sha256','object_sha256','imports']}
 entry['prior_acceptance_basis']='accepted41e3 original103 input' if name in old103 else 'exact accepted154 original receipt chain'
 accepted.append(entry)
intake=read(ACCEPTED/'accepted_intake.json')
assert sha(ACCEPTED/'accepted_intake.json')=='96591d107b49d995945f896f29bd8c5daaf57dc2085b149fe1c9470c4732088f'
assert intake['source_sha256']==CERT_SOURCE and intake['object_sha256']==CERT_OBJECT
cert_source=ACCEPTED/intake['source']['path']
assert sha(cert_source)==CERT_SOURCE
cert_imports=re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',cert_source.read_text(),re.M)
accepted.append({'module':CERT_MODULE,'source_sha256':CERT_SOURCE,'object_sha256':CERT_OBJECT,'imports':cert_imports,
 'prior_acceptance_basis':'41e3 actual13-stage31-endpoint full acceptance'})
accepted.sort(key=lambda x:x['module'])
assert len(accepted)==113 and len({x['module'] for x in accepted})==113
certificate={'permanent_commit':'41e3e67fadd0669251b840f6ae17c0d42856887f',
 'module':CERT_MODULE,'source_sha256':CERT_SOURCE,'object_sha256':CERT_OBJECT,
 'source':{'path':str(ACCEPTED/intake['source']['path']),'sha256':CERT_SOURCE,'bytes':intake['source']['bytes']},
 'object':{'path':str(ACCEPTED/intake['object']['path']),'sha256':CERT_OBJECT,'bytes':intake['object']['bytes']}}
for key,rel,digest in [
 ('intake','accepted_intake.json','96591d107b49d995945f896f29bd8c5daaf57dc2085b149fe1c9470c4732088f'),
 ('acceptance','snapshot/gate/hosted_full_gate_acceptance.json','cad0342ac12a6798a48d74f6f826e0d7d80d0c54cdf23464668adba60a7f411d'),
 ('root_review','root_actual_acceptance_review.json','ea8f136ed474bc413a6dcb88b0aa5b2237805fad6b686d84d163b4ac17f72e01'),
 ('protocol_review','actual_protocol_review.json','f0c12710c7090594e367d28c8edf419206885ed04cea860b8070bf809acd0649'),
 ('protocol_validator','audit_actual_protocol.py','e43bc8d5485f61f9ea9362565c8feed59066636e7ddcdeeee69c4d28a5817363')]:
 assert sha(ACCEPTED/rel)==digest;certificate[key]=pin(ACCEPTED/rel)
artifact_manifest=read(ACCEPTED/'snapshot/artifact_manifest.json')
assert len(artifact_manifest['files'])==242
acceptance_files={r['path']:r for r in refs.values()}
for x in artifact_manifest['files']:
 p=ACCEPTED/'snapshot'/x['snapshot']
 acceptance_files[str(p)]={'path':str(p),'sha256':x['sha256'],'bytes':x['bytes']}
for key in ['intake','acceptance','root_review','protocol_review','protocol_validator']:
 acceptance_files[certificate[key]['path']]=certificate[key]
acceptance_files[str(ACCEPTED/'snapshot/artifact_manifest.json')]=pin(ACCEPTED/'snapshot/artifact_manifest.json')
dependencies={'schema':'p196-future5-exact-prior113-dependencies-v2','accepted_imports':accepted,
 'accepted_pair_count':113,'old_pair_count':112,'accepted_certificate':certificate,
 **refs,'acceptance_files':sorted(acceptance_files.values(),key=lambda x:x['path']),
 'new_mathematical_credit':0,'old_rebuilds':0,'old_replays':0}
dep_path=save(BASE/'dependencies.json',dependencies)
repair=ROOT/'completewidth/forced_prefix_inlet/revisions/tactic_repair001'
source_rows=[
 ('physical','EightBulkWidthTwoPhysicalReturnExclusion',
  ROOT/'evidence/future5_preparation/sources/P196/NeutralNineCap/EightBulkWidthTwoPhysicalReturnExclusion.lean.txt',
  '09a7c8df3494e93634afa19484933ed4679274bd1c605d99575e5113f2899262',
  ['returning_right_caps_ne_width_two','returning_right_caps_at_ne_width_two'],['k R hk h','k r R hk h']),
 ('forced','EightBulkForcedPrefixInletMismatch',
  repair/'P196/NeutralNineCap/EightBulkForcedPrefixInletMismatch.lean',
  '4c764bbc000694fe35f48452592226ef95f6cb193b4d3062236045c0ca4d88a1',
  ['periodic_prefix_walk_lap_inlet_mismatch','returning_lap_omitted_inlet_mismatch','returning_original_lap_omitted_inlet_mismatch'],
  ['j k P b hwalk','j k R hk h hwidth','j k R hk hj h hwidth'])]
capsules={}
for key,short,src,digest,names,args in source_rows:
 source_path=copied(src,BASE/'sources/P196/NeutralNineCap'/ (short+'.lean'),digest)
 text=source_path.read_text();namespace='NeutralNineCap.'+short;module='P196.'+namespace
 headers=re.findall(r'(?m)^theorem[\s\S]*?:=\s*by',text)
 assert len(headers)==len(names)
 opens='\n'.join(re.findall(r'^open .+$',text,re.M))
 prefix='import '+module+'\nset_option Elab.async false\nset_option autoImplicit false\nnamespace '+namespace+'\n'+opens+'\n\n'
 audit_headers=[h.replace('theorem '+n,'example',1) for h,n in zip(headers,names)]
 audit=prefix
 for h,n,a in zip(audit_headers,names,args):
  audit+=h+'\n  exact '+namespace+'.'+n+' '+a+'\n\n'
 audit+='\n'.join('#print axioms '+namespace+'.'+n for n in names)+'\n\nend '+namespace+'\n'
 audit_path=put(BASE/key/'typed_audit.lean.txt',audit.encode())
 capsules[key]={'module':module,'namespace':namespace,'source':str(source_path),'source_sha256':digest,
  'short_names':names,'endpoints':[namespace+'.'+n for n in names],
  'imports':re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',text,re.M),'typed_audit':pin(audit_path)}
 mapping={x['module']:x for x in accepted};seen=set();todo=capsules[key]['imports'][:]
 while todo:
  name=todo.pop()
  if not name.startswith('P196.') or name in seen:continue
  assert name in mapping,name
  seen.add(name);todo.extend(mapping[name]['imports'])
 assert seen==set(mapping),(key,len(seen))
spec={'schema':'p196-two-consumer-capsule-specification-v2','capsules':capsules,
 'accepted_dependency_count':113,'sequential_stages':['physical:compile','physical:replay','physical:audit-group00',
 'forced:compile','forced:replay','forced:audit-group00'],'imported_endpoint_count':5,
 'source_only':True,'native_processes_launched':0,'old_rebuilds':0,'old_replays':0,
 'limits':{'address_space_bytes':3221225472,'cpu_seconds':1200,'threads':1,'wall_seconds':1200},
 'historical_control_state':{'original_control_archive_sha256':'040a91b77a769c3921a7715cfa86b7c2d2d5f41be5dc2074ee0bd74e25a52a80',
  'original_control_archive_available_after_reset':False,
  'original_rebound_physical_sha256':'63abf98de0e8a3e588930503218ed4548f0ad6a15e662c6fc07094a9e834a489',
  'original_rebound_forced_sha256':'9d78187886d90a6d9905d6f680723f908e6e289fc8d05249e03feef2c3363b6e',
  'actual_historical_preflight_sha256':'07237d575bf220ff3f24c2f48051bd1c5054d42152ac5dbeada4cd5118e81744',
  'fresh_current_runtime_or_library_preflight':False}}
spec_path=save(BASE/'capsules.json',spec)
runtime=read(refs['original103_input']['path'])['runtime'];limits=spec['limits']
physical_review=Path(refs['source_closure_review']['path'])
forced_review=copied(ROOT/'evidence/future5_preparation/reviews/forced_prefix_inlet_review.json',
 BASE/'reference/forced_prefix_inlet_review.json','87f752691ff5149e2473a415fe69db487c2993227e6fc05fc907a6c6a3648f6f')
original_forced=copied(ROOT/'evidence/future5_preparation/sources/P196/NeutralNineCap/EightBulkForcedPrefixInletMismatch.lean.txt',
 BASE/'history/original-forced54a4.lean.txt','54a46afcab4e159f9fa06bf9213aa44f5a7e7f37a999ee00b4606c93f36102ba')
repair_review=copied(repair/'root_source_repair_review.json',BASE/'reference/root_source_repair_review.json',
 '8cd8b748dc6c41bb908c9eac2ec4827db6346263f66dc1f3876035125c2e9cb0')
patch=copied(repair/'source_repair.patch',BASE/'history/source_repair.patch',
 'c4ee6c43a11d16a5d41f47629f2ff9976d12fb7a922d21dcdabc02f71771befe')
results=[]
critical=['run_stage','run_requested','child_limits','kill_child','promote','verify_stage_timing',
 'verify_completion','verify_success','accepted_stage','state_check','stage_remaining','stage_specs',
 'stage_kind','expected_command','axiom_inventory','check_runtime','numbered','slot_reference',
 'lock_controller','write_new','save','save_latest']
for key,capsule in capsules.items():
 out=BASE/key;overlay=out/'overlay';module=capsule['module'];source=Path(capsule['source'])
 headers=re.findall(r'(?m)^theorem[\s\S]*?:=\s*by',source.read_text())
 review=physical_review if key=='physical' else forced_review
 bound=[pin(source),pin(review),pin(spec_path),capsule['typed_audit']]
 assembly={'module':module,'source':str(source),'source_sha256':capsule['source_sha256'],
  'endpoints':capsule['endpoints'],'compile_endpoints':capsule['endpoints'],'theorem_headers':headers,
  'typed_audit_headers':[h.replace('theorem '+n,'example',1) for h,n in zip(headers,capsule['short_names'])],
  'typed_audit':capsule['typed_audit'],'source_review':pin(review),'preserved_history':[],
  'proof_status':'SOURCE_ONLY_NATIVE_PENDING','new_proof_credit':0}
 if key=='forced':
  assembly.update(original_source=pin(original_forced),repair_review=pin(repair_review),repair_patch=pin(patch))
  bound.extend([pin(original_forced),pin(repair_review),pin(patch)])
 assembly['bound_files']=bound
 assembly_path=save(out/'source_manifest.json',assembly)
 endpoints={'module':module,'source_sha256':capsule['source_sha256'],'assembly_sha256':sha(assembly_path),
  'endpoints':capsule['endpoints'],'compile_endpoints':capsule['endpoints']}
 endpoint_path=save(out/'endpoints.json',endpoints)
 rel=Path(*module.split('.'))
 target={'module':module,'source':str(source),'source_sha256':capsule['source_sha256'],
  'compile_source':str(overlay/rel.with_suffix('.lean')),'object':str(overlay/rel.with_suffix('.olean')),
  'endpoints':capsule['endpoints'],'compile_endpoints':capsule['endpoints']}
 imports=[]
 for e in accepted:
  p=Path(*e['module'].split('.'));imports.append({**e,'source':str(overlay/p.with_suffix('.lean')),
   'object':str(overlay/p.with_suffix('.olean')),'classification':'EXACT_PRIOR_ACCEPTED_PAIR_NO_REBUILD'})
 manifest={'schema':'p196-future5-single-consumer-input-v2','module':module,'target':target,'imports':imports,
  'overlay':str(overlay),'runtime':runtime,'limits':limits,
  'assembly_manifest':{'path':str(assembly_path),'sha256':sha(assembly_path)},
  'endpoint_manifest':{'path':str(endpoint_path),'sha256':sha(endpoint_path)},
  'dependency_manifest':{'path':str(dep_path),'sha256':sha(dep_path)},
  'accepted_old_import_count':113,'regular_file_import_pair_count':113,'preserved_history':[],
  'prospective_only':True,'slot_assigned':False,'slot_claimed':False,'native_processes_launched':0,
  'old_rebuilds':0,'old_replays':0}
 input_path=save(out/'input_manifest.json',manifest)
 replacements={name:body for name,body in binding_functions.items() if name in original_functions}
 replacements['configuration']=original_functions['configuration'].replace('== 103','== 113').replace('exactly103','exactly113')
 replacements['input_snapshot']=original_functions['input_snapshot'].replace("'input_pair_count': 103","'input_pair_count': 113")
 replacements['prepare']=original_functions['prepare'].replace('input_pair_count=103, accepted_old_import_count=103',
  'input_pair_count=113, accepted_old_import_count=113').replace('depth2 target only','one reviewed consumer target only')
 gate=replace_functions(baseline,replacements,remove=('verify_failed_assembly',))
 added='\n\n'.join(body for name,body in binding_functions.items() if name not in original_functions)
 marker="if __name__ == '__main__':"
 assert marker in gate
 gate=gate.replace(marker,added+'\n\n'+marker)
 gate=replace_assignments(gate,{'OUT':'Path('+repr(str(out))+')','INPUT_SHA':repr(sha(input_path)),
  'ENDPOINTS_SHA':repr(sha(endpoint_path)),'MODULE':repr(module),'SOURCE_SHA':repr(capsule['source_sha256']),
  'ASSEMBLY_SHA':repr(sha(assembly_path)),'DEPENDENCIES':'Path('+repr(str(dep_path))+')',
  'DEPENDENCIES_SHA':repr(sha(dep_path)),'SCHEMA':repr('p196-future-consumer-native-gate-v2')})
 gate=gate.replace('class GateError(RuntimeError):',
  'SPEC = Path('+repr(str(spec_path))+')\nSPEC_SHA = '+repr(sha(spec_path))+'\nCAPSULE_KEY = '+repr(key)+'\n\nclass GateError(RuntimeError):',1)
 gate=gate.replace('Prospective single-module width2 actual-inlet path-exclusion gate.',
                   'Prospective single-module reviewed physical or forced-inlet consumer gate.',1)
 gate_path=put(out/'gate.py',gate.encode())
 resulting=functions(gate)
 assert all(resulting[n]==original_functions[n] for n in critical)
 changed=sorted(n for n in original_functions if n in resulting and resulting[n]!=original_functions[n])
 identities={'module':module,'controller_sha256':sha(gate_path),'source_sha256':capsule['source_sha256'],
  'input_manifest_sha256':sha(input_path),'assembly_sha256':sha(assembly_path),
  'endpoint_manifest_sha256':sha(endpoint_path),'dependency_manifest_sha256':sha(dep_path),
  'capsule_specification_sha256':sha(spec_path),'limits':limits,'baseline_engine_sha256':BASELINE_SHA}
 save(out/'review_request.json',{'identities':identities,'reviewer_required':True,'status':'PENDING_INDEPENDENT_CONTROLLER_REVIEW',
  'changed_functions':changed,'added_functions':sorted(set(resulting)-set(original_functions)),
  'removed_functions':sorted(set(original_functions)-set(resulting)),'critical_functions_byte_identical':critical,
  'native_processes_launched':0,'current_native_object_exists':False})
 delta=''.join(difflib.unified_diff(baseline.splitlines(keepends=True),gate.splitlines(keepends=True),
  fromfile='accepted11dc/gate.py',tofile=key+'/gate.py'))
 put(out/'binding_delta.diff',delta.encode())
 results.append({'capsule':key,'gate':pin(gate_path),'identities':identities,'changed_functions':changed,
  'critical_functions_byte_identical':len(critical),'expected_stage_count':3,'typed_endpoint_count':len(capsule['endpoints'])})
report={'status':'NEW_SMALL_CONTROL_BINDINGS_FROZEN_NATIVE_AND_HOST_RESTORATION_PENDING',
 'schema':'p196-future5-reconstruction-v2','capsules':results,'baseline':pin(BASE/'reference/engine11dc.py'),
 'dependency_manifest':pin(dep_path),'specification':pin(spec_path),'accepted_pairs':113,'native_stages':6,
 'typed_endpoints':5,'native_processes_launched':0,'old_rebuilds':0,'old_replays':0,
 'local_native_input_restoration_performed':False,'historical07237_is_not_fresh_readiness':True}
save(BASE/'reconstruction.json',report)
print(json.dumps({'status':report['status'],'capsules':[{k:r[k] for k in ['capsule','gate','changed_functions','critical_functions_byte_identical']} for r in results],
 'dependency_pairs':113,'native_processes':0},sort_keys=True))

