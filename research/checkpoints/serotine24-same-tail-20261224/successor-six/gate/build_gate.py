#!/usr/bin/env python3
"""Freeze one six-endpoint consumer; no proof program or query is launched."""
from pathlib import Path
import ast,copy,difflib,hashlib,json,re
ROOT=Path('/workspace/scratch/ee28969dc423')
OUT=ROOT/'evidence/successor6_gate'
FROZEN=ROOT/'evidence/accepted_successor6_preparation/frozen_source_preparation'
ACCEPTED=ROOT/'evidence/hosted_v2_run_51672746052'
BASELINE=ACCEPTED/'snapshot/gate/gate.py'
BASELINE_SHA='d97263d569355c8d49eada20c32352dc18d24490618bdac5c15f9a6fb6e743b6'
MODULE='P196.NeutralNineCap.EightBulkAcceptedSuccessorCounterexample'
NAMESPACE='NeutralNineCap.EightBulkAcceptedSuccessorCounterexample'
SOURCE_SHA='6912d8640614065f10e2ed6dd490d4172b972602231b46370e7eace01720c297'
CERT_MODULE='P196.NeutralNineCap.EightBulkCompleteWidthContinuationV2'
CERT_SOURCE='8626d8b0e7a87785c296d6db490a3744e2234644b5ba4a5e6853efe4d90b14e5'
CERT_OBJECT='3573a339cc568f81de912a74345b4aa589ab30db3c18223859088a57c58c611a'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def canonical(x):return (json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def pin(p):return {'path':str(p),'sha256':sha(p),'bytes':Path(p).stat().st_size}
def put(p,data):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==data,'Refusing changed frozen bytes: '+str(p)
 else:p.write_bytes(data)
 return p
def save(p,value):return put(p,canonical(value))
def copied(p,q,expected=None):
 if expected:assert sha(p)==expected,str(p)
 return put(q,Path(p).read_bytes())
def functions(text):
 lines=text.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
def replace_functions(text,replacements,remove=()):
 lines=text.splitlines(keepends=True)
 for n in sorted([n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)],key=lambda n:n.lineno,reverse=True):
  if n.name in replacements:lines[n.lineno-1:n.end_lineno]=[replacements[n.name]+'\n']
  elif n.name in remove:lines[n.lineno-1:n.end_lineno]=[]
 return ''.join(lines)
def replace_assignments(text,replacements):
 lines=text.splitlines(keepends=True)
 for n in sorted([n for n in ast.parse(text).body if isinstance(n,ast.Assign)],key=lambda n:n.lineno,reverse=True):
  if len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in replacements:
   name=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[name+' = '+replacements[name]+'\n']
 return ''.join(lines)

baseline=copied(BASELINE,OUT/'history/accepted-d972-engine.py',BASELINE_SHA).read_text()
original_functions=functions(baseline)
frozen=[]
for p in sorted(FROZEN.rglob('*')):
 if p.is_file():frozen.append(copied(p,OUT/'source_history'/p.relative_to(FROZEN)))
review=copied(ROOT/'evidence/accepted_successor6_preparation/independent_delta_audit_review.json',
 OUT/'source_history/independent_delta_audit_review.json',
 '05dfc657ea48380b2da8bb6e7b258d294b7e35a27255992cd478f8aca6caa854')
frozen.append(review)
source=OUT/'source_history/revisions/guard_unfold001/EightBulkAcceptedSuccessorCounterexample.lean.txt'
assert sha(source)==SOURCE_SHA
original=OUT/'source_history/revisions/guard_unfold001/original_da13.lean.txt'
audit_manifest=OUT/'source_history/explicit_audit_manifest.json'
assert sha(audit_manifest)=='bf36b9051159cd0948b55214064425daaf4843c3e270d2d327125be030683466'
audit=read(audit_manifest);endpoints=[x['endpoint'] for x in audit['endpoints']]
typed=[]
for row in audit['groups']:
 p=OUT/'source_history'/row['source'];assert sha(p)==row['sha256']
 typed.append({**pin(p),'endpoints':row['endpoints']})
assert len(endpoints)==6 and len(set(endpoints))==6 and [len(x['endpoints']) for x in typed]==[3,3]
prior_input=ACCEPTED/'snapshot/gate/input_manifest.json'
assert sha(prior_input)=='a7884d25e9368d58a10624e8d48ec917d5dea21cf8b523d2037249e7e1067d56'
old=read(prior_input);runtime=old['runtime'];limits=old['limits']
accepted=[{k:x[k] for k in ['module','source_sha256','object_sha256','imports']} for x in old['imports']]
cert_source=ACCEPTED/'snapshot/new-module/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean.txt'
cert_object=ACCEPTED/'snapshot/new-module/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.olean'
assert sha(cert_source)==CERT_SOURCE and sha(cert_object)==CERT_OBJECT
accepted.append({'module':CERT_MODULE,'source_sha256':CERT_SOURCE,'object_sha256':CERT_OBJECT,
 'imports':re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',cert_source.read_text(),re.M)})
accepted.sort(key=lambda x:x['module'])
assert len(accepted)==len({x['module'] for x in accepted})==156
mapping={x['module']:x for x in accepted};seen=set();todo=[CERT_MODULE]
while todo:
 name=todo.pop()
 if not name.startswith('P196.') or name in seen:continue
 assert name in mapping,name
 seen.add(name);todo.extend(mapping[name]['imports'])
assert seen==set(mapping),'Actual successor closure differs from156 accepted pairs'
certificate={'module':CERT_MODULE,'permanent_commit':'846c34444dbb2de1ee763d3ffa552682e810fc83',
 'source_sha256':CERT_SOURCE,'object_sha256':CERT_OBJECT,'source':pin(cert_source),'object':pin(cert_object),
 'snapshot_root':str(ACCEPTED/'snapshot'),
 'original_gate_root':str(ROOT/'evidence/continuation_v2_repair002_gate')}
for key,rel,digest in [
 ('intake','accepted_intake.json','6bdb9443833eeeb00b3ebacf1d13fcad66b4397e6342bba82e1a64afee4ad1a1'),
 ('acceptance','snapshot/gate/hosted_full_gate_acceptance.json','d5b02b707c4f9793cbf4f69164f93b4cc7f281b8d99da6bd70a9d9e2615f9267'),
 ('root_review','root_actual_binding_review.json','3b73b8624dc4c5f4051ff308f6182f2179f38e9679b49adedd47e220f344a4fc'),
 ('protocol_review','actual_receipt_intake.json','78bfdc104ff75de72ceaa79bb2ab601168c5af6a77b7b81680f48e18062d70dc')]:
 p=ACCEPTED/rel;assert sha(p)==digest;certificate[key]=pin(p)
acceptance_files={str(p):pin(p) for p in sorted((ACCEPTED/'snapshot').rglob('*')) if p.is_file()}
assert len(acceptance_files)==221
for key in ['intake','root_review','protocol_review']:
 item=certificate[key];acceptance_files[item['path']]=item
for p in [ACCEPTED/'root_actual_binding_review.py',ACCEPTED/'audit_actual_receipts.py']:
 acceptance_files[str(p)]=pin(p)
dependencies={'schema':'p196-successor-six-actual156-accepted-imports-v1','accepted_imports':accepted,
 'accepted_pair_count':156,'old_pair_count':155,'prior_input_manifest':pin(prior_input),
 'accepted_certificate':certificate,'acceptance_files':sorted(acceptance_files.values(),key=lambda x:x['path']),
 'new_mathematical_credit':0,'old_rebuilds':0,'old_replays':0}
dep_path=save(OUT/'dependencies.json',dependencies)
bound=[pin(p) for p in frozen]
history=[{'original':x['path'],'snapshot':x['path'],'sha256':x['sha256']} for x in bound]
assembly={'schema':'p196-successor-six-exact-source-and-typed-audits-v1','module':MODULE,'namespace':NAMESPACE,
 'source':str(source),'source_sha256':SOURCE_SHA,'source_bytes':source.stat().st_size,
 'original_source':pin(original),'endpoints':endpoints,
 'theorem_headers':re.findall(r'(?m)^theorem[\s\S]*?:=\s*by',source.read_text()),
 'typed_audits':typed,'audit_manifest':pin(audit_manifest),'source_review':pin(review),
 'bound_files':bound,'preserved_history':history,'status':'SOURCE_REVIEWED_NATIVE_PENDING',
 'new_proof_credit':0,'source_semantic_changes':0}
assembly_path=save(OUT/'source_manifest.json',assembly)
endpoints_path=save(OUT/'endpoints.json',{'module':MODULE,'source_sha256':SOURCE_SHA,
 'assembly_sha256':sha(assembly_path),'endpoints':endpoints})
overlay=OUT/'overlay';rel=Path(*MODULE.split('.'))
target={'module':MODULE,'source':str(source),'source_sha256':SOURCE_SHA,
 'compile_source':str(overlay/rel.with_suffix('.lean')),'object':str(overlay/rel.with_suffix('.olean')),
 'endpoints':endpoints}
copied(source,target['compile_source'],SOURCE_SHA)
imports=[]
for row in accepted:
 rel=Path(*row['module'].split('.'))
 imports.append({**row,'source':str(overlay/rel.with_suffix('.lean')),'object':str(overlay/rel.with_suffix('.olean')),
  'classification':'EXACT_PRIOR_ACCEPTED_PAIR_NO_REBUILD_OR_REPLAY'})
manifest={'schema':'p196-successor-six-one-module-inputs-v1','target':target,'imports':imports,
 'overlay':str(overlay),'runtime':runtime,'limits':limits,
 'assembly_manifest':{'path':str(assembly_path),'sha256':sha(assembly_path)},
 'endpoint_manifest':{'path':str(endpoints_path),'sha256':sha(endpoints_path)},
 'dependency_manifest':{'path':str(dep_path),'sha256':sha(dep_path)},'preserved_history':history,
 'accepted_old_import_count':156,'regular_file_import_pair_count':156,'prospective_only':True,
 'slot_assigned':False,'slot_claimed':False,'native_processes_launched':0,'old_rebuilds':0,'old_replays':0}
input_path=save(OUT/'input_manifest.json',manifest)
bindings=functions((OUT/'binding_functions.py').read_text())
replacements={name:body for name,body in bindings.items() if name in original_functions}
snapshot=original_functions['input_snapshot'].replace("'input_pair_count': 155","'input_pair_count': 156")
needle='    review = config[\'independent_delta_review\']\n'
assert snapshot.count(needle)==1
snapshot=snapshot.replace(needle,"    for item in read(DEPENDENCIES)['acceptance_files']:\n        add(item['path'], item['sha256'])\n"+needle)
replacements['input_snapshot']=snapshot
replacements['prepare']=original_functions['prepare'].replace('input_pair_count=155, accepted_old_import_count=154',
 'input_pair_count=156, accepted_old_import_count=156').replace('V2 aggregate only','reviewed successor-six target only')
gate=replace_functions(baseline,replacements,remove=('verify_failed_assembly','evidence_path','bridge_receipt'))
added='\n\n'.join(body for name,body in bindings.items() if name not in original_functions)
marker="if __name__ == '__main__':";assert marker in gate
gate=gate.replace(marker,added+'\n\n'+marker)
gate=replace_assignments(gate,{'OUT':'ROOT / '+repr('evidence/successor6_gate'),'INPUT_SHA':repr(sha(input_path)),
 'ENDPOINTS_SHA':repr(sha(endpoints_path)),'MODULE':repr(MODULE),'SOURCE_SHA':repr(SOURCE_SHA),
 'ASSEMBLY':'OUT / '+repr('source_manifest.json'),'ASSEMBLY_SHA':repr(sha(assembly_path)),
 'DEPENDENCIES':'OUT / '+repr('dependencies.json'),'DEPENDENCIES_SHA':repr(sha(dep_path)),
 'SCHEMA':repr('p196-successor-six-native-gate-v1')})
gate=gate.replace('class GateError(RuntimeError):',
 'BASELINE_ENGINE_SHA = '+repr(BASELINE_SHA)+'\nCERT_MODULE = '+repr(CERT_MODULE)+
 '\nCERT_SOURCE_SHA = '+repr(CERT_SOURCE)+'\nCERT_OBJECT_SHA = '+repr(CERT_OBJECT)+'\n\nclass GateError(RuntimeError):',1)
gate=gate.replace('Prospective single-module Continuation V2 gate.',
 'Prospective single-module accepted-successor six-endpoint gate.',1)
gate_path=put(OUT/'gate.py',gate.encode());current=functions(gate)
critical=['run_stage','run_requested','child_limits','kill_child','promote','verify_stage_timing',
 'verify_completion','verify_success','accepted_stage','state_check','stage_remaining','stage_specs',
 'stage_kind','expected_command','axiom_inventory','check_runtime','numbered','slot_reference',
 'lock_controller','write_new','save','save_latest']
assert all(current[name]==original_functions[name] for name in critical)
changed=sorted(name for name in original_functions if name in current and current[name]!=original_functions[name])
delta=''.join(difflib.unified_diff(baseline.splitlines(keepends=True),gate.splitlines(keepends=True),
 fromfile='accepted-d972-engine.py',tofile='successor6/gate.py'))
put(OUT/'binding_delta.diff',delta.encode())
identities={'module':MODULE,'controller_sha256':sha(gate_path),'source_sha256':SOURCE_SHA,
 'input_manifest_sha256':sha(input_path),'assembly_sha256':sha(assembly_path),
 'endpoint_manifest_sha256':sha(endpoints_path),'dependency_manifest_sha256':sha(dep_path),
 'limits':limits,'baseline_engine_sha256':BASELINE_SHA,'prior_accepted_source_sha256':CERT_SOURCE,
 'prior_accepted_object_sha256':CERT_OBJECT}
report={'schema':'p196-successor-six-binding-preparation-v1','status':'SOURCE_AND_BINDINGS_FROZEN_NATIVE_PENDING',
 'identities':identities,'native_processes_launched':0,'old_rebuilds':0,'old_replays':0,
 'actual_dependency_acceptance_commit':'846c34444dbb2de1ee763d3ffa552682e810fc83',
 'accepted_pairs':156,'actual_transitive_closure_pairs':156,'expected_stages':['compile','replay','audit-group00','audit-group01'],
 'typed_endpoint_count':6,'critical_functions_byte_identical':critical,'changed_functions':changed,
 'removed_functions':sorted(set(original_functions)-set(current)),
 'added_functions':sorted(set(current)-set(original_functions)),
 'current_runtime_and_full_library_restored':False,'independent_controller_review':'PENDING',
 'new_mathematical_credit':0,'P196':'UNRESOLVED'}
save(OUT/'review_request.json',report)
print(json.dumps({'status':report['status'],'identities':identities,'changed_functions':changed,
 'native_engine_functions_unchanged':len(critical),'native_processes_launched':0},sort_keys=True))
