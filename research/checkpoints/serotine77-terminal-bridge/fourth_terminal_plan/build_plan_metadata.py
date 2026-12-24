"""Metadata-only next-target preparation. Never invokes Lean or a checker."""
from pathlib import Path
import base64,copy,gzip,hashlib,json,re,shutil
OUT=Path('/tmp/p196_r77_terminal/fourth_terminal_plan')
HANDOFF=Path('/workspace/scratch/76779bbf1a69/terminal_composition/dependency_handoff')
ACCEPTED=Path('/workspace/scratch/37f1991d9790/terminal_bridge/accepted/51659850136')
PORTABLE=Path('/workspace/scratch/f8172274c9e7/fourth_recovery/portable132_preparation/restored_packet_metadata')
TARGET='P196.UniformSixRelaxationProbe.StationaryFourthTerminalBridge'
TAIL='P196.UniformSixRelaxationProbe.StationaryTripleTailBridge'
SHA_SOURCE='0ad096746c27a7847b329aa49cc309283d49eab993142614c0045a9206aae3f6'
SHA_AUDIT='73650e2369c0f1cacb67ac63dfc7dce50356a521b6c90403a6446c3eba233adb'
FUTURE_BLOB='353065d7718d27eeb12109724a1a59f67af17d8a'
CHECKPOINT='cbb39311a58e78b85661da1eb712000760547fdf'
PROOF_KEYS=['object_sha256','object_bytes','object_file','object_transport','object_transport_sha256','object_transport_git_blob','raw_gate_receipt','strict_compile_receipt','same_object_replay_receipt','imported_audit_receipt']
def digest(data):return hashlib.sha256(data).hexdigest()
def sha(path):return digest(Path(path).read_bytes())
def gitblob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def read(path):return json.loads(Path(path).read_text())
def save(name,value):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2)+'\n')
def bound(path):
 p=Path(path);b=p.read_bytes()
 return {'sha256':digest(b),'bytes':len(b),'git_blob':gitblob(b)}
def imports(path):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',Path(path).read_text(),re.M)

future=read(HANDOFF/'future_gate_plan.json');prefix=read(HANDOFF/'tailbridge_prefix_plan.json')
assert sha(HANDOFF/'future_gate_plan.json')=='d8ee2760dcbce5cf9ef879e3644f11fdcc133154150060f5ed1547b448fe18fd'
assert gitblob((HANDOFF/'future_gate_plan.json').read_bytes())==FUTURE_BLOB
pool=future['accepted_modules']|future['pending_dependencies']|future['targets']
seen=set();active=set();order=[]
def visit(name):
 if not name.startswith('P196.') or name in seen:return
 assert name in pool and name not in active,name
 active.add(name)
 for dep in pool[name]['imports']:visit(dep)
 active.remove(name);seen.add(name);order.append(name)
visit(TARGET);assert order[-1]==TARGET
closure=set(order[:-1]);prior=closure&set(future['accepted_modules'])
pending=closure&set(future['pending_dependencies'])
expected_pending={'P196.UniformSixRelaxationProbe.'+s for s in ['StationaryFourthScalar','StationaryFourthProjection','StationaryFourthStream']}
assert len(prior)==130 and pending==expected_pending and closure&set(future['targets'])=={TAIL}
assert len(closure)==134 and set(prefix['accepted_modules'])<=prior
assert len(prior-set(prefix['accepted_modules']))==42

source=Path(future['targets'][TARGET]['source_file'])
assert sha(source)==SHA_SOURCE and source.stat().st_size==7534
assert imports(source)==future['targets'][TARGET]['imports']
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',source.read_text())
OUT.mkdir(parents=True,exist_ok=True)
shutil.copyfile(source,OUT/'StationaryFourthTerminalBridge.lean.txt')
audit=OUT/'AuditStationaryFourthTerminalBridge.lean'
assert sha(audit)==SHA_AUDIT
endpoints=future['targets'][TARGET]['endpoints'];assert len(endpoints)==10
assert re.findall(r'^#print axioms (\S+)\s*$',audit.read_text(),re.M)==endpoints
assert len(re.findall(r'^example\s*:',audit.read_text(),re.M))==10
assert imports(audit)==[TARGET]

receipt=read(ACCEPTED/'strict-object-verification.json')
assert gitblob((ACCEPTED/'strict-object-verification.json').read_bytes())=='13b2e03c2faeefe6d66cdd35fc9e461c649fb34b'
assert receipt['status']=='passed' and receipt['module']==TAIL
assert [a['label'] for a in receipt['actions']]==['strict-compile','official-same-object-replay','imported-types-and-axioms']
assert all(a['passed'] and a['exit_code']==0 and not a['wall_timeout'] for a in receipt['actions'])
assert receipt['same_object_replayed'] and receipt['source_unchanged'] and receipt['accepted_imports_unchanged']
assert receipt['source_sha256']==sha(ACCEPTED/'StationaryTripleTailBridge.lean.txt')=='66e4f59b30e40852371efd29f968c4770820e333c85497d49fa56a913138cf85'
assert receipt['object_sha256']==sha(ACCEPTED/'StationaryTripleTailBridge.olean')=='0e13f8c21f8ced92212475a565a1c41b7fe544dd4c54918e665ca5e297207bc3'
assert receipt['object_bytes']==(ACCEPTED/'StationaryTripleTailBridge.olean').stat().st_size==238064
assert receipt['compile_axioms']==receipt['imported_axioms']
assert set(receipt['imported_axioms'])==set(future['targets'][TAIL]['endpoints'])
assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in receipt['imported_axioms'].values())
encoded=(ACCEPTED/'StationaryTripleTailBridge.olean.gz.b64').read_bytes()
assert digest(encoded)=='f448b204a67a8144455310798b3570e65f53232c214d74ac3e450ac96208de94'
assert gitblob(encoded)=='e22e1d9cb2d3a7721f32709538b943ba57d53c8a'
assert digest(gzip.decompress(base64.b64decode(encoded)))==receipt['object_sha256']
shutil.copyfile(ACCEPTED/'strict-object-verification.json',OUT/'accepted_tailbridge_receipt.json')

portable=read(PORTABLE/'INPUT_PACKET.json');index=read(PORTABLE/'ARCHIVE_INDEX.json');parts=read(PORTABLE/'PARTS.json')
assert sha(PORTABLE/'INPUT_PACKET.json')=='c8c2fc1fca6b87113d052a58485083339bb3ee677d59bb9da4fa81a6bc4e6d28'
assert sha(PORTABLE/'ARCHIVE_INDEX.json')=='1e4c868e3507fb8e66b4800e761fd6274718acba9b504948d6ccd5a798e66b30'
assert sha(PORTABLE/'PARTS.json')=='964047fa7388de12faa770425c3a6dbdf6c8a9b7dd0f41ed9b42eac0e684b020'
for name in prior:
 original=future['accepted_modules'][name];existing=portable['modules'][name]
 for field in ['source_sha256','object_sha256','imports']:assert original[field]==existing[field],(name,field)
 for kind in ['source','object']:
  assert index['members'][original[kind]]['sha256']==original[kind+'_sha256']
assert len(parts['parts'])==40 and parts['archive_sha256']==index['archive_sha256']
offset=0
for part in parts['parts']:
 assert part['offset']==offset;offset+=part['bytes']
assert offset==parts['archive_bytes']
(OUT/'transport_references').mkdir(exist_ok=True)
shutil.copyfile(PORTABLE/'PARTS.json',OUT/'transport_references/portable132_PARTS.json')

accepted_records={}
for name in [n for n in order if n in prior]:
 original=future['accepted_modules'][name]
 accepted_records[name]={
  'status':'EXISTING_ACCEPTED_PAIR_REUSE_NO_NEW_ACCEPTANCE',
  'source':original['source'],'source_sha256':original['source_sha256'],
  'source_bytes':index['members'][original['source']]['bytes'],
  'object':original['object'],'object_sha256':original['object_sha256'],
  'object_bytes':original['object_bytes'],'imports':original['imports'],
  'original_record':{'plan_git_blob':FUTURE_BLOB,'json_pointer':'/accepted_modules/'+name},
  'transport':{'catalog':'existing_portable132','source_member':original['source'],'object_member':original['object']},
  'original_individual_source_git_blob':original.get('source_git_blob'),
  'original_individual_object_transport_git_blob':original.get('object_transport_git_blob'),
  'original_individual_object_transport_sha256':original.get('object_transport_sha256'),
  'new_compilation':False,'replay_requested':False}

tail=copy.deepcopy(future['targets'][TAIL])
tail.update(category='NEWLY_ACCEPTED_IMPORT',acceptance_status='PASSED_STRICT_REPLAY_IMPORTED_AUDIT',
 source_file=None,object_file=None,object_sha256=receipt['object_sha256'],object_bytes=receipt['object_bytes'],
 object_transport='EXISTING_GZIP_BASE64_GIT_BLOB',object_transport_sha256=digest(encoded),
 object_transport_git_blob=gitblob(encoded),object_transport_bytes=len(encoded),
 raw_gate_receipt={'git_blob':'13b2e03c2faeefe6d66cdd35fc9e461c649fb34b','sha256':sha(ACCEPTED/'strict-object-verification.json'),'bytes':6101,'checkpoint':CHECKPOINT},
 strict_compile_receipt={'parent_receipt_git_blob':'13b2e03c2faeefe6d66cdd35fc9e461c649fb34b','action_index':0,'label':'strict-compile'},
 same_object_replay_receipt={'parent_receipt_git_blob':'13b2e03c2faeefe6d66cdd35fc9e461c649fb34b','action_index':1,'label':'official-same-object-replay'},
 imported_audit_receipt={'parent_receipt_git_blob':'13b2e03c2faeefe6d66cdd35fc9e461c649fb34b','action_index':2,'label':'imported-types-and-axioms'},
 original_acceptance_run=51659850136,original_acceptance_source_commit=receipt['source_commit'],
 permanent_acceptance_checkpoint=CHECKPOINT,axioms=receipt['imported_axioms'],
 new_compilation=False,new_mathematical_credit=False,replay_requested=False)
accepted_records[TAIL]=tail

pending_records={}
for name in [n for n in order if n in pending]:
 record=copy.deepcopy(future['pending_dependencies'][name])
 assert all(record[k] is None for k in PROOF_KEYS)
 record.update(historical_pending_owner=record['pending_owner'],historical_pending_gate=record['pending_gate'],
  historical_category=record['category'],pending_owner='researcher5',pending_gate=None,
  category='EXTERNAL_OWNER5_PENDING_ACCEPTANCE',current_owner_assignment='Root coordination: researcher5 sole pending prerequisites',
  new_compilation_in_terminal_gate=False,
  original_record={'plan_git_blob':FUTURE_BLOB,'json_pointer':'/pending_dependencies/'+name})
 pending_records[name]=record

target=copy.deepcopy(future['targets'][TARGET])
target['source_file']='StationaryFourthTerminalBridge.lean.txt'
target['audit']={'file':audit.name,**bound(audit),'checkpoint':'8e8457be6ef4df1bc68726b1a1fb4fa942c51dd0',
 'repository_path':'research/checkpoints/serotine77-terminal-bridge/future_audits/AuditStationaryFourthTerminalBridge.lean.txt',
 'explicit_type_checks':10,'axiom_queries':10,'status':'PREPARED_UNCOMPILED'}
assert all(target[k] is None for k in PROOF_KEYS)

transport_catalog={
 'existing_portable132':{
  'kind':'EXISTING_TRANSPORT_REFERENCES_ONLY','archive':parts['archive'],
  'archive_sha256':parts['archive_sha256'],'archive_bytes':parts['archive_bytes'],
  'parts_manifest':{'file':'transport_references/portable132_PARTS.json',**bound(PORTABLE/'PARTS.json')},
  'input_manifest':bound(PORTABLE/'INPUT_PACKET.json'),'archive_index':bound(PORTABLE/'ARCHIVE_INDEX.json'),
  'selected_existing_pairs':130,'unselected_existing_pairs':['P196.N228OddCellJoin.Basic','P196.N228OddRowSupport.Paths'],
  'selected_member_hashes_compared':260,'matching_source_object_import_records':130,
  'remote_part_availability_rechecked_here':False,'archive_downloaded_here':False,'archive_repacked_here':False,
  'existing_qualifications':portable['qualifications']},
 'previous_tailbridge_prefix':{
  'checkpoint':'8e8457be6ef4df1bc68726b1a1fb4fa942c51dd0',
  'repository_path':'research/ci/serotine77_tailbridge/original_prefix_plan.json',
  **bound(HANDOFF/'tailbridge_prefix_plan.json'),'accepted_pairs':88,
  'transport_catalog_retained_by_reference':True},
 'accepted_tailbridge':{
  'kind':'EXISTING_GZIP_BASE64_GIT_BLOB','git_blob':gitblob(encoded),'sha256':digest(encoded),'bytes':len(encoded),
  'object_sha256':receipt['object_sha256'],'object_bytes':receipt['object_bytes'],
  'checkpoint':CHECKPOINT,'decoded_existing_transport_matches_object':True,'encoding_created_here':False}}

delta={
 'first_gate_accepted_import_count':88,'retained_first_gate_imports':sorted(prefix['accepted_modules']),
 'additional_already_accepted_import_count':42,'additional_already_accepted_imports':sorted(prior-set(prefix['accepted_modules'])),
 'previous_target_now_accepted_import':TAIL,'prior_accepted_import_count':130,
 'current_accepted_import_count':131,'pending_import_count':3,
 'current_total_import_count':134,'new_target_count':1,'new_endpoint_count':10,
 'pending_imports':[n for n in order if n in pending]}
requirements={
 'status':'BLOCKED_MISSING_EXTERNAL_ACCEPTANCE','launch_enabled':False,
 'owner':'researcher5','module_order':[n for n in order if n in pending],
 'required_per_module':['exact_source_hash_and_imports','accepted_object_bytes_and_sha256','durable_existing_object_transport_binding',
  'raw_strict_compile_receipt_and_log','raw_same_object_official_replay_receipt_and_log',
  'raw_imported_endpoint_type_and_axiom_audit_receipt_and_log','pinned_compiler_checker_identity_and_same_object_evidence'],
 'missing_fields_by_module':{n:{k:None for k in PROOF_KEYS} for n in pending_records},
 'source_bindings_by_module':{n:{k:pending_records[n][k] for k in ['source_sha256','source_git_blob','source_bytes','imports','endpoints']} for n in pending_records},
 'source_changes_require_revised_identity_and_interface_review':True,
 'accepted_inputs_must_not_be_recompiled_or_replayed':True,
 'scope_after_intake':'Only StationaryFourthTerminalBridge, its 10 original endpoints, strict compile then exact-object replay then imported audit',
 'additional_scope_excluded':['StationaryFourthTerminalCore','StationaryFourthSavedCore','numeric certificate continuations'],
 'transport_note':'Existing archive and individual Git-blob references are retained without downloading or re-encoding the 130 prior objects. Any later executor must verify fetched bytes before proof execution.'}

recovery_dir=Path('/workspace/scratch/37f1991d9790/terminal_bridge/dependency_evidence/recovery_late')
recovery_file=recovery_dir/'recovery_inventory.json';recovery=read(recovery_file)
assert sha(recovery_file)=='6de8b50ca0d1e3a998fdd4ffe5f6a815b75e3a26d5d44c5f0dc69b92a7cf0d5d'
for row in recovery['records']:
 n=row['module'];assert n in accepted_records
 assert row['source']['sha256']==accepted_records[n]['source_sha256']
 assert row['object']['sha256']==accepted_records[n]['object_sha256']
 r=row['original_receipt'];f=recovery_dir/r['saved_file']
 assert sha(f)==r['sha256'] and f.stat().st_size==r['bytes']
 for log in row['raw_logs'].values():
  if log['recovered']:
   f=recovery_dir/log['saved_file'];assert sha(f)==log['sha256'] and f.stat().st_size==log['bytes']
historical_overlay={'inventory_file':str(recovery_file),**bound(recovery_file),
 'status':recovery['status'],'records':recovery['records'],
 'separate_imported_audit_receipts_recovered':False,
 'existing_original_transport_qualifications_preserved':True,
 'raw_receipts_not_reconstructed':True,'fresh_compilation':False,'fresh_replay':False}

plan={
 'schema':'p196-r77-fourth-terminal-original-source-v2-blocked-plan-v1',
 'status':'BLOCKED_PENDING_OWNER5_PREREQUISITES','ready_to_execute':False,'launch_enabled':False,
 'branch':None,'workflow_path':None,'controller_path':None,
 'original_future_plan':{'git_blob':FUTURE_BLOB,**bound(HANDOFF/'future_gate_plan.json')},
 'target_source_checkpoint':future['target_source_checkpoint'],'target_source_version':2,
 'target_order':[TARGET],'targets':{TARGET:target},'new_target_count':1,'new_endpoint_count':10,
 'accepted_modules':accepted_records,'pending_dependencies':pending_records,
 'required_complete_import_order':order[:-1],'dependency_delta':delta,
 'transport_catalog':transport_catalog,'historical_evidence_updates':historical_overlay,
 'unresolved_input_requirements_file':'unresolved_input_requirements.json',
 'runtime':future['runtime'],'prospective_limits':{'address_space_bytes':4294967296,'cpu_affinity_count':1,'threads':1,
  'cpu_seconds':1200,'wall_seconds':1200,'stack_bytes':67108864},
 'prospective_gate_order':['strict-compile','official-same-object-replay','imported-types-and-axioms'],
 'allowed_axioms':['propext','Classical.choice','Quot.sound'],
 'accepted_dependency_compilation':False,'accepted_dependency_replay':False,
 'operations_here':{'compiler_calls':0,'checker_calls':0,'workflow_launches':0,'accepted_object_encodings_created':0,'accepted_object_files_copied':0},
 'provenance_rule':'Original acceptance records and known historical evidence qualifications are referenced unchanged. Null pending receipts and objects are not inferred from source presence or earlier observations.'}
save('next_target_plan.json',plan);save('dependency_delta.json',delta);save('unresolved_input_requirements.json',requirements)
save('metadata_validation.json',{
 'status':'METADATA_AND_BYTE_BINDINGS_VALIDATED_NOT_LEAN_EXECUTION',
 'target_source':bound(OUT/'StationaryFourthTerminalBridge.lean.txt'),'audit':bound(audit),
 'accepted_tailbridge_receipt':bound(OUT/'accepted_tailbridge_receipt.json'),
 'next_target_plan':bound(OUT/'next_target_plan.json'),
 'dependency_delta':bound(OUT/'dependency_delta.json'),
 'unresolved_input_requirements':bound(OUT/'unresolved_input_requirements.json'),
 'source_object_import_records_matched_to_existing_transport':130,
 'late_recovered_original_receipts_matched':3,
 'accepted_tailbridge_receipt_actions_verified':3,'closure_size':134,
 'pending_modules':list(pending_records),'pending_proof_fields_all_null':True,
 'source_sha_unchanged':True,'audit_exact_restoration':True,'controller_or_workflow_created':False,
 'compiler_calls':0,'checker_calls':0,'launch_enabled':False})
for name in ['next_target_plan.json','dependency_delta.json','unresolved_input_requirements.json','metadata_validation.json','StationaryFourthTerminalBridge.lean.txt','AuditStationaryFourthTerminalBridge.lean']:
 print(name,(OUT/name).stat().st_size,sha(OUT/name))
