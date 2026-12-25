from pathlib import Path,PurePosixPath
import ast,hashlib,json,os,shutil
P=Path('/tmp/p196_accepted394_intake_preparation');F=P/'frozen'
R=Path('/tmp/p196_completion26_terminal_51719063285');O=R/'extracted_metadata'
W=Path('/tmp/p196_accepted394_metadata_fixture');W.mkdir(exist_ok=False)
H=lambda b:hashlib.sha256(b).hexdigest()
E=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
C=json.loads((F/'cohort_binding.json').read_bytes());count=0
def link(src,dst,wanted=None,size=None):
 global count
 assert src.suffix not in ['.olean','.ilean','.pyc'] and dst.suffix not in ['.olean','.ilean','.pyc'],'Object access excluded'
 raw=src.read_bytes();assert wanted is None or H(raw)==wanted,str(src)
 assert size is None or len(raw)==size,str(src)
 dst.parent.mkdir(parents=True,exist_ok=True)
 try:os.link(src,dst)
 except OSError:shutil.copyfile(src,dst)
 assert dst.read_bytes()==raw;count+=1
for rel,pin in C['prior_history_members'].items():link(O/rel,W/rel,pin['sha256'],pin['bytes'])
D=W/'prior_completion26'
for rel,pin in C['cohort']['files'].items():link(O/pin['member'],D/rel,pin['sha256'],pin['bytes'])
plan=json.loads((D/'plan.json').read_bytes());gate=json.loads((D/'gate_receipt.json').read_bytes())
def member(path):
 r=PurePosixPath(path).relative_to(PurePosixPath(plan['work']));assert '..' not in r.parts
 return r.as_posix()
for row,rec in zip(plan['new_targets'],gate['targets']):
 assert row['module']==rec['module'];T=D/'records'/row['module'].replace('.','_')
 link(O/'lean'/row['target_source_path'],T/'source.lean',row['source_sha256'],row['source_utf8_bytes'])
 if 'builder_receipt' not in rec:
  assert rec['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS';continue
 link(O/member(rec['builder_receipt']),T/'receipt.json',rec['builder_receipt_sha256'])
 built=json.loads((T/'receipt.json').read_bytes())
 assert (O/member(built['source_snapshot'])).read_bytes()==(T/'source.lean').read_bytes()
 for step in built['steps']:link(O/member(step['log']),T/(step['name']+'.log'),step['log_sha256'])
 if rec['status']=='PASSED':
  a=rec['imported_endpoint_audit'];link(O/member(a['command'][-1]),T/'imported_audit.lean')
  link(O/member(a['log']),T/'imported_audit.log',a['log_sha256'])
for prefix,records in [('prior380/',C['prior380_files']),('',C['supplemental_git_files'])]:
 for rel,pin in records.items():
  p=F/(prefix+rel);assert H(p.read_bytes())==pin['sha256'] and p.stat().st_size==pin['bytes']
core=json.loads((F/'accepted394_core.json').read_bytes());old=json.loads((F/'prior380/accepted380_core.json').read_bytes())
fields=['module','source_sha256','object_sha256','imports']
adds=[{**{k:r[k] for k in fields if k!='object_sha256'},'object_sha256':t['object_sha256']} for r,t in zip(plan['new_targets'],gate['targets']) if t['status']=='PASSED']
assert core['pairs']==old['pairs']+adds==json.loads((F/'preservation/root_original_review/accepted394_expected_pairs.json').read_bytes())
seen=set()
for r in core['pairs']:
 assert r['module'] not in seen and all(not d.startswith('P196.') or d in seen for d in r['imports']);seen.add(r['module'])
assert len(seen)==394 and len(adds)==14
source=(F/'intake_reuse394.py').read_text();tree=ast.parse(source)
assert {'accepted_rows','evidence_pins','intake_fields','prepare','read_intake'}<={n.name for n in tree.body if isinstance(n,ast.FunctionDef)}
assert "'intake_reuse394.py':sha(__file__)" in source or '"intake_reuse394.py":sha(__file__)' in source
actual=json.loads((F/'supplemental_git_evidence/completion26-peer-review-20261224/actual_tree_file_bindings.json').read_bytes())
actual_map={r['path']:r for r in actual['files']}
required_node=next(n for n in ast.walk(tree) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='required_actual' for t in n.targets))
required_paths=[ast.literal_eval(k) for k in required_node.value.keys]
assert len(required_paths)==12 and all(p in actual_map for p in required_paths)
assert 'wrapper["scope"]' in source and 'wrapper["local_validation"]' in source and 'wrapper["original_evidence"]' in source
assert 'wrapper["counts"]' not in source and 'wrapper["native_validation"]' not in source and 'wrapper["evidence_files"]' not in source
assert 'pub["peer_commit"]' in source and 'pub["peer_tree"]' in source
syntax=0
for f in F.rglob('*.py'):
 ast.parse(f.read_text(),filename=str(f));syntax+=1
(F/'preparation').mkdir(exist_ok=True)
for name in ['generate_metadata.py','render_adapter.py','wrapper_contract.txt','adapter_metadata_delta.diff','metadata_preparation.json','rendered.json']:
 (F/'preparation'/name).write_bytes((P/name).read_bytes())
(F/'preparation/prepare_fixture_and_freeze.py').write_bytes(Path(__file__).read_bytes())
for p in sorted((P/'preparation_history').rglob('*')):
 if p.is_file():
  dst=F/'preparation'/'history'/p.relative_to(P/'preparation_history');dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(p.read_bytes())
report={'schema':'p196-accepted394-source-data-preparation/v1','status':'PASS_SOURCE_DATA_AND_AST_ONLY_RUNTIME_METADATA_REVIEW_PENDING',
'prior_control_files_unchanged':449,'supplemental_git_files':32,'supplemental_original_git_records':31,
'original_current_control_files':16,'original_current_source_files':154,'prior_history_members':2860,
'current_cohort_aliases':181,'metadata_fixture_files':count,'fixture_path':str(W),'python_AST_files_parsed':syntax,
'ordered_previous_pairs':380,'new_original_passes':14,'original_endpoint_axiom_audits':24,
'original_failed':6,'original_blocked':8,'exact_pairs':394,'root_expected_pairs_equal':True,'prior_order_unchanged':True,
'original_artifact_previously_verified_once':True,
'original_artifact_custody':'SOLE_DOWNLOAD_FULL_ORIGINAL_LIBRARY_SAVE_AND_ROOT_SAME_ZIP_VALIDATION',
'additional_library_saves':0,'original_artifact_redownloads':0,'adapter_imports':0,'accepted_rows_calls':0,
'prepare_calls':0,'read_intake_calls':0,'compiler_calls':0,'checker_calls':0,'queries':0,
'accepted_object_files_read_or_written_in_this_metadata_stage':0,'proof_acceptance_inherited_only_from_original_receipts':True,
'actual26_peer_schema':'scope/local_validation/original_evidence; peer publication uses peer_commit/peer_tree',
'metadata_generator_history':'preparation/history/supplemental_record_schema/'}
pins={'intake_adapter_sha256':H(source.encode()),'config_sha256':H((F/'cohort_binding.json').read_bytes()),
'cohort_binding_sha256':H((F/'cohort_binding.json').read_bytes()),'accepted394_core_sha256':H((F/'accepted394_core.json').read_bytes()),
'original_bindings_sha256':H((F/'completion26_original_bindings.json').read_bytes())}
report['pins']=pins.copy();(F/'metadata_validation.json').write_bytes(E(report))
pins['environment_metadata_validation_sha256']=H(E(report))
evidence={'run':51719063285,'job':159881058905,'source_commit':C['source_commit'],'artifact_id':C['artifact']['id'],
'artifact_bytes':C['artifact']['bytes'],'artifact_sha256':C['artifact']['sha256'],'gate_sha256':C['cohort']['files']['gate_receipt.json']['sha256']}
const={n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and len(n.targets)==1
 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ['PARSER_RELATIVE','BUILDER_RELATIVE']}
handoff={'schema':'p196-accepted394-independent-review-handoff/v1','status':'FROZEN_SOURCE_DATA_READY_INDEPENDENT_METADATA_REVIEW_PENDING',
'frozen_directory':str(F),'metadata_fixture':str(W),'original_artifact_local_path':str(R/'P196_Completion26_Original_51719063285.zip'),
'original_artifact_library_file_id':'libfile_4d6fd1bf0e5c8191896b716867a34cb2',
'original_artifact_library_receipt_sha256':'af864933f23abefd6deb6ba3adacd32cd03333b49c99f2124bbf27bd0a4ae758',
'pins':pins,'original_evidence':evidence,
'public_adapter_contract':{'module':'intake_reuse394.py','constants':['CORE394_SHA','CONFIG_SHA','GATE_SHA','ARTIFACT_ID','ARTIFACT_SHA','ORIGINAL_BINDINGS_SHA','PARSER_RELATIVE','BUILDER_RELATIVE'],
'helpers':'unchanged inherited helpers','prepare':'prepare(SimpleNamespace(artifact=<exact original26 ZIP>,work=<fresh isolated directory>))',
'read_intake':'read_intake(work,intake_sha256)','metadata_only_functions':['accepted_rows(work)','intake_fields()','evidence_pins()'],
'parser_relative_path':const['PARSER_RELATIVE'],'builder_relative_path':const['BUILDER_RELATIVE']},
'independent_review_protocol':{'required_fields':['status','pins','original_evidence','accepted_pairs'],
'required_pin_aliases':['config_sha256','cohort_binding_sha256','intake_adapter_sha256','accepted394_core_sha256','original_bindings_sha256'],
'expected_status':'PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION','expected_accepted_pairs':394,
'process_and_network_blocked':True,'prepare_and_read_intake_blocked':True,'accepted_object_writes':0},
'scope':{'accepted_pairs':394,'previous_pairs':380,'individual_passes':14,'endpoint_audits_preserved':24,
'failed_not_accepted':6,'blocked_not_accepted':8,'whole_original_gate_passed':False},
'publication_authorization':'Await Root independent metadata review and fresh author-head parent; no ref mutation or activation.'}
(F/'handoff.json').write_bytes(E(handoff))
files={f.relative_to(F).as_posix():{'bytes':f.stat().st_size,'sha256':H(f.read_bytes())}
 for f in sorted(F.rglob('*')) if f.is_file() and f.relative_to(F).as_posix()!='control_manifest.json'}
manifest={'schema':'p196-accepted394-frozen-intake-controls/v1','status':'SOURCE_AND_DATA_ONLY_FULL_INTAKE_NOT_EXECUTED',
'files':files,'file_count_excluding_manifest':len(files),'frozen_file_count_including_manifest':len(files)+1,
'pins':pins,'original_evidence':evidence,'prior_control_files':449,'accepted_pairs':394,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0}
(F/'control_manifest.json').write_bytes(E(manifest))
all_files={f.relative_to(F).as_posix():{'bytes':f.stat().st_size,'sha256':H(f.read_bytes())} for f in sorted(F.rglob('*')) if f.is_file()}
(P/'frozen_inventory.json').write_bytes(E({'files':all_files,'file_count':len(all_files),'bytes':sum(v['bytes'] for v in all_files.values()),'control_manifest_sha256':H(E(manifest))}))
print(json.dumps({'status':report['status'],'pins':pins,'control_manifest_sha256':H(E(manifest)),'handoff_sha256':H(E(handoff)),
'frozen_file_count':len(all_files),'frozen_bytes':sum(v['bytes'] for v in all_files.values()),'fixture_files':count,'fixture':str(W),'frozen':str(F)}))
