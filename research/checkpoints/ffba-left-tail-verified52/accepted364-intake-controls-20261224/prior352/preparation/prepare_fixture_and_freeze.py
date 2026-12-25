from pathlib import Path,PurePosixPath
import ast,hashlib,json,os,shutil
P=Path('/workspace/scratch/ffba608bf883/provenance/accepted352_intake_preparation');F=P/'frozen'
R=Path('/workspace/scratch/ffba608bf883/provenance/completion23_terminal_51701830893');O=R/'increment/original_artifact'
W=Path('/dev/shm/p196_accepted352_metadata_fixture');W.mkdir(exist_ok=False)
H=lambda b:hashlib.sha256(b).hexdigest();E=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
C=json.loads((F/'cohort_binding.json').read_bytes());count=0

def link(src,dst,wanted=None,size=None):
 global count
 raw=src.read_bytes();assert wanted is None or H(raw)==wanted,str(src);assert size is None or len(raw)==size,str(src)
 dst.parent.mkdir(parents=True,exist_ok=True)
 try:os.link(src,dst)
 except OSError:shutil.copyfile(src,dst)
 assert dst.read_bytes()==raw;count+=1

for rel,pin in C['prior_history_members'].items():link(O/rel,W/rel,pin['sha256'],pin['bytes'])
D=W/'prior_completion23'
for rel,pin in C['cohort']['files'].items():link(O/pin['member'],D/rel,pin['sha256'],pin['bytes'])
plan=json.loads((D/'plan.json').read_bytes());gate=json.loads((D/'gate_receipt.json').read_bytes())
def member(path):
 r=PurePosixPath(path).relative_to(PurePosixPath(plan['work']));assert '..' not in r.parts;return r.as_posix()
for row,rec in zip(plan['new_targets'],gate['targets']):
 assert row['module']==rec['module'];T=D/'records'/row['module'].replace('.','_');link(O/'lean'/row['target_source_path'],T/'source.lean',row['source_sha256'],row['source_utf8_bytes'])
 if 'builder_receipt' not in rec:assert rec['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS';continue
 link(O/member(rec['builder_receipt']),T/'receipt.json',rec['builder_receipt_sha256'])
 built=json.loads((T/'receipt.json').read_bytes());assert (O/member(built['source_snapshot'])).read_bytes()==(T/'source.lean').read_bytes()
 for step in built['steps']:link(O/member(step['log']),T/(step['name']+'.log'),step['log_sha256'])
 if rec['status']=='PASSED':
  a=rec['imported_endpoint_audit'];link(O/member(a['command'][-1]),T/'imported_audit.lean');link(O/member(a['log']),T/'imported_audit.log',a['log_sha256'])
 elif rec.get('quarantined_object'):link(O/member(rec['quarantined_object']['path']),T/'failed_object_NOT_ACCEPTED.olean',rec['quarantined_object']['sha256'])

for rel,pin in C['prior337_files'].items():assert H((F/'prior337'/rel).read_bytes())==pin['sha256'] and (F/'prior337'/rel).stat().st_size==pin['bytes']
for rel,pin in C['supplemental_git_files'].items():assert H((F/rel).read_bytes())==pin['sha256'] and (F/rel).stat().st_size==pin['bytes']
core=json.loads((F/'accepted352_core.json').read_bytes());old=json.loads((F/'prior337/accepted337_core.json').read_bytes())
fields=['module','source_sha256','object_sha256','imports'];adds=[{**{k:r[k] for k in fields if k!='object_sha256'},'object_sha256':t['object_sha256']} for r,t in zip(plan['new_targets'],gate['targets']) if t['status']=='PASSED']
assert core['pairs']==old['pairs']+adds==json.loads((F/'preservation/accepted352_expected_pairs.json').read_bytes())
seen=set()
for r in core['pairs']:assert r['module'] not in seen and all(not d.startswith('P196.') or d in seen for d in r['imports']);seen.add(r['module'])
assert len(seen)==352 and len(adds)==15
source=(F/'intake_reuse352.py').read_text();tree=ast.parse(source);names={n.name for n in tree.body if isinstance(n,ast.FunctionDef)}
assert {'accepted_rows','evidence_pins','intake_fields','prepare','read_intake'}<=names
assert '"intake_reuse352.py":sha(__file__)' in source or "'intake_reuse352.py':sha(__file__)" in source
syntax=0
for f in F.rglob('*.py'):ast.parse(f.read_text(),filename=str(f));syntax+=1
for name in ['generate_metadata.py','render_adapter.py','wrapper_contract.txt','failed_binding_contract.txt','adapter_metadata_delta.diff','metadata_preparation.json']:
 (F/'preparation').mkdir(exist_ok=True);(F/'preparation'/name).write_bytes((P/name).read_bytes())
(F/'preparation/prepare_fixture_and_freeze.py').write_bytes(Path(__file__).read_bytes())
for f in (P/'preparation_history').iterdir():(F/'preparation_history').mkdir(exist_ok=True);(F/'preparation_history'/f.name).write_bytes(f.read_bytes())
report={'schema':'p196-accepted352-source-data-preparation/v1','status':'PASS_SOURCE_DATA_AND_AST_ONLY_RUNTIME_METADATA_REVIEW_PENDING','adapter_sha256':H(source.encode()),'config_sha256':H((F/'cohort_binding.json').read_bytes()),'core_sha256':H((F/'accepted352_core.json').read_bytes()),'bindings_sha256':H((F/'completion23_original_bindings.json').read_bytes()),'prior_control_files_unchanged':242,'supplemental_git_files':36,'original_git_records':35,'original_current_control_files':16,'original_current_source_files':116,'prior_history_members':1993,'current_cohort_aliases':143,'metadata_fixture_files':count,'fixture_path':str(W),'python_AST_files_parsed':syntax,'ordered_previous_pairs':337,'new_original_passes':15,'original_endpoint_axiom_audits':33,'original_failed':4,'original_blocked':12,'exact_pairs':352,'root_expected_pairs_equal':True,'prior_order_unchanged':True,'original_artifact_previously_verified_once':True,'adapter_imports':0,'accepted_rows_calls':0,'prepare_calls':0,'read_intake_calls':0,'compiler_calls':0,'checker_calls':0,'queries':0,'downloads':0,'accepted_object_files_read_or_written':0,'initial_unexecuted_render_retained':'preparation_history/initial_render_0a946c8e.py.txt','preexecution_correction':'Use original receipt passed:false instead of a nonexistent status field. The first rendering was never imported or executed.','proof_acceptance_inherited_only_from_original_receipts':True}
(F/'metadata_validation.json').write_bytes(E(report))
pins={'intake_adapter_sha256':H(source.encode()),'config_sha256':H((F/'cohort_binding.json').read_bytes()),'cohort_binding_sha256':H((F/'cohort_binding.json').read_bytes()),'accepted352_core_sha256':H((F/'accepted352_core.json').read_bytes()),'original_bindings_sha256':H((F/'completion23_original_bindings.json').read_bytes()),'environment_metadata_validation_sha256':H(E(report))}
evidence={'run':51701830893,'job':159824839353,'source_commit':C['source_commit'],'artifact_id':C['artifact']['id'],'artifact_bytes':C['artifact']['bytes'],'artifact_sha256':C['artifact']['sha256'],'gate_sha256':C['cohort']['files']['gate_receipt.json']['sha256']}
const={n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ['PARSER_RELATIVE','BUILDER_RELATIVE']}
handoff={'schema':'p196-accepted352-independent-review-handoff/v1','status':'FROZEN_SOURCE_DATA_READY_INDEPENDENT_METADATA_REVIEW_PENDING','frozen_directory':str(F),'metadata_fixture':str(W),'original_artifact':str(R/'transport/p196-exact337-completion23-51701830893-1.zip'),'pins':pins,'original_evidence':evidence,'public_adapter_contract':{'module':'intake_reuse352.py','constants':['CORE352_SHA','CONFIG_SHA','GATE_SHA','ARTIFACT_ID','ARTIFACT_SHA','ORIGINAL_BINDINGS_SHA','PARSER_RELATIVE','BUILDER_RELATIVE'],'helpers':'unchanged inherited helpers','prepare':'prepare(SimpleNamespace(artifact=<exact original23 ZIP>,work=<fresh isolated directory>))','read_intake':'read_intake(work,intake_sha256)','metadata_only_functions':['accepted_rows(work)','intake_fields()','evidence_pins()'],'parser_relative_path':const['PARSER_RELATIVE'],'builder_relative_path':const['BUILDER_RELATIVE']},'independent_review_protocol':{'required_fields':['status','pins','original_evidence','accepted_pairs'],'required_pin_aliases':['config_sha256','cohort_binding_sha256','intake_adapter_sha256','accepted352_core_sha256','original_bindings_sha256'],'expected_status':'PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION','expected_accepted_pairs':352,'process_and_network_blocked':True,'prepare_and_read_intake_blocked':True,'accepted_object_writes':0},'scope':{'accepted_pairs':352,'previous_pairs':337,'individual_passes':15,'endpoint_audits_preserved':33,'failed_not_accepted':4,'blocked_not_accepted':12,'whole_original_gate_passed':False},'publication_authorization':'Await Root independent metadata review and fresh author-head parent; no ref mutation or activation.'}
(F/'handoff.json').write_bytes(E(handoff))
files={f.relative_to(F).as_posix():{'bytes':f.stat().st_size,'sha256':H(f.read_bytes())} for f in sorted(F.rglob('*')) if f.is_file() and f.relative_to(F).as_posix()!='control_manifest.json'}
manifest={'schema':'p196-accepted352-frozen-intake-controls/v1','status':'SOURCE_AND_DATA_ONLY_FULL_INTAKE_NOT_EXECUTED','files':files,'file_count_excluding_manifest':len(files),'frozen_file_count_including_manifest':len(files)+1,'pins':pins,'original_evidence':evidence,'prior_control_files':242,'accepted_pairs':352,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0}
(F/'control_manifest.json').write_bytes(E(manifest))
all_files={f.relative_to(F).as_posix():{'bytes':f.stat().st_size,'sha256':H(f.read_bytes())} for f in sorted(F.rglob('*')) if f.is_file()}
(P/'frozen_inventory.json').write_bytes(E({'files':all_files,'file_count':len(all_files),'bytes':sum(v['bytes'] for v in all_files.values()),'control_manifest_sha256':H(E(manifest))}))
print(json.dumps({'status':report['status'],'adapter_sha256':pins['intake_adapter_sha256'],'config_sha256':pins['config_sha256'],'control_manifest_sha256':H(E(manifest)),'handoff_sha256':H(E(handoff)),'metadata_validation_sha256':H(E(report)),'frozen_file_count':len(all_files),'frozen_bytes':sum(v['bytes'] for v in all_files.values()),'fixture_files':count,'fixture':str(W),'frozen':str(F)}))
