from pathlib import Path
import ast, copy, hashlib, json

B=Path('/home/agent/uniform_eight18_tenth44_gate_0001'); P=B/'packet'
ROOT='research/checkpoints/f86-eight18-tenth-correlated-native-20261225'
BRANCH='research/f86-eight18-tenth-correlated-native-20261225'
PARENT='6227c257f5ffbfbd92660e735a7a4580e35deb9e'
SOURCE='ca99c1896aedfe1ea893bbfc80fab73f24048517'
REVIEW='f380347a21b9aac379ae881c4a04e29c5d327c2e'
CUSTODY='b3d7057aaddc200b66a3c6e5ee5824640ff9df38'
STATUS='PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE'
def raw(n): return (P/n).read_bytes()
def data(n): return json.loads(raw(n))
def sha(b): return hashlib.sha256(b).hexdigest()
def row(n):
 b=raw(n)
 return {'path':n,'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def spec(n): return {'file':n,**{k:v for k,v in row(n).items() if k!='path'}}
def put(n,v):
 p=P/n; p.parent.mkdir(parents=True,exist_ok=True)
 b=v if isinstance(v,bytes) else v.encode() if isinstance(v,str) else (json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode()
 p.write_bytes(b); p.chmod(0o644); return spec(n)
def names(): return [p.relative_to(P).as_posix() for p in sorted(P.rglob('*')) if p.is_file()]

constants={}
for n in ast.parse(raw('run_gate.py').decode()).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  try: constants[n.targets[0].id]=ast.literal_eval(n.value)
  except (ValueError,TypeError): pass
pins=data('gate_pins.json'); pins.pop('files',None)
old=data('original43/gate_pins.json'); approval=data('eight18_admission/ROOT_ACCEPTANCE.json')
claim=data('ACTUAL_NATIVE_CLAIM.json')['task']; target=pins['targets'][0]
assert claim=={'taskId':'p196-r64-eight18-tenth-native-44-1-1','agentNumber':64,'owner':'bowen','fence':1,
 'status':'active','resultEventId':None,'updatedAt':1798260112963,'expiresAt':1798261012963}
assert pins['enabled'] is False and pins['new_scope']==constants['SCOPE']
# These two descriptive fields identify the CURRENT new target. Their old values remain verbatim in original43.
pins['new_source_commit']=SOURCE
pins['new_source_review_commit']=REVIEW
pins['historical_original43_config']['historical_new_source_commit']=old['new_source_commit']
pins['historical_original43_config']['historical_new_source_review_commit']=old['new_source_review_commit']
pins['historical_original43_config']['historical_only']=True

allowed=[
 'Replace only INDEPENDENT_CONTROL_REVIEW.json with a genuine complete current independent controls receipt.',
 'Set enabled true and activation_blockers empty; bind that exact review SHA in the files map and exact {file,sha256} control_review descriptor.',
 'Root alone installs a byte-identical WORKFLOW.yml at the proposed .github workflow after fresh live owned lease, main, unused route and zero prior run checks.'
]
req={'schema':1,'required_status':STATUS,'approved_scope':constants['SCOPE'],'approved_limits':constants['LIMITS'],
 'approved_code_sha256':{n:spec(n)['sha256'] for n in constants['CODE']},
 'approved_workflow_sha256':spec('WORKFLOW.yml')['sha256'],
 'approved_input_handoff_sha256':spec('ACCEPTED44_HANDOFF.json')['sha256'],
 'approved_operative_closure':pins['closure'],
 'approved_immutable_input_sha256_rule':'Exactly every gate_pins.files entry except INDEPENDENT_CONTROL_REVIEW.json; original and historical files are included.',
 'operative_control_review_spec_rule':'Exactly {file,sha256}; no bytes field.',
 'native_source_audits':[target],'genuine_source_review':pins['source_authorities'],
 'source_review_actual_schema':{'schema':1,'status':'PASS_UNCOMPILED','candidate_commit':SOURCE,
   'source_type_field':'complete_source_type','audit_type_field':'complete_literal_audit_type','scope_field':'scope',
   'source_original_binders':17,'source_original_premises':14,'public_quadruples':33,'whole_source_bodies':87,
   'verification':{'checks':726,'failed':[]},'review_commit':REVIEW},
 'genuine_eight18_admission':pins['current_dependency_admission'],
 'original_custody':{'commit':CUSTODY,'root':'research/checkpoints/f86-eight18-explicit-carry-native-20261225/actual_51891982051_1',
   'outcome':spec('eight18_admission/OUTCOME.json'),'complete_publication_readback':spec('eight18_admission/SOURCE_READBACK.json')},
 'prior_control_review':{'commit':'29320c9d30d4d3b1d78fef6fbab0e1a1a9c225e3',
   'path':'research/checkpoints/f86-eight18-explicit-carry-independent-control-review-20261225/INDEPENDENT_CONTROL_REVIEW.json',
   'retained_file':spec('original43/INDEPENDENT_CONTROL_REVIEW.json')},
 'current_task_snapshot':claim,'current_task_snapshot_is_live_preflight':False,'outer_job_minutes':90,
 'native_body':{'bytes':3921,'sha256':'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4'},
 'historical_bootstrap':{'files':1143,'commit':'21598f8ea77ab253b94ebc6cbda191037057faeb',
   'actual_tree':'a8aab31ab5ccd7cdf7fd1557eab6271d021d792f','retained_prefix':'original43'},
 'allowed_root_finalization':allowed,
 'review_required':[
   'All 1143 accepted43 bootstrap files and every historical provider, source/object/trace/key identity, original mode and unknown runtime field remain exact.',
   'The current manifest is the resolver-supported enabled schema and appends exactly the accepted original Eight18 source/object row. Both repository_file objects are already hosted; no raw-object hosting is claimed.',
   'The actual root acceptance 6227, complete custody b3d7057, original three logs/run/export/source/audit/object and all original43/runtime5151 checks are separately bound.',
   'The genuine root source review f380 is consumed directly through candidate_commit, scope, complete_source_type and complete_literal_audit_type; its historical pending source packet is unchanged.',
   'All 20 controller and 12 workflow exact inverses, full configuration inverse and unchanged 3921-byte native stage implementation must be checked.',
   'Every current44 accepted-object/link/source/mode/runtime preservation failure feeds the overall failed status before save/need. No old proof stage is reachable through prior metadata validation.',
   'The full original17/14 endpoint, five conclusion implications and complete literal33-quadruple audit remain exact. No model is rerun.',
   'The gate remains disabled. Genuine independent current controls and root fresh lease/route/main/workflow preflight are mandatory.'
 ],
 'author_qualification':'Uniform authored this new source and these controls. Root independently reviewed the source and accepted the original Eight18 execution after genuine Cap custody. Earlier related controls and custody roles are disclosed; this author packet is not independent controls approval.',
 'author_actions':{k:0 for k in ['controller','metadata_check','helper','Lean','checker','models','provider_acquisitions','old_replays','refs']}}
put('CONTROL_REVIEW_REQUIREMENTS.json',req)
put('FINALIZATION_CONTRACT.json',{'schema':1,'candidate_enabled':False,'required_review':STATUS,
 'review_descriptor_keys':['file','sha256'],'source_review_frozen':pins['source_authorities'],
 'accepted_eight18_frozen':pins['current_dependency_admission'],'claim_frozen':claim,
 'allowed_changes':allowed,'all_other_files_immutable':True,'author_metadata_check':False,
 'metadata_preflight':'The unchanged workflow executes the enabled metadata-only --check before runtime hydration or any proof stage. The disabled candidate would exit2; it was not invoked by the author.'})
put('READINESS.json',{'schema':1,'status':'DISABLED_PENDING_GENUINE_INDEPENDENT_CURRENT_CONTROL_REVIEW',
 'scope':constants['SCOPE'],'source_review':REVIEW,'source_candidate':SOURCE,'accepted_input_count':44,
 'pending_input_count':0,'accepted_eight18':PARENT,'claim_snapshot':claim,
 'claim_snapshot_is_live':False,'current_control_approval':False,'current_native_acceptance':False,
 'author_metadata_check_run':False,'workflow_metadata_check_mandatory':True,
 'current_source_compilation_required':True,'old_input_proof_stages':0,
 'blockers':['Genuine independent complete current controls review','Root fresh live authority and unused route/main/workflow check'],
 'activation_authority':'root64 only'})

prior_rows=json.loads((B/'ORIGINAL43_BYTE_BINDINGS.json').read_bytes())
prior_meta=json.loads((B/'AUTHENTICATED_ORIGINAL43_METADATA.json').read_bytes())
source_tree=json.loads((B/'AUTHENTICATED_SOURCE_TREE.json').read_bytes())
selected=json.loads((B/'SELECTED_ORIGINAL18_BINDINGS.json').read_bytes())
put('BASELINE_PRESERVATION.json',{'schema':1,'status':'AUTHOR_COMPLETE_BYTE_PRESERVATION_NOT_INDEPENDENT_APPROVAL',
 'baseline_commit':'21598f8ea77ab253b94ebc6cbda191037057faeb','baseline_root':'research/checkpoints/f86-eight18-explicit-carry-native-20261225',
 'actual_packet_tree':'a8aab31ab5ccd7cdf7fd1557eab6271d021d792f','retained_prefix':'original43',
 'regular_bodies':len(prior_rows),'bytes':sum(r['bytes'] for r in prior_rows),'rows':prior_rows,
 'all_originals_unchanged':True,'all_historical_failures_retained':True,
 'source_review_files':95,'source_review_tree':source_tree['sha'],
 'selected_original18_files':selected,'selected_raw_object_rehosted':False,
 'prior_controller_call_scope':'Only its immutable validate_original_authority function is delegated during future root-approved preflight; no prior main/native stage is invoked.'})
put('INTAKE44_INTERFACE.json',{'schema':1,'resolver':spec('restore_imports.py'),
 'manifest_schema':'p196-r71-global-accepted-provider-manifest-v1','manifest_enabled':True,
 'gate_enabled':False,'current_count':44,'prior_count':43,'original_rows_and_providers_exact':True,
 'prior_manifest':spec('original43/accepted_imports.json'),'current_manifest':spec('accepted_imports.json'),
 'new_component':spec('EIGHT18_ACCEPTED_COMPONENT.json'),'current_admission':pins['current_dependency_admission'],
 'source_provider_kind':'repository_file','object_provider_kind':'repository_file',
 'source_object_commit':CUSTODY,'raw_object_git_blob':'64535552f784bcaa02bab727b9fbb90aeb344a53',
 'original_source_object_mode':420,'restored_source_object_mode':292,'original_trace':None,'original_replay_key':None,
 'preserved_unknowns':approval['authority_preservation'],'author_physical_restoration':False,
 'future_full_root_preservation':{'source_hashes':44,'object_hashes':44,'original_links':44,'input_mode':292,'runtime_entries':5151,
  'restored_objects_failure_changes_overall_status':True,'mode_failure_changes_overall_status':True,'runtime_failure_changes_overall_status':True}})
prefix='r64-eight18-tenth-native'; module=target['module']; short=module.rsplit('.',1)[1]
projection={'r64-eight18-tenth-bootstrap.log':None,
 prefix+'/objects/'+module.replace('.','/')+'.olean':None,
 prefix+'/lean/'+module.replace('.','/')+'.lean':{'bytes':target['source_bytes'],'sha256':target['source_sha256']},
 prefix+'/lean/Audits/'+short+'.lean':{'bytes':target['audit_bytes'],'sha256':target['audit_sha256']},
 **{prefix+'/evidence/'+short+'.'+stage+'.log':None for stage in ['compile','official_replay','imported_audit']},
 prefix+'/evidence/run.json':None,'r64-eight18-tenth-native-export-manifest.json':None}
put('ORIGINAL_BYTE_PROJECTION.json',{'schema':1,'workflow':spec('WORKFLOW.yml'),'expected_paths':projection,
 'source':spec(target['source_file']),'audit':spec(target['audit_file']),'sealed_archive_first':True,
 'protocol':'P196_EVIDENCE_JSON','native_acceptance_claimed':False,'projected_partial_objects_not_accepted':True,
 'per_file_bytes':16777216,'total_bytes':16777216,'chunk_bytes':24576,'old_import_roots_exported':False,
 'old_proof_executions':0,'absent_members':'Retained explicitly in missing_files, never reconstructed or silently treated as accepted.',
 'prior_raw_objects_in_packet':'The unchanged export rule omits every historical .olean; only the one current new target object may be exported.'})
put('HISTORY_QUALIFICATIONS.json',{'schema':1,'parent':PARENT,'current_original18_custody':CUSTODY,
 'current_original18_bootstrap':'21598f8ea77ab253b94ebc6cbda191037057faeb',
 'source_freeze_status':'The original87 source bodies retain accepted43 plus pending18 as true historical state. The separate current6227 admission supplies input44.',
 'original43_preserved_files':1143,'original43_current_native_implementation':'Unchanged prior stage implementation; no prior proof stages are run by the new consumer.',
 'accepted43_manifest_context':'Original42 accepted inputs plus accepted Eight49; not an interchangeable other43 closure.',
 'native_source_compiled':False,'native_source_accepted':False,'trace_and_key_for_accepted18':None,
 'mode_qualifications':{'old_Eight49_source_mode':None,'new_original_Eight18_source_object_modes':420,
   'current_restored_read_only_mode':292,'publication_regular_file_mode':'100644'},
 'root_acceptance_physical_rehash_qualification':approval['authority_preservation']['physical_import_roots_and_runtime_rehashed_now'],
 'old_runtime_unknowns_preserved':True,'original_provider_reacquisitions':0})
put('AUTHORING_RECOVERY.json',{'schema':1,'scope':'Own data copy, exact string construction, JSON/hash/AST inspection only.',
 'builder_variant01':{'status':'FAILED_BEFORE_CONTROLLER_WRITE','cause':'One excess indentation space in the exact accepted18 receipt span selector.'},
 'builder_variant02':{'status':'FAILED_BEFORE_WORKFLOW_WRITE','cause':'Broad work-directory prefix replacement also consumed the distinct workflow schema selector; fixed using the exact quote/slash-delimited prefix replacements.'},
 'builder_variant03':{'status':'STATIC_CORE_CONSTRUCTION_COMPLETE','controller_groups':20,'workflow_groups':12},
 'author_checker_variant01':{'status':'ONE_STATIC_INSPECTOR_ASSERTION_FAILED','cause':'The author inspector looked for original_mode in the unchanged generic resolver. That descriptive authority field is enforced by the current controller, while the resolver enforces bytes/SHA/Git and restores0444. The inspector was split into those two actual responsibilities; controller and helper bytes were unchanged.'},
 'pre_dispatch_interruptions':'No project/native action was dispatched by interrupted builder write attempts.',
 'failures_are_not_native_failures':True,'originals_unchanged':True,'controller_helper_Lean_model_provider_ref_actions':0})

for n in ['build_core.py','authority_function.txt','source_validation.txt','materialize_data.py']:
 put('authoring/'+n,(B/n).read_bytes())
put('authoring/finalize_packet.py',Path(__file__).read_bytes())
for f in sorted((B/'builder_history').glob('*')):
 if f.is_file():put('authoring/history/'+f.name,f.read_bytes())
for n in ['MATERIALIZATION.json','BUILD_CORE_RESULT.json','AUTHENTICATED_SOURCE_TREE.json','AUTHENTICATED_ORIGINAL43_METADATA.json']:
 put('authoring/'+n,(B/n).read_bytes())
if (B/'verify_packet_data.py').exists():put('AUTHOR_DATA_CHECKER.py',(B/'verify_packet_data.py').read_bytes())
put('README.md','# Disabled Eight18 tenth-correlated consumer\n\nExactly44 accepted input modules, one new module, one complete original17-binder/14-premise endpoint, and three new proof stages. This packet preserves the complete1143-body original43 bootstrap, all95 source/review bodies, the genuine current6227 original Eight18 acceptance and selected exact original product evidence.\n\nThe current manifest appends only the original accepted Eight18 source and object via the existing immutable repository_file transport. All43 original rows/providers/modes/trace/key/unknown fields are unchanged. The raw accepted object is already hosted; no acquisition or rehosting was performed. Historical source packets still record the then-pending dependency honestly.\n\nThe new source is independently source-reviewed and remains uncompiled. Current controls are authored but await genuine independent approval. The gate remains disabled. Root alone may finalize, perform fresh ownership/route/main checks, install the exact workflow, and collect originals. The original3921-byte stage implementation, runtime5151 identities and narrow process limits remain exact. No project controller, helper, Lean, checker, model, provider or ref operation was executed during authoring.\n')

before={k:v for k,v in old.items() if k!='files'}; groups=[]
for k in sorted(set(before)|set(pins)):
 if before.get(k)!=pins.get(k) or (k in before)!=(k in pins):
  groups.append({'field':k,'before_present':k in before,'before':before.get(k),'after_present':k in pins,'after':pins.get(k)})
trial=copy.deepcopy(before)
for r in groups:
 if r['after_present']:trial[r['field']]=r['after']
 else:trial.pop(r['field'],None)
assert trial==pins
for r in reversed(groups):
 if r['before_present']:trial[r['field']]=r['before']
 else:trial.pop(r['field'],None)
assert trial==before
put('CONFIG_DELTA.json',{'schema':1,'baseline':spec('original43/gate_pins.json'),'groups':groups,'group_count':len(groups),
 'complete_config_forward_and_inverse':True,'file_map':{'before':'original43/gate_pins.json','before_count':1142,
 'after_rule':'All actual regular packet bodies except gate_pins.json; full identities are bound in the two maps.',
 'inverse_rule':'Restore the complete immutable original43/gate_pins.json files map, with every original byte retained.'},
 'current_new_source_fields_corrected':True,'old_new_source_fields_preserved_in_historical_original43_config':True})
base_names=[n for n in names() if n not in ['BODY_BINDINGS.json','SOURCE_MANIFEST.json','gate_pins.json']]
put('BODY_BINDINGS.json',{'schema':1,'status':'AUTHOR_EXACT_BYTE_BINDINGS_NOT_INDEPENDENT_APPROVAL',
 'rows':[row(n) for n in base_names],'count':len(base_names),'excludes':['BODY_BINDINGS.json','SOURCE_MANIFEST.json','gate_pins.json']})
manifest_names=[n for n in names() if n not in ['SOURCE_MANIFEST.json','gate_pins.json']]
put('SOURCE_MANIFEST.json',{'schema':1,'status':'DISABLED_AWAITING_GENUINE_INDEPENDENT_CONTROL_REVIEW','root':ROOT,'parent':PARENT,
 'files':[row(n) for n in manifest_names],'excludes':['SOURCE_MANIFEST.json','gate_pins.json'],'new_scope':constants['SCOPE'],
 'source_commit':SOURCE,'source_review_commit':REVIEW,'accepted_eight18_admission':PARENT})
pins['files']={n:sha(raw(n)) for n in names() if n!='gate_pins.json'}
put('gate_pins.json',pins)
rows=[row(n) for n in names()]
(B/'FINAL_MAP.json').write_text(json.dumps(rows,indent=2)+'\n')
result={'status':'DISABLED_PACKET_PREPARED_STATIC_ONLY','packet':str(P),'root':ROOT,'parent':PARENT,
 'files':len(rows),'bytes':sum(r['bytes'] for r in rows),'pins':len(pins['files']),
 'immutable_approval_rows':len(pins['files'])-1,'code_hashes':len(constants['CODE']),
 'config_groups':len(groups),'controller':spec('run_gate.py'),'workflow':spec('WORKFLOW.yml'),
 'pins_identity':spec('gate_pins.json'),'scope':constants['SCOPE'],'required_status':STATUS,
 'source_review':REVIEW,'eight18_admission':PARENT,'task_snapshot':claim,
 'author_native_provider_ref_actions':0}
(B/'HANDOFF_PREPUBLICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
