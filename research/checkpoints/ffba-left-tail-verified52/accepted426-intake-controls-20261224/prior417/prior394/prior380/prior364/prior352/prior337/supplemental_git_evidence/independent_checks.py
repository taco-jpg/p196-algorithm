#!/usr/bin/env python3
"""Completion22 immutable-input and rejection-fixture review; no proof or intake."""
import ast,copy,hashlib,importlib.util,json,os,pathlib,socket,subprocess,sys,urllib.request
sys.dont_write_bytecode=True
ROOT=pathlib.Path('/tmp/p196_completion22_checkout')
OUT=pathlib.Path('/tmp/p196_completion22_peer_review_197d9ed2')
PREFIX=pathlib.Path('research/checkpoints/ffba-left-tail-verified52')
PACKET=ROOT/PREFIX/'completion22-hosted-20261224'
SOURCE=ROOT/PREFIX/'completion22-source-20261224'
INTAKE=ROOT/PREFIX/'accepted328-intake-controls-20261224'
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def save(name,data):
 p=OUT/name;p.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n');return sha(p.read_bytes())
blocked_calls=[]
def prohibited(*a,**kw):
 blocked_calls.append({'argument_count':len(a),'keyword_names':sorted(kw)})
 raise AssertionError('Independent review forbids process, network, artifact intake and proof calls')
for key in ['Popen','run','call','check_call','check_output']:setattr(subprocess,key,prohibited)
for key in ['system','popen']:setattr(os,key,prohibited)
socket.socket=socket.create_connection=urllib.request.urlopen=prohibited
e=json.loads((OUT/'actual_git_tree_evidence.json').read_bytes())
source_commit=json.loads((OUT/'actual_source_commit.json').read_bytes())
assert e['candidate']['sha']=='197d9ed23297bcbbcef7647f32ad26e2bee2380f'
assert e['candidate']['tree']['sha']==e['root']['sha']=='9a5d0967685e88556bb1a78c4ad03882633d12bf'
assert [p['sha'] for p in e['candidate']['parents']]==['576bd4606dab1964ee97202e0a71885e32bab5ca']
def child(tree,name):
 assert tree['truncated'] is False
 row=next(r for r in tree['tree'] if r['path']==name)
 assert row['type']=='tree'
 return row['sha']
assert child(e['root'],'research')==e['research']['sha']
assert child(e['research'],'checkpoints')==e['checkpoints']['sha']
assert child(e['checkpoints'],'ffba-left-tail-verified52')==e['archive']['sha']
assert child(e['root'],'.github')==e['github']['sha']
assert child(e['github'],'workflows')==e['workflows']['sha']
names=['accepted328-intake-controls-20261224','completion22-hosted-20261224','completion22-source-20261224','accepted222-artifact-inventory-preparation-20261224']
blobs={}
for name in names:
 t=e['subtrees'][name]
 assert t['sha']==child(e['archive'],name) and t['truncated'] is False
 for r in t['tree']:
  if r['type']=='blob':blobs[(PREFIX/name/r['path']).as_posix()]=r
wfpath='.github/workflows/ffba-completion22.yml'
wfrow=next(r for r in e['workflows']['tree'] if r['path']=='ffba-completion22.yml')
assert wfrow['type']=='blob';blobs[wfpath]=wfrow
assert len(blobs)==330
control=json.loads((PACKET/'control_manifest.json').read_bytes())
pinned_rows=control['files'];pinned_names={r['path'] for r in pinned_rows}
assert len(pinned_rows)==len(pinned_names)==322
actual=[]
for path,r in sorted(blobs.items()):
 data=(ROOT/path).read_bytes()
 assert blob(data)==r['sha'] and len(data)==r['size'] and r['mode']=='100644',path
 actual.append({'path':path,'sha256':sha(data),'bytes':len(data),'git_blob_sha':r['sha'],'mode':r['mode'],'pinned_input':path in pinned_names})
by_path={r['path']:r for r in actual}
for r in pinned_rows:assert (r['sha256'],r['bytes'])==(by_path[r['path']]['sha256'],by_path[r['path']]['bytes'])
expected_changes={str(PREFIX/names[1]/r['path']) for r in e['subtrees'][names[1]]['tree'] if r['type']=='blob'}|{wfpath}
assert {r['filename'] for r in e['candidate_file_summary']}==expected_changes and len(expected_changes)==14
binding=json.loads((PACKET/'source_tree_binding.json').read_bytes())
assert source_commit['sha']==binding['source_commit']==e['candidate']['parents'][0]['sha']
assert source_commit['tree']['sha']==binding['actual_tree']=='b0b9d0e3d499530e706b653d61688ffde7f086fa'
assert [r['sha'] for r in source_commit['parents']]==binding['parents']==['be75ba02ab79a5a11561a4ddd4b4fd657f607fe9']
assert binding['source_subtree']==e['subtrees'][names[2]]['sha']
source_names={r['path'] for r in binding['actual_tree_file_readbacks']}
assert len(source_names)==121
assert source_names=={p for p in blobs if p.startswith(str(PREFIX/names[2])+'/')}
for r in binding['actual_tree_file_readbacks']:
 observed=by_path[r['path']]
 assert (r['source_sha256'],r['utf8_bytes'],r['git_blob_sha'])==(observed['sha256'],observed['bytes'],observed['git_blob_sha']) and r['exact'] is True
assert sum(by_path[p]['bytes'] for p in source_names)==1079639
tree_report={'schema':'p196-completion22-independent-current-tree-binding/v1','status':'PASS_CURRENT_IMMUTABLE_TREE_AND_NATIVE_BYTES',
 'candidate_commit':e['candidate']['sha'],'actual_tree':e['root']['sha'],'sole_parent':source_commit['sha'],
 'source_tree':source_commit['tree']['sha'],'pinned_inputs':322,'all_actual_files_bound':330,'source_files':121,'intake_files':194,
 'actual_control_files_including_workflow':14,'downloader_files':1,'branch_updated':False,'actual_files':actual,
 'source_tree_scope_basis':'Actual candidate tree traversal, actual source commit parent/tree, identical source subtree and candidate change-list restricted to fourteen control files.',
 'proof_calls':0,'artifact_downloads':0,'prepare_calls':0,'read_intake_calls':0}
save('actual_tree_binding.json',tree_report)
# The initial metadata failure and its narrow correction remain original evidence.
history=PACKET/'preflight_history'
initial=json.loads((history/'initial_missing_review_field/candidate_files.json').read_bytes())
failure=json.loads((history/'initial_missing_review_field/local_static_validation.json').read_bytes())
extension=json.loads((history/'review_metadata_extension.json').read_bytes())
old_review=(INTAKE/'independent_review.json').read_bytes()
assert sha(old_review)=='4f1b8656d16e7d2ac92cc1c72734aae20311f70b2c344729b1d5bd76cb14e035'
review_path=str(PREFIX/names[1]/'intake_independent_review.json')
assert initial[review_path].encode()==old_review and len(initial)==9
extended=json.loads((PACKET/'intake_independent_review.json').read_bytes())
stripped=copy.deepcopy(extended)
for key in ['original_evidence','original_review_sha256','metadata_extension']:stripped.pop(key)
stripped['pins'].pop('config_sha256')
assert stripped==json.loads(old_review)
assert extended['pins']['config_sha256']==extended['pins']['cohort_binding_sha256']
origin=json.loads((INTAKE/'completion21_original_bindings.json').read_bytes())
config=json.loads((INTAKE/'cohort_binding.json').read_bytes())
core=json.loads((INTAKE/'accepted328_core.json').read_bytes())
for key,oldkey in [('run','run'),('job','job'),('artifact_id','artifact_id'),('artifact_bytes','artifact_bytes'),('artifact_sha256','artifact_sha256'),('gate_sha256','gate_sha256')]:
 assert extended['original_evidence'][key]==origin[oldkey]
assert extended['original_evidence']['gate_sha256']==core['original_gate_receipt_sha256']
assert core['whole_original_gate_passed'] is False and core['individual_passes']==7 and core['individual_endpoint_audits']==13
assert extended['pins']['config_sha256']==sha((INTAKE/'cohort_binding.json').read_bytes())
assert failure['status']=='FAILED_NOT_ACCEPTED' and failure['error_class']=='KeyError' and failure['error']=="'original_evidence'"
assert extension['fields_added']==['original_evidence','pins.config_sha256','original_review_sha256','metadata_extension']
assert extension['gate_targets_unchanged'] and extension['read_plan_unchanged'] and extension['main_unchanged']
initial_runner=initial[str(PREFIX/names[1]/'completion22_runner.py')]
current_runner=(PACKET/'completion22_runner.py').read_text()
assert initial_runner.replace(sha(old_review),sha((PACKET/'intake_independent_review.json').read_bytes()))==current_runner
old_funcs={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(initial_runner).body if isinstance(n,ast.FunctionDef)}
new_funcs={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(current_runner).body if isinstance(n,ast.FunctionDef)}
assert old_funcs==new_funcs
native=json.loads((PACKET/'root_native_execution_context.json').read_bytes())
assert native['actual_execution']=='LOCAL_PYTHON_STATIC_VALIDATION' and native['hosted_validation_executed'] is False
assert native['initial_failure_sha256']==sha((history/'initial_missing_review_field/local_static_validation.json').read_bytes())
assert native['initial_candidate_sha256']==sha((history/'initial_missing_review_field/candidate_files.json').read_bytes())
assert native['raw_validator_report_sha256']==sha((PACKET/'root_native_data_validation.json').read_bytes())
save('metadata_extension_review.json',{'schema':'p196-completion22-independent-review-extension/v1','status':'PASS_EXACT_ADDITIVE_IDENTITY_METADATA_ONLY',
 'original_review_sha256':sha(old_review),'extended_review_sha256':sha((PACKET/'intake_independent_review.json').read_bytes()),
 'original_nine_file_candidate_sha256':native['initial_candidate_sha256'],'actual_initial_failure_sha256':native['initial_failure_sha256'],
 'all_original_review_fields_unchanged':True,'all_runner_function_bodies_unchanged_from_initial':True,
 'gate_artifact_run_job_and_config_identity_match_original_intake_records':True,'root_local_context_distinguished_from_template_hosted_label':True,
 'proof_credit_added':False})
spec=importlib.util.spec_from_file_location('p196_completion22_peer_negative',PACKET/'completion22_runner.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
m.prepare=m.read_plan=m.gate_targets=prohibited
m.intake_adapter.prepare=m.intake_adapter.read_intake=prohibited
for obj in [m.helpers,m.original,m.intake_adapter.base321]:
 for name in ['restore','prepare','read_plan','gate_targets','read_intake','main','run_process']:
  if hasattr(obj,name):setattr(obj,name,prohibited)
manifest=json.loads((SOURCE/'manifest.json').read_bytes());registry=json.loads((SOURCE/'registry.json').read_bytes())
accepted=core['pairs'];assert m.target_rows(manifest,registry,accepted)==manifest['targets']
assert m.LIMITS=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200}
parser=m.load_python(INTAKE/m.intake_adapter.PARSER_RELATIVE,m.PARSER_SHA,'p196_completion22_peer_parser')
fixture_results=[]
def expect_rejected(name,mutate=None,custom=None):
 t,r,a=copy.deepcopy(manifest),copy.deepcopy(registry),copy.deepcopy(accepted)
 if mutate:mutate(t,r,a)
 try:
  if custom:custom()
  else:m.target_rows(t,r,a)
 except (ValueError,AssertionError,KeyError) as ex:
  fixture_results.append({'name':name,'status':'REJECTED_AS_REQUIRED','exception':type(ex).__name__,'message':str(ex)})
 else:raise AssertionError('Negative fixture unexpectedly accepted: '+name)
def change_row(key,value):return lambda t,r,a:t['targets'][0].__setitem__(key,value)
expect_rejected('source_hash_change',change_row('source_sha256','0'*64))
expect_rejected('source_byte_count_change',change_row('source_utf8_bytes',manifest['targets'][0]['source_utf8_bytes']+1))
expect_rejected('endpoint_change',lambda t,r,a:t['targets'][0]['endpoints'].__setitem__(0,'UniformCapLeftTailDynamics.Unreviewed'))
expect_rejected('source_import_removed',lambda t,r,a:t['targets'][0]['imports'].pop())
expect_rejected('forward_target_import',lambda t,r,a:t['targets'][0]['imports'].append(t['targets'][-1]['module']))
expect_rejected('extra_unreviewed_provenance',lambda t,r,a:t['targets'][0]['provenance'].__setitem__('unreviewed_extension',True))
expect_rejected('original_failure_receipt_changed',lambda t,r,a:t['targets'][0]['provenance'].__setitem__('actual_builder_receipt_sha256','0'*64))
expect_rejected('source_path_traversal',change_row('source_path','../unreviewed.lean'))
expect_rejected('output_source_path_alias',change_row('target_source_path','P196/Other.lean'))
expect_rejected('invalid_module_name',change_row('module','P196.Invalid/Module'))
def duplicate(t,r,a):t['targets'][1]['module']=t['targets'][0]['module']
expect_rejected('duplicate_new_module',duplicate)
def reorder(t,r,a):t['targets'][0],t['targets'][-1]=t['targets'][-1],t['targets'][0]
expect_rejected('new_dependency_order_change',reorder)
def select_accepted(t,r,a):
 t['targets'][0]['module']=a[0]['module'];t['targets'][0]['target_source_path']=a[0]['module'].replace('.','/')+'.lean'
 t['targets'][0]['source_path']='source_text/'+t['targets'][0]['target_source_path']+'.txt'
expect_rejected('accepted_module_selected_as_new',select_accepted)
expect_rejected('accepted_direct_object_pin_change',lambda t,r,a:t['accepted_direct_dependencies'][0].__setitem__('object_sha256','0'*64))
def acceptedpin(t,r,a):next(x for x in a if x['module']==t['accepted_direct_dependencies'][0]['module'])['source_sha256']='0'*64
expect_rejected('accepted_core_direct_source_pin_change',acceptedpin)
expect_rejected('accepted_core_duplicate_module',lambda t,r,a:a.__setitem__(1,copy.deepcopy(a[0])))
expect_rejected('new_count_change',lambda t,r,a:t.__setitem__('new_module_count',26))
expect_rejected('old_whole_gate_promoted',lambda t,r,a:t['accepted_context']['completion21'].__setitem__('whole_original_gate_passed',True))
expect_rejected('scope_promoted_to_return_witness',lambda t,r,a:t['scope'].__setitem__('scalar_counterexample_endpoint_is_not_a_return_witness',False))
expect_rejected('word_algebra_promoted_to_return_witness',lambda t,r,a:t['scope'].__setitem__('word_algebra_only_endpoint_is_not_a_return_witness',False))
expect_rejected('unselected_prefix_follow_on_added',lambda t,r,a:t['scope'].__setitem__('ten_ten_whole_prefix_follow_on_selected',True))
expect_rejected('registry_extra_group',lambda t,r,a:r.__setitem__('Unreviewed',{}))
expect_rejected('registry_module_order_change',lambda t,r,a:r['Completion22']['modules'].reverse())
expect_rejected('registry_duplicate_endpoint',lambda t,r,a:r['Completion22']['endpoints'].__setitem__(1,r['Completion22']['endpoints'][0]))
expect_rejected('registry_endpoint_owner_change',lambda t,r,a:r['Completion22']['endpoint_modules'].__setitem__(r['Completion22']['endpoints'][0],t['targets'][-1]['module']))
raw=(SOURCE/manifest['targets'][0]['source_path']).read_bytes()
expect_rejected('actual_undeclared_source_import',custom=lambda:m.validate_imports(parser,b'import P196.Undeclared\n'+raw,manifest['targets'][0]['imports'],new=True))
expect_rejected('actual_banned_source_token',custom=lambda:m.validate_imports(parser,raw+b'\ntheorem rejected_fixture : True := by sorry\n',manifest['targets'][0]['imports'],new=True))
tampered=OUT/'fixture_tampered_source.lean.txt';tampered.write_bytes(raw+b'\n')
expect_rejected('hash_mismatched_source_file',custom=lambda:m.pinned(tampered,manifest['targets'][0]['source_sha256']))
def injected_review(pathname,mutator):
 original_pin=m.pinned
 value=json.loads((PACKET/pathname).read_bytes());mutator(value)
 def fixture_pin(path,pin):
  if pathlib.Path(path)==PACKET/pathname:return json.dumps(value).encode()
  return original_pin(path,pin)
 m.pinned=fixture_pin
 try:return m.reviews()
 finally:m.pinned=original_pin
expect_rejected('semantic_review_prior_gate_mismatch',custom=lambda:injected_review('intake_independent_review.json',lambda d:d['original_evidence'].__setitem__('gate_sha256','0'*64)))
expect_rejected('semantic_review_config_alias_mismatch',custom=lambda:injected_review('intake_independent_review.json',lambda d:d['pins'].__setitem__('config_sha256','0'*64)))
expect_rejected('semantic_review_missing_original_evidence',custom=lambda:injected_review('intake_independent_review.json',lambda d:d.pop('original_evidence')))
expect_rejected('semantic_source_tree_parent_mismatch',custom=lambda:injected_review('source_tree_binding.json',lambda d:d.__setitem__('parents',['0'*40])))
expect_rejected('semantic_source_tree_proof_credit_promoted',custom=lambda:injected_review('source_tree_binding.json',lambda d:d.__setitem__('all_new_proof_checks','PASSED')))
baseline=(PACKET/'baseline_completion13_runner.py').read_bytes();current=(PACKET/'completion22_runner.py').read_bytes()
old={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(baseline).body if isinstance(n,ast.FunctionDef)}
new={n.name:ast.dump(n,include_attributes=False) for n in ast.parse(current).body if isinstance(n,ast.FunctionDef)}
same=['gate_targets','read_plan','main'];assert set(old)==set(new) and all(old[k]==new[k] for k in same)
plan=m.plan_binding(pathlib.Path('/tmp/p196_completion22_peer_plan_not_created'))
assert plan['accepted_source_compilations']==plan['accepted_object_replays']==0 and plan['accepted_to_restore']==[]
assert plan['core328_sha256']==sha((INTAKE/'accepted328_core.json').read_bytes())
assert not pathlib.Path('/tmp/p196_completion22_peer_plan_not_created').exists() and not blocked_calls
report={'schema':'p196-completion22-independent-negative-fixtures/v1','status':'PASS_DATA_ONLY',
 'native_execution_kind':'LOCAL_EXEC_COMMAND_PYTHON_DATA_VALIDATION','candidate_commit':e['candidate']['sha'],'controller_sha256':sha(current),
 'positive_control':{'accepted_pairs':328,'new_modules':25,'endpoint_audits':57},'negative_fixtures':fixture_results,'negative_fixture_count':len(fixture_results),
 'gate_read_plan_main_ast_identical':{k:sha(new[k].encode()) for k in same},
 'file_mutation_scope':'Only a deliberately labelled .lean.txt hash fixture in the review directory; frozen330 inputs unchanged',
 'semantic_review_fixture_method':'In-memory pinned-reader injection tests existing field guards; normal positive controls retain original byte pins.',
 'process_network_intake_and_gate_calls_blocked':True,'blocked_call_attempts':len(blocked_calls),'proof_compiler_calls':0,'official_checker_calls':0,
 'artifact_downloads':0,'prepare_calls':0,'read_intake_calls':0,'numeric_or_cap_queries':0,'accepted_object_reads_or_writes':0,
 'plan_directory_created':False,'p196_decided':False}
save('negative_fixtures.json',report)
for row in actual:
 data=(ROOT/row['path']).read_bytes();assert sha(data)==row['sha256'] and len(data)==row['bytes']
save('postflight.json',{'status':'PASS_ALL330_FROZEN_INPUTS_UNCHANGED','actual_files':330,'pinned_inputs':322,
 'actual_tree_binding_sha256':sha((OUT/'actual_tree_binding.json').read_bytes()),'proof_calls':0,'artifact_or_object_access':False})
print(json.dumps({'status':'PASS_DATA_ONLY_AND_ACTUAL_TREE_BOUND','actual_files':330,'pinned_inputs':322,
 'negative_fixtures':len(fixture_results),'blocked_call_attempts':len(blocked_calls),'report_directory':str(OUT),'proof_calls':0}))
