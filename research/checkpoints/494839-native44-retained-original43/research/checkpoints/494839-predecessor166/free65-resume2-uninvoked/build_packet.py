from pathlib import Path
import json,hashlib
R=Path('/workspace/scratch/494839441414/root_third65_resume2_preparation');B=R.parent;OUT=B/'root_third65_resume2_execution'
def pin(p):
 b=p.read_bytes();return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def load(p):return json.loads(p.read_bytes())
def emit(n,v):
 with (R/n).open('x') as f:f.write(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
 return pin(R/n)
assert not OUT.exists()
a=load(R/'AUTHOR_COMPARISON.json');binding=load(R/'DRIVER_BINDINGS.json');boundary=load(R/'BOUNDARY.json')
manifest={'schema':'p196-third65-two-history-control-manifest-v1','status':'FROZEN_NOT_INVOKED_INDEPENDENT_CONTROL_REVIEW_PENDING',
 'unchanged_query_source':binding['source_pin'],'query_function':'resumeThirdColumnTo65',
 'boundary':pin(R/'BOUNDARY.json'),'worker':pin(R/'driver/run_terminal_once.cjs'),'monitor':pin(R/'monitor_once.py'),'bindings':pin(R/'DRIVER_BINDINGS.json'),
 'whole_inverses':{n:pin(R/n) for n in ['WORKER_INVERSE.json','MONITOR_INVERSE.json','BOUNDARY_INVERSE.json','BINDINGS_INVERSE.json']},
 'author_comparison':pin(R/'AUTHOR_COMPARISON.json'),'preflight':pin(R/'FULL_BOUND_CONTROL_PREFLIGHT.json'),
 'closed_generic_source_peer':'0de40df3116901aa017c667fd0e6263d080c616e','closed_predecessor_control_peer':'38302357a171d5af9d6abf96c56be250fe7f3a60',
 'ordered_data_peers':['27c0936a5979e77c4717038219c0968b0a6b3d50','0ff2434603d6462452aa99da76d68798349cfef6'],
 'ordered_history_blobs':['7f275b56bce121575fee68fd4eae132a4c31adff','061c5dca32edc34191e9848e68603483577b20c1'],
 'original_ten_inputs_unchanged':True,'raw_input_count':12,'function_call_mapping':boundary['call_mapping'],
 'scope':boundary['scope'],'cumulative_reused_states':{'future':1458777,'forced':827443},
 'limits':binding['limits'],'algorithm_limits':binding['algorithm_limits'],
 'delta_scope':{'worker_regions':7,'monitor_regions':2,'boundary_fields':21,'binding_fields':11,'monitor_function_bodies_unchanged':8,'worker_helpers_unchanged':4,'mathematical_source_byte_changes':0},
 'preflight_checks':78,'syntax_only_worker_parse':True,'monitor_AST_only':True,'query_source_identity_reused_without_evaluation':True,
 'original_histories_immutable':True,'history_host_qualifications':boundary['ordered_history_host_qualifications'],
 'preparation_directory':str(R),'exclusive_future_output_directory':str(OUT),'output_directory_exists_at_preparation_close':False,
 'query_invocations':0,'monitor_invocations':0,'worker_body_invocations':0,'native_invocations':0,
 'review_requirement':'Author checks are not an independent control review. Root will inspect the complete boundary and controls, bind its real immutable driver-review pin, and own at most one future call.'}
mp=emit('MANIFEST.json',manifest)
files=[]
for p in sorted(R.rglob('*')):
 if p.is_file() and p.name not in ('FILE_INDEX.json','HANDOFF.json'):
  files.append({'path':p.relative_to(R).as_posix(),'pin':pin(p),'qualification':'EXACT_CONTROL_TEXT_OR_UNCHANGED_PREDECESSOR'})
refpaths=[
 ('reference/source_peer.json',B/'frontier_third65_resume_source_review/REVIEW.json'),
 ('reference/first_control_peer.json',B/'frontier_third65_resume_control_review/REVIEW.json'),
 ('reference/resume0_data_peer.json',B/'frontier_third65_partial_data_review/REVIEW.json'),
 ('reference/resume1_data_peer.json',B/'frontier_third65_resume_data_review/REVIEW.json'),
 ('reference/resume0_original_index.json',B/'frontier_third65_partial_data_review/ORIGINAL_CUSTODY_INDEX.json'),
 ('reference/resume0_original_transport.json',B/'frontier_third65_partial_data_review/ORIGINAL_TRANSPORT.json'),
 ('reference/resume1_original_index.json',B/'frontier_third65_resume_data_review/ORIGINAL_CUSTODY_INDEX.json'),
 ('reference/resume1_original_transport.json',B/'frontier_third65_resume_data_review/ORIGINAL_TRANSPORT.json')]
for name,p in refpaths:files.append({'path':name,'pin':pin(p),'qualification':'CLOSED_PRIOR_REVIEW_OR_ORIGINAL_CUSTODY_REUSED'})
for row in binding['inputs']:files.append({'path':'inputs/'+row['argument']+'.json','pin':row['pin'],'json_field':row['json_field'],'qualification':'ORIGINAL_INPUT_EXACT_LOCAL_HASH_VERIFIED_PRIOR_REMOTE_CUSTODY'})
assert len({r['path'] for r in files})==len(files)
ip=emit('FILE_INDEX.json',{'schema':'p196-third65-two-history-control-file-index-v1','manifest':mp,'file_count':len(files),'files':files,'query_invocations':0,'original_histories_immutable':True})
h={'schema':'p196-third65-two-history-control-handoff-v1','status':'READY_FOR_ROOT_INDEPENDENT_REVIEW_NOT_INVOKED',
 'manifest':mp,'file_index':ip,'file_count':len(files),'controls':manifest['delta_scope'],
 'current_worker':manifest['worker'],'current_monitor':manifest['monitor'],'current_boundary':manifest['boundary'],'current_bindings':manifest['bindings'],
 'whole_inverses':manifest['whole_inverses'],'author_comparison':manifest['author_comparison'],'preflight':manifest['preflight'],
 'unchanged_source':binding['source_pin'],'ordered_histories':manifest['ordered_history_blobs'],
 'scope':boundary['scope'],'cumulative_reused_states':manifest['cumulative_reused_states'],'limits':binding['limits'],'algorithm_limits':binding['algorithm_limits'],
 'history_qualifications_preserved':True,'preparation_path':str(R),'future_exclusive_output_path':str(OUT),
 'required_before_invocation':'Root independent full boundary/control review; real review Git blob supplied through --driver-review. No placeholder value is accepted by the monitor.',
 'query_invocations':0,'monitor_invocations':0,'worker_body_invocations':0,'native_invocations':0,'new_output_directory_created':False}
hp=emit('HANDOFF.json',h)
print(json.dumps({'manifest':mp,'index':ip,'handoff':hp,'paths':len(files),'output_exists':OUT.exists()}))
