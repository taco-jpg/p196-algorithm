from pathlib import Path
import hashlib,json
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root104-three-seven-seven-nine-native-v1')
P=Path('/workspace/library-files/p196-3779-failed-evidence-5c8c105226cc')
A=W/'stage/attempts/BThreeSevenSevenNineReturn/attempt01'
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks=[]
def need(name,condition):
 checks.append({'name':name,'passed':bool(condition)});assert condition,name
O=json.loads((A/'outcome.json').read_text());act=json.loads((A/'strict-build.json').read_text());M=json.loads((W/'controls/manifest.json').read_text())
need('failed_preserved_status',O['status']=='FAILED_PRESERVED')
need('single_actual_failed_strict_action',len(O['actions'])==1 and act==O['actions'][0] and act['name']=='strict-build' and act['status']=='failed' and act['exit_code']==1)
need('original_resource_limits',act['cpu_limit_seconds']==1200 and act['wall_limit_seconds']==1200 and act['address_space_limit_bytes']==8589934592 and act['LEAN_NUM_THREADS']=='1' and act['cpu_affinity']==[7])
need('no_timeout',act['wall_timeout'] is False)
need('original_source',O['source']['git_blob']=='b53bf3621170f83132664d9710dba9513757270a')
need('original_audit',O['audit']['git_blob']=='278fc2fb8a1275c72ee14a1fe36e03844dd8db3d')
need('original_manifest',O['control_manifest']['git_blob']=='ec1337355009a01fc238a8f7447778ba7d79c291')
for name in ('source','audit','contract','input_closure','control_manifest','runner','runtime_readiness','restoration'):
 r=O[name];need('outcome_record_'+name,pin(Path(r['path']).read_bytes())=={k:r[k] for k in ('bytes','sha256','git_blob')})
for r in M['files']:
 need('frozen_'+r['relative_path'],pin((W/r['relative_path']).read_bytes())=={k:r[k] for k in ('bytes','sha256','git_blob')})
need('frozen149',len(M['files'])==149)
need('selected_source_copy_literal',(A/'selected_source.lean').read_bytes()==Path(O['source']['path']).read_bytes())
need('selected_audit_copy_literal',(A/'selected_audit.lean').read_bytes()==Path(O['audit']['path']).read_bytes())
log=(A/'strict-build.log').read_bytes()
need('exact_measured_log',hashlib.sha256(log).hexdigest()==act['log_sha256']=='12c857b5ab7d1b425855af4d454bd3b72c84651326309d79b10938252bb08607')
need('sole_reported_omega_error',log.decode().count(': error:')==1 and ':28:2: error: omega could not prove the goal:' in log.decode())
need('diagnostic_sorry_not_accepted',b'sorryAx' in log)
need('no_accepted_registry',not (W/'stage/accepted.json').exists())
need('no_completion_record',not (W/'stage/completion.json').exists())
need('no_new_target_object',not (W/'stage/lib/P196/Direct196Overflow/BThreeSevenSevenNineReturn.olean').exists())
need('no_provider_native_action',O['accepted_dependency_compilation'] is False and O['accepted_dependency_replay'] is False and O['old_intake_actions']==0)
P.mkdir(parents=True,exist_ok=True);files=[]
for name in ('outcome.json','strict-build.json','strict-build.log','selected_source.lean','selected_audit.lean'):
 b=(A/name).read_bytes();dst=P/'raw'/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(b);files.append({'relative_path':'raw/'+name,'original_path':str(A/name),**pin(b)})
report={'schema':'p196.3779.failed-original-native-capture.v1','module':O['module'],'status':'FAILED_PRESERVED','original_context':str(W),'original_attempt':str(A),'root_session':91260,'control_capsule':'e02a0cdbac680f52c45cd302d70a6824fc8e2bb1','control_publication_receipt':'e999eab826c49b7faf57cbc85eba4a81e5c28ee5','source':O['source'],'audit':O['audit'],'manifest':O['control_manifest'],'raw_files':files,'passed_checks':len(checks),'failed_checks':0,'checks':checks,'measured_actions':O['actions'],'unattempted_gates':['kernel-replay','imported-axiom-audit','full-type-audit'],'accepted':False,'accepted_target_object_exists':False,'accepted_registry_exists':False,'completion_exists':False,'diagnostic_sorryAx':True,'qualification':'One actual strict-build failure is retained exactly. The sole reported proof error is selected_nine_scalar at line28. Downstream sorryAx diagnostics do not confer acceptance. No later gate or target object was produced. The full frozen preparation is independently preserved by its control capsule.','native_actions_by_capture':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0,'refs_changed':False}
(P/'capture_record.json').write_text(json.dumps(report,indent=2)+'\n')
payloads=[{'relative_path':str(f.relative_to(P)),**pin(f.read_bytes())} for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ('path_map.json','publication_receipt.json','publication_progress.json','capture_pin.json')]
record={'schema':'p196.3779.failed-original-native-packet.v1','repository':'taco-jpg/p196-algorithm','status':'FAILED_PRESERVED','control_capsule':'e02a0cdbac680f52c45cd302d70a6824fc8e2bb1','local_root':str(P),'payloads':payloads,'payload_count':len(payloads),'accepted':False,'actual_failed_actions':1,'unattempted_actions':3,'accepted_objects':0,'native_actions_by_publisher':0,'provider_replays':0,'refs_changed':False}
(P/'path_map.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'map':pin((P/'path_map.json').read_bytes()),'capture':pin((P/'capture_record.json').read_bytes()),'payloads':len(payloads),'checks':len(checks),'raw_files':files}))
