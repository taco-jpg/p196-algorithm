from pathlib import Path
from decimal import Decimal
import ast,hashlib,json,re
root=Path(__file__).resolve().parent
checks=[]
def ck(name,ok):checks.append({'name':name,'pass':bool(ok)})
def read(p):return (root/p).read_text()
def obj(p):return json.loads(read(p))
def fp(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def members(s):
 dec=json.JSONDecoder();p=0
 def ws(i):
  while i<len(s) and s[i].isspace():i+=1
  return i
 p=ws(p);assert s[p]=='{';p=ws(p+1);out={}
 while s[p]!='}':
  key,p=dec.raw_decode(s,p);p=ws(p);assert s[p]==':';start=ws(p+1);value,end=dec.raw_decode(s,start)
  assert key not in out;out[key]={'value':value,'start':start,'end':end,'raw':s[start:end]}
  p=ws(end)
  if s[p]=='}':break
  assert s[p]==',';p=ws(p+1)
 return out
def array_parts(s):
 dec=json.JSONDecoder();p=1;out=[]
 while p<len(s):
  while s[p].isspace():p+=1
  if s[p]==']':break
  value,end=dec.raw_decode(s,p);out.append((value,s[p:end]));p=end
  while s[p].isspace():p+=1
  if s[p]==']':break
  assert s[p]==',';p+=1
 return out
baseline=read('baseline/verify_three_stages.py');runner=read('verify_three_stages.py');delta=obj('RUNNER_EXACT_DELTA.json')
ck('Exact runner baseline',fp(baseline)==delta['baseline']['binding'])
ck('Exact current runner',fp(runner)==delta['current'])
x=baseline
for i,op in enumerate(delta['operations']):
 ck('Forward unique operation '+str(i),x.count(op['before'])==1);x=x.replace(op['before'],op['after'],1)
ck('Complete four-operation forward',x==runner and len(delta['operations'])==4)
x=runner
for i,op in reversed(list(enumerate(delta['operations']))):
 ck('Inverse unique operation '+str(i),x.count(op['after'])==1);x=x.replace(op['after'],op['before'],1)
ck('Complete four-operation inverse',x==baseline)
engine=runner[runner.index('current_charge=Decimal(0)'):]
ck('Entire successful stage engine exact',engine==baseline[baseline.index('current_charge=Decimal(0)'):] and fp(engine)==delta['engine_binding'])
tree=ast.parse(runner);ck('Current runner syntax',isinstance(tree,ast.Module))
ck('No alternate checker flags',"[str(checker),name],[]" in runner)
ck('Three exact stage kinds',all(s in runner for s in ["name,'compile'","name,'official_replay'","name,'literal_audit'"]))
ck('Current limits and CPU isolation',all(s in runner for s in ["wall=Decimal(120)","resource.setrlimit(resource.RLIMIT_CPU,(60,60))","os.sched_setaffinity(0,{3})","'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'"]))
ck('First failure stops sequence',"if code!=0 or timed_out:" in engine and "break" in engine)
ck('Durable exception cleanup retained',"except BaseException as exc:" in engine and "os.killpg(process.pid,signal.SIGKILL)" in engine and "'WRAPPER_FAILED'" in engine)
inp=obj('INPUT_BINDINGS.json');old=obj('reference/Accepted126/INPUT_BINDINGS.json');selection=obj('ACCEPTED_OBJECT_SELECTION.json')
ck('Exact accepted baseline authority',selection['baseline_binding']==fp(read('reference/Accepted126/INPUT_BINDINGS.json')))
ck('Forty-one selected objects',len(inp['objects'])==len(selection['operations'])==41)
ck('Selected byte count',sum(x['binding']['bytes'] for x in inp['objects'])==selection['object_bytes']==84101048)
old_raw=members(read('reference/Accepted126/INPUT_BINDINGS.json'))['objects']['raw'];cur_raw=members(read('INPUT_BINDINGS.json'))['objects']['raw']
old_records={value['module']:(value,raw) for value,raw in array_parts(old_raw)}
cur_records=array_parts(cur_raw)
ck('No duplicate selected modules',len({x['module'] for x in inp['objects']})==41)
for (cur,raw),op in zip(cur_records,selection['operations']):
 mod=cur['module'];prev,prev_raw=old_records[mod];cm=members(raw);pm=members(prev_raw)
 restored=raw[:cm['path']['start']]+pm['path']['raw']+raw[cm['path']['end']:]
 ck('Exact raw path-only inverse '+mod,restored==prev_raw and fp(raw)==op['after_record'] and fp(prev_raw)==op['before_record'])
 ck('Current path and permission '+mod,cur['path']==op['after'] and prev['path']==op['before'] and cur['path']==str(root/'objects'/(mod.replace('.','/')+'.olean')) and cur['permissions']==prev['permissions'])
 ck('Accepted object identity '+mod,cur['binding']==prev['binding'])
runtime=members(read('INPUT_BINDINGS.json'))['runtime_and_standard']['raw']
runtime_base=members(read('reference/RuntimeBaseline/INPUT_BINDINGS.json'))['runtime_and_standard']['raw']
ck('Complete raw hosted runtime map exact',runtime==runtime_base)
ck('Runtime declaration counts',len(inp['runtime_and_standard'])==1476 and sum(x['kind']=='runtime' for x in inp['runtime_and_standard'])==5)
closure=obj('reference/Closure/FINAL_DEPENDENCY_INTAKE.json');peer=obj('ROOT_CLOSURE_REVIEW.json');peer_binding=obj('ROOT_CLOSURE_REVIEW_BINDING.json')
ck('Existing complete closure manifest exact',selection['closure_binding']==fp(read('reference/Closure/FINAL_DEPENDENCY_INTAKE.json'))==peer['manifest_binding'])
ck('Complete retained body bundle exact',selection['complete_saved_body_binding']==fp(read('reference/Closure/FINAL_COMPLETE_BODY_INPUT.json')))
ck('Closure module set and unresolved fields',set(closure['closed_project_modules'])=={x['module'] for x in inp['objects']} and not closure['unresolved'] and not closure['unresolved_edges'] and not closure['actual_companion_modules_in_closure'])
ck('Independent Root closure authority exact',peer_binding['review_binding']==fp(read('ROOT_CLOSURE_REVIEW.json')) and peer_binding['readback_binding']==fp(read('reference/ClosurePeer/SOURCE_READBACK.json')))
ck('Root completed scope reused without rerun',peer['status']=='PASS_CURRENT_GENERIC41_SOURCE_IMPORT_CLOSURE' and peer['current_passed']+peer['inherited_prefix_passed']==210 and peer['native_runs']==peer['source_changes']==peer['accepted_stage_replays']==0)
ck('Independent closure main in exact readback',obj('reference/ClosurePeer/SOURCE_READBACK.json')['files']['ROOT_CLOSURE_REVIEW.json']==fp(read('ROOT_CLOSURE_REVIEW.json')))
ck('Generic import only',inp['module']=='EightSeventeenFourteenInterior' and inp['explicit_imports']==['EightSeventeenFourteenMatchedReturn'] and inp['component_order']==['EightSeventeenFourteenInterior'])
ck('Target and actual companion excluded',not any(x['module'] in {'EightSeventeenFourteenInterior','SeventeenOneU26OneFourteenInterior','SeventeenOneU26OneFourteenMatchedReturn'} for x in inp['objects']))
source=read('source/EightSeventeenFourteenInterior.lean');audit=read('source/EightSeventeenFourteenInteriorAudit.lean')
ck('Whole source and audit exact',fp(source)==inp['sources']['source']['binding'] and fp(audit)==inp['sources']['audit']['binding'])
ck('Source and literal audit imports exact',re.findall(r'^import\s+(\S+)\s*$',source,re.M)==inp['explicit_imports'] and re.findall(r'^import\s+(\S+)\s*$',audit,re.M)==[inp['module']])
interfaces=obj('GENERIC_INTERFACES.json');types=obj('reference/Source/PUBLIC_TYPES.json')
ck('Three generic full interfaces selected exactly',interfaces['interfaces']==types['interfaces'][:3] and [x['arity'] for x in interfaces['interfaces']]==[7,25,31])
for interface in interfaces['interfaces']:
 ck('Complete source and literal header '+interface['name'],interface['complete_source_header'] in source and interface['complete_literal_header'] in audit)
names=[x['name'] for x in interfaces['interfaces']]
ck('All three source queries retained',re.findall(r'^#print axioms (\S+)\s*$',source,re.M)==names)
ck('All three literal queries retained',re.findall(r'^#print axioms (\S+)\s*$',audit,re.M)==['literal_'+x for x in names])
source_peer=obj('SOURCE_REVIEW.json');source_binding=obj('SOURCE_REVIEW_BINDING.json')
ck('Source peer exact immutable binding',source_binding['review_binding']==fp(read('SOURCE_REVIEW.json')) and source_binding['readback_binding']==fp(read('reference/Peer/SOURCE_READBACK.json')))
ck('Source root commit readback agree',source_peer['source']['commit']==inp['source_commit']=='836ce2da35ebc88122910534d07ffbf16e58f54d' and source_peer['source']['root']==inp['source_root']=='research/checkpoints/f86-phase-b-fourteen-interior-source178' and source_peer['readback']['commit']==inp['source_readback']=='72fef70f248326d9ee786addb90eaf255a62f8f4')
ck('Genuine source peer reused',source_peer['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_PENDING' and source_peer['public_arities']==[7,25,31,50] and source_peer['native_runs']==source_peer['old_suite_runs']==0)
mat=obj('PHYSICAL_MATERIALIZATION.json')
ck('Completed fresh physical mapping',mat['status']=='PASS_COMPLETE_GENERIC41_PHYSICAL_MATERIALIZATION' and mat['object_count']==41 and mat['source_count']==2 and mat['native_cache_count']==5)
ck('Physical receipt binds exact input/runtime maps',mat['input_binding']==fp(read('INPUT_BINDINGS.json')) and mat['runtime_map_binding']==fp(read('reference/RuntimeBaseline/INPUT_BINDINGS.json')))
ck('Physical work did not rerun native or rebuild cache',mat['native_runs']==mat['accepted_stage_repeats']==mat['cache_copies']==0 and mat['cache_survival_verified_after_offline'])
ck('Every input has physical receipt',[(x['module'],x['binding'],x['owned_path']) for x in mat['objects']]==[(x['module'],x['binding'],x['path']) for x in inp['objects']])
cache=obj('CACHE_MANIFEST.json');profile=obj('ENVIRONMENT_PROFILE.json');mapping=obj('NATIVE_RUNTIME_MAP.json')
ck('Five-file existing hosting map exact',cache['native_file_count']==5 and cache['native_file_bytes']==308780128 and mapping['current']==profile['cache_native_records']==[x for x in inp['runtime_and_standard'] if x['kind']=='runtime'])
ck('1471 original standard objects retained',[x for x in inp['runtime_and_standard'] if x['kind']!='runtime']==[x for x in obj('baseline/INPUT_BINDINGS.json')['runtime_and_standard'] if x['kind']!='runtime'])
ck('Explicit original stdlib resolution',inp['search_path']=={'LEAN_PATH':str(root/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean','LD_LIBRARY_PATH':'/dev/shm/p196-root468-runtime184/lean4/lib/lean','PATH':'/dev/shm/p196-root468-runtime184/lean4/bin:/usr/bin:/bin','LEAN_SYSROOT':'/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4'})
history=obj('PRIOR_ATTEMPT_HISTORY.json');base_history=obj('reference/SharedColumn/PRIOR_ATTEMPT_HISTORY.json')
ck('Complete inherited column history exact',history['base_history_binding']==fp(read('reference/SharedColumn/PRIOR_ATTEMPT_HISTORY.json')) and base_history['prior_consumed_seconds']=='1628.4228385869926')
prior=Decimal(base_history['prior_consumed_seconds'])
for event in history['additional_closed_column_events']:
 saved=obj(event['report_file']);ck('Closed event exact '+str(event['session']),fp(read(event['report_file']))==event['report_binding'] and saved['status']!='RUNNING' and event['repeated'] is False)
 ck('Contiguous event charge '+str(event['session']),Decimal(saved['prior_consumed_seconds'])==prior and saved['current_charge_seconds']==event['current_charge_seconds'])
 prior+=Decimal(saved['current_charge_seconds']);ck('Exact event total '+str(event['session']),Decimal(saved['all_column50_seconds'])==prior)
ck('Current serialized column total',Decimal(history['prior_consumed_seconds'])==prior==Decimal('1673.6552456819926'))
ck('No allowance or ledger reset',history['cost_reset'] is False and history['new_component_prior_seconds']=='0' and history['accepted_parent_replays']==0 and history['separate_phase_b_seconds']=='191.541972642' and history['lower_history_included'] is False and history['original153_history_included'] is False)
authority=obj('PRELAUNCH_AUTHORITY.json');snapshot=obj('CURRENT_TASK_SNAPSHOT.json');pub=obj('PRELAUNCH_PUBLICATION.json')
ck('Current published task identity',snapshot['task']==obj('CURRENT_CLAIM.json')['task'] and snapshot['task']['agentNumber']==516 and snapshot['task']['fence']==7 and snapshot['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation')
ck('Disabled authority and process count',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
ck('Authority current input bindings',authority['task_snapshot_binding']==fp(read('CURRENT_TASK_SNAPSHOT.json')) and authority['column_ledger_binding']==fp(read('PRIOR_ATTEMPT_HISTORY.json')) and authority['prior_consumed_seconds']==history['prior_consumed_seconds'])
ck('Acyclic disabled publication',pub['commit'] is None and pub['approved_preparation_commit'] is None and authority['root_control_review_source'] is None)
ck('Activation consumption names external publication',"'prelaunch':publication['commit']" in runner and "authority['root_control_review_source']==publication['approved_preparation_commit']" in runner)
ck('Root current gate retained',obj('ROOT_CURRENT_CONTROL_REVIEW.json')['status']=='PENDING_ROOT_CURRENT_CONTROL_REVIEW' and "assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'" in runner)
ck('No target output or native activation',(not(root/'LEAN_VERIFICATION.json').exists()) and (not(root/'ACTIVATION_CONSUMED.json').exists()) and (not(root/'objects/EightSeventeenFourteenInterior.olean').exists()))
report={'schema':1,'status':'PASS_CURRENT_GENERIC41_DISABLED_PREPARATION' if all(x['pass'] for x in checks) else 'FAILED_CURRENT_GENERIC41_DISABLED_PREPARATION','checks':checks,'passed':sum(x['pass'] for x in checks),'failed':sum(not x['pass'] for x in checks),'candidate_invocations':0,'native_runs':0,'old_source_suite_reruns':0,'root210_rerun':False,'root60_cache_suite_rerun':False,'accepted_native_stage_repeats':0,'raw_integer_record_preservation':True}
(root/'CURRENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','passed','failed']}))
raise SystemExit(0 if report['failed']==0 else 1)
