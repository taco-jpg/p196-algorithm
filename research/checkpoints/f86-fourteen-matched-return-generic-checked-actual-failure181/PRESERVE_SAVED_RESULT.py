from pathlib import Path
from decimal import Decimal
import base64,gzip,hashlib,json,re,shutil
root=Path(__file__).resolve().parent
spec=json.loads((root/'RESULT_BUILD_SPEC.json').read_text())
manifest=json.loads((root/'RESULT_INPUT_MANIFEST.json').read_text())
run=Path(spec['run_directory'])
checks=[]
def fp(raw):
 return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}
def dump(name,value):
 p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def ck(name,value,detail=None):
 checks.append({'id':name,'pass':bool(value),'detail':detail})
 if not value:
  dump('INITIAL_RESULT_DATA_FAILURE.json',{'schema':1,'checks':checks,'failed':1,'native_runs':0})
  raise AssertionError(name)
for row in manifest['files']:
 src=Path(row['local_source']);raw=src.read_bytes()
 ck('whole-input:'+row['path'],fp(raw)==row['binding'])
 dst=root/row['path'];dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():ck('existing-packet-copy:'+row['path'],dst.read_bytes()==raw)
 else:dst.write_bytes(raw)
report=json.loads((root/'LEAN_VERIFICATION.json').read_text())
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
terminal=json.loads((root/'EXEC_TERMINAL_RECEIPT.json').read_text())
consumed=json.loads((root/'ACTIVATION_CONSUMED.json').read_text())
control=json.loads((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
ck('raw-report-not-reserialized',fp((root/'LEAN_VERIFICATION.json').read_bytes())==manifest['report_binding'])
ck('closed-first-failure',report['status']=='FAILED' and terminal['exit_code']==1 and report['native_processes_started']==4)
ck('exact-source-pair',report['source_commit']==spec['source_commit'] and report['source_readback']==spec['source_readback'])
ck('complete-enabled-publication',report['prelaunch_publication']==publication and publication['commit']==spec['enabled_commit'] and publication['readback_commit']==spec['enabled_readback'])
ck('inputs-exact',fp((root/'INPUT_BINDINGS.json').read_bytes())==report['input_bindings']==publication['inputs'])
ck('authority-exact',fp((root/'PRELAUNCH_AUTHORITY.json').read_bytes())==report['prelaunch_authority']==publication['authority'])
ck('history-exact',fp((root/'PRIOR_ATTEMPT_HISTORY.json').read_bytes())==publication['history'] and report['history']==history)
ck('runner-exact',fp((root/'verify_six_stages.py').read_bytes())==publication['runner'])
ck('current-control-exact',fp((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_bytes())==publication['root_control_review'])
ck('root-control-status',control['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW')
ck('current-fence-task',authority['agent']==468 and authority['fence']==5 and authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation')
ck('no-accepted-stage-repeat',report['accepted_parent_stages_rerun']==0)
ck('exact-125-object-map',len(inputs['objects'])==125 and len({x['module'] for x in inputs['objects']})==125)
runtime=inputs['runtime_and_standard']
ck('complete-runtime-map',len(runtime)==1476 and sum(x['kind']=='standard' for x in runtime)==1471)
checker_path=str(Path(inputs['runtime_root'])/'checker/.lake/build/bin/lean4checker')
compiler_path=str(Path(inputs['runtime_root'])/'lean4/bin/lean')
ck('exact-compiler-checker-records',sum(x['path']==checker_path for x in runtime)==1 and sum(x['path']==compiler_path for x in runtime)==1)
ck('static-precheck-full',report['input_precheck']=={'input_objects':125,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True})
ck('source-map-retained',report['sources']==inputs['sources'])
for key,row in report['sources'].items():
 raw=(root/'source'/row['relative_path']).read_bytes()
 ck('source-binding:'+key,fp(raw)==row['binding'])
 ck('actual-source-still-exact:'+key,fp(Path(row['path']).read_bytes())==row['binding'])
 ck('source-permissions:'+key,(Path(row['path']).stat().st_mode & 0o777)==row['permissions'])
stages=report['stages']
ck('four-stage-order',[(s['label'],s['module'],s['stage']) for s in stages]==[
 ('01_compile',spec['generic_module'],'compile'),('02_official_replay',spec['generic_module'],'official_replay'),
 ('03_literal_audit',spec['generic_module'],'literal_audit'),('04_compile',spec['actual_module'],'compile')])
ck('generic-threepass-actual-failure',[s['returncode'] for s in stages]==[0,0,0,1] and all(s['timed_out'] is False for s in stages))
expected_resources={'affinity':[3],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]}
stage_cost=Decimal(0);native_ns=0;metrics=[]
for stage in stages:
 label=stage['label'];log=(root/stage['log']).read_bytes();resource=(root/stage['resource_file']).read_bytes()
 ck('log-binding:'+label,fp(log)==stage['log_binding'])
 ck('resource-binding:'+label,fp(resource)==stage['resource_binding'])
 ck('resource-limits:'+label,json.loads(resource)==expected_resources==stage['resources'] and stage['wall_wait_limit_seconds']=='60')
 ck('postcheck-full:'+label,stage['input_postcheck']==report['input_precheck'])
 t=stage['phase_timestamps'];order=['stage_begin','static_precheck_end','launch_start','launch_end','wait_start','wait_end','postcheck_start','stage_end']
 ck('monotone-phase-time:'+label,all(t[a]['monotonic_ns']<=t[b]['monotonic_ns'] for a,b in zip(order,order[1:])))
 ck('unix-time-order:'+label,all(t[a]['unix_ns']<=t[b]['unix_ns'] for a,b in zip(order,order[1:])))
 charge=Decimal(t['stage_end']['monotonic_ns']-t['stage_begin']['monotonic_ns'])/Decimal(10**9)
 ck('stage-charge-exact:'+label,charge==Decimal(stage['seconds']))
 ck('no-timeout-cleanup:'+label,t['timeout_cleanup_start'] is None and t['timeout_cleanup_end'] is None and stage['timeout_cleanup_seconds'] is None)
 wait=t['wait_end']['monotonic_ns']-t['wait_start']['monotonic_ns'];launch=t['launch_end']['monotonic_ns']-t['launch_start']['monotonic_ns']
 ck('wait-metric:'+label,abs(Decimal(str(stage['wait_seconds']))-Decimal(wait)/Decimal(10**9))<Decimal('0.000000001'))
 ck('launch-metric:'+label,abs(Decimal(str(stage['launch_seconds']))-Decimal(launch)/Decimal(10**9))<Decimal('0.000000001'))
 ck('child-cpu-nonnegative:'+label,all(v>=0 for v in stage['child_cpu_delta'].values()))
 stage_cost+=charge;native_ns+=t['wait_end']['monotonic_ns']-t['launch_start']['monotonic_ns']
 metrics.append({'label':label,'recorded_stage_charge_seconds':str(charge),'observed_launch_to_wait_end_seconds':str(Decimal(t['wait_end']['monotonic_ns']-t['launch_start']['monotonic_ns'])/Decimal(10**9)),'child_cpu_delta':stage['child_cpu_delta'],'child_maxrss_cumulative_kib':stage['child_maxrss_cumulative_kib'],'phase_timestamps':t})
 if stage['returncode']==0:
  ck('generic-same-object:'+label,stage['object']==spec['generic_object'])
 if stage['stage']=='official_replay':
  ck('default-official-replay-command',stage['command']==[checker_path,spec['generic_module']])
  ck('empty-official-replay-log',log==b'' and stage['query_reports']==[])
 if stage['returncode']==0 and stage['stage']!='official_replay':
  text=log.decode();pos=0;queries=[]
  for q in stage['query_reports']:
   m=re.compile("'"+re.escape(q['name'])+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(text,pos)
   ck('anchored-query:'+label+':'+q['name'],m is not None)
   axioms=sorted(x.strip() for x in (m.group(1) or '').split(',') if x.strip())
   ck('exact-standard-query:'+label+':'+q['name'],axioms==q['axioms'] and set(axioms)<= {'propext','Quot.sound','Classical.choice'} and 'sorryAx' not in text)
   queries.append({'name':q['name'],'axioms':axioms});pos=m.end()
  ck('complete-query-log:'+label,pos==len(text) and len(queries)==3)
ck('stage-charge-sum',stage_cost==Decimal(report['current_charge_seconds'])==Decimal(spec['current_column_charge_seconds']))
ck('column-cost-retained',Decimal(report['prior_consumed_seconds'])+stage_cost==Decimal(report['all_column50_seconds'])==Decimal(spec['column_seconds']))
ck('prior-column-retained',report['prior_consumed_seconds']==spec['prior_column_seconds'])
ck('separate-phase-B-retained',history['separate_phase_b_seconds']==spec['separate_phase_b_seconds'])
actual_log=(root/'04_compile.log').read_text()
ck('single-unknown-identifier',actual_log.count('error:')==1 and "SeventeenOneU26OneFourteenMatchedReturn.lean:516:4: error: unknown identifier 'FourteenSuccessorRows'" in actual_log)
ck('failed-elaboration-qualified','sorryAx' in actual_log and stages[3]['object'] is None and stages[3]['query_reports']==[])
actual_path=run/'objects'/(spec['actual_module']+'.olean')
ck('actual-object-absent',not actual_path.exists() and spec['actual_module'] not in report['generated_objects'] and spec['actual_module'] not in report['components'])
ck('no-later-stages-or-files',not any((run/name).exists() for name in ['05_official_replay.log','06_literal_audit.log']))
ck('generic-component-accepted',report['components']=={spec['generic_module']:{'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':spec['generic_object']}})
object_path=run/'objects'/(spec['generic_module']+'.olean')
raw=object_path.read_bytes()
ck('current-generic-object-exact',fp(raw)==spec['generic_object']==report['generated_objects'][spec['generic_module']])
ck('object-never-substituted',all(s['object']==fp(raw) for s in stages[:3]))
compressed=gzip.compress(raw,compresslevel=9,mtime=0);encoded=base64.b64encode(compressed).decode()
parts=[]
for index,start in enumerate(range(0,len(encoded),200000)):
 name='object_carrier/generic-'+str(index+1).zfill(3)+'.txt';text=encoded[start:start+200000]
 p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
 parts.append({'path':name,'index':index+1,'characters':len(text),'binding':fp(text.encode())})
rejoined=''.join((root/row['path']).read_text() for row in parts)
restored=gzip.decompress(base64.b64decode(rejoined,validate=True))
ck('complete-object-carrier-roundtrip',rejoined==encoded and restored==raw and fp(restored)==spec['generic_object'])
dump('OBJECT_ENCODING.json',{'schema':1,'module':spec['generic_module'],'original_path':str(object_path),'raw_object':fp(raw),'encoding':'gzip(level=9,mtime=0), then standard base64, exact ordered UTF-8 text parts without separators','gzip_binding':fp(compressed),'base64_binding':fp(encoded.encode()),'parts':parts,'roundtrip_exact':True,'actual_object':None,'canonical_pool_admission':False})
integer_rows=[]
def collect(value,path=''):
 if isinstance(value,bool):return
 if isinstance(value,int) and abs(value)>2**53:integer_rows.append({'path':path,'decimal':str(value)})
 elif isinstance(value,dict):
  for key,item in value.items():collect(item,path+'/'+key.replace('~','~0').replace('/','~1'))
 elif isinstance(value,list):
  for index,item in enumerate(value):collect(item,path+'/'+str(index))
collect(report)
dump('EXACT_RAW_INTEGER_PRESERVATION.json',{'schema':1,'raw_report_preserved_byte_exact':True,'parsed_with':'Python arbitrary-precision JSON','large_integer_fields':integer_rows,'report_binding':fp((root/'LEAN_VERIFICATION.json').read_bytes())})
dump('CHECKED_GENERIC_REUSE.json',{'schema':1,'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','module':spec['generic_module'],'object':spec['generic_object'],'object_path':str(object_path),'source':report['sources']['generic_source'],'audit':report['sources']['generic_audit'],'source_commit':spec['source_commit'],'source_readback':spec['source_readback'],'stages':stages[:3],'report_binding':fp((root/'LEAN_VERIFICATION.json').read_bytes()),'repeat_stages_allowed':0,'canonical_pool_admission':False,'public_arities':[24,19,31],'actual_consumer_accepted':False})
dump('ACCOUNTING.json',{'schema':1,'prior_column_seconds':spec['prior_column_seconds'],'current_recorded_stage_charge_seconds':str(stage_cost),'column_seconds':spec['column_seconds'],'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'ledgers_combined':False,'budget_reset':False,'observed_launch_to_wait_end_seconds':str(Decimal(native_ns)/Decimal(10**9)),'scope':'Original recorded column ledger sums complete per-stage checks, launch, wait and cleanup. It is not relabeled as complete wrapper wall time; inter-stage and final serialization overhead are not newly inferred.','stages':metrics,'lower_history_included':False,'original153_history_included':False})
dump('CURRENT_RESULT_SCOPE.json',{'schema':1,'status':'GENERIC_THREEPASS_ACTUAL_COMPILE_FAILED','session':13958,'source':{'commit':spec['source_commit'],'readback':spec['source_readback']},'enabled':{'commit':spec['enabled_commit'],'readback':spec['enabled_readback']},'generic':{'module':spec['generic_module'],'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':spec['generic_object'],'public_arities':[24,19,31]},'actual':{'module':spec['actual_module'],'status':'FAILED_COMPILE','returncode':1,'timed_out':False,'object':None,'literal_audit_executed':False,'official_replay_executed':False,'failure':"unknown identifier FourteenSuccessorRows at line 516",'sorryAx':'Reported only during failed elaboration; not accepted as a proof.'},'native_processes_original':4,'native_processes_in_publication':0,'accepted_stages_repeated':0,'column_seconds':spec['column_seconds'],'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'root_owns_actual_source_repair':True,'canonical_pool_admission':False,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
dump('SAVED_RESULT_DATA_CHECK.json',{'schema':1,'status':'PASS_COMPLETE_SAVED_FOUR_STAGE_RESULT_AND_GENERIC_OBJECT','count':len(checks),'failed':0,'checks':checks,'native_or_author_suite_executions':0,'accepted_stage_repeats':0,'scope':'Saved-data publication check. Control/preparation authorship disclosed; this is not a new independent source or Root acceptance review.'})
dump('RESULT_FILE_LIST.json',{'schema':1,'paths':[x['path'] for x in manifest['files']]+[x['path'] for x in parts]+['OBJECT_ENCODING.json','EXACT_RAW_INTEGER_PRESERVATION.json','CHECKED_GENERIC_REUSE.json','ACCOUNTING.json','CURRENT_RESULT_SCOPE.json','SAVED_RESULT_DATA_CHECK.json']})
print(json.dumps({'status':'PASS_SAVED_RESULT','checks':len(checks),'generic_object':fp(raw),'parts':len(parts),'actual_object':None,'native_runs':0}))
