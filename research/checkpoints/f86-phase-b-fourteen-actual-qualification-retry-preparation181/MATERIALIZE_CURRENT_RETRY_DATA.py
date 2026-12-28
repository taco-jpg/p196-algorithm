from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,os,re
root=Path(__file__).resolve().parent
spec=json.loads((root/'RETRY_BUILD_SPEC.json').read_text())
bundle=json.loads((root/'LOCAL_BODY_BUNDLE.json').read_text())
checks=[]
def fp(raw):
 return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}
def pin(path):
 p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def dumps(v):return json.dumps(v,indent=2,ensure_ascii=False)+'\n'
def write(n,t):
 p=root/n;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_text()==t,n
 else:p.write_text(t)
def ck(n,v):
 checks.append({'id':n,'pass':bool(v)})
 if not v:
  (root/'INITIAL_DATA_FAILURE.json').write_text(dumps({'checks':checks,'failed':1,'native_runs':0}))
  raise AssertionError(n)
def read(n):return (root/n).read_text()
def data(n):return json.loads(read(n))
for n,t in bundle['files'].items():
 ck('body:'+n,fp(t.encode())==bundle['bindings'][n]);write(n,t)
old=data('baseline/INPUT_BINDINGS.json');old_history=data('baseline/PRIOR_ATTEMPT_HISTORY.json')
inputs=copy.deepcopy(old)
inputs.update(status='DISABLED_ACTUAL_ONLY_QUALIFICATION_RETRY',source_commit=spec['source']['commit'],source_readback=spec['source']['readback'],source_root=spec['source']['root'],component_order=['SeventeenOneU26OneFourteenMatchedReturn'])
inputs['sources']={}
for key,name in [('source','SeventeenOneU26OneFourteenMatchedReturn.lean'),('audit','SeventeenOneU26OneFourteenMatchedReturnAudit.lean')]:
 p=root/'source'/name;os.chmod(p,292)
 inputs['sources'][key]={'relative_path':name,'path':str(p),'binding':pin(p),'permissions':292}
result=data('reference/ClosedBinderAttempt/LEAN_VERIFICATION.json')
reuse=data('CHECKED_GENERIC_REUSE.json');generic_path=Path(reuse['object_path'])
generic_record={'module':'EightSeventeenFourteenMatchedReturn','path':str(generic_path),'binding':reuse['object'],'permissions':generic_path.stat().st_mode & 0o777,'original_path':str(generic_path),'baseline_path':str(generic_path),'restoration':'read_in_place_exact_checked_generic_without_native_repeat','receipt_origins':[{'commit':spec['closed_result']['candidate']['commit'],'readback':spec['closed_result']['readback']['commit'],'root':spec['closed_result']['candidate']['root'],'report_file':'LEAN_VERIFICATION.json','report_binding':pin(root/'reference/ClosedBinderAttempt/LEAN_VERIFICATION.json'),'source_file':'source/EightSeventeenFourteenMatchedReturn.lean','source_binding':reuse['source']['binding'],'audit_file':'source/EightSeventeenFourteenMatchedReturnAudit.lean','audit_binding':reuse['audit']['binding'],'saved_stages':['01_compile','02_official_replay','03_literal_audit'],'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'}]}
inputs['objects'].append(generic_record)
inputs['component_imports']={k:v for k,v in old['component_imports'].items() if k in ['SeventeenOneU26OneFourteenMatchedReturn.lean','SeventeenOneU26OneFourteenMatchedReturnAudit.lean']}
inputs['search_path']['LEAN_PATH']=':'.join([str(root/'objects'),str(generic_path.parent),'/workspace/scratch/uniform-phase-b-fourteen-matched-return-first-native179/objects',str(Path(inputs['runtime_root'])/'lean4/lib/lean')])
inputs['input_object_custody']={'reuse':'Exact original125 records read in place; one saved generic THREEPASS object appended. No accepted stage repeats.','baseline_directory':spec['baseline_directory'],'generic_object_path':str(generic_path),'output_directory':str(root/'objects'),'new_output_objects_are_not_inputs':True,'objects_copied':0}
inputs['accepted_generic_component']={'candidate':spec['closed_result']['candidate'],'readback':spec['closed_result']['readback']['commit'],'object':reuse['object'],'repeat_stages_allowed':0}
history=copy.deepcopy(old_history)
history.update(status='PRIOR_COLUMN_HISTORY_FOR_ACTUAL_ONLY_QUALIFICATION_RETRY',prior_consumed_seconds=spec['prior_column_seconds'],new_component_prior_seconds=spec['component_prior_seconds'])
history['prior_binder_retry_history']=old_history
history['closed_actual_attempt']=data('CLOSED_ACTUAL_ATTEMPT_BINDING.json')
history['accepted_generic_component']={'candidate':spec['closed_result']['candidate'],'readback':spec['closed_result']['readback']['commit'],'object':reuse['object'],'stages_repeated':0}
history['current_scope']='Actual-only compile/default replay/full literal audit; generic accepted stages excluded.'
(root/'objects').mkdir(exist_ok=True)
ck('fresh-output-directory',list((root/'objects').iterdir())==[])
write('INPUT_BINDINGS.json',dumps(inputs));write('PRIOR_ATTEMPT_HISTORY.json',dumps(history))
def groups(a,b,skip=()):
 return [{'key':k,'before_present':k in a,'after_present':k in b,'before':a.get(k),'after':b.get(k)} for k in dict.fromkeys([*a,*b]) if k not in skip and ((k in a)!=(k in b) or a.get(k)!=b.get(k))]
def undo(value,rows):
 value=copy.deepcopy(value)
 for row in reversed(rows):
  if row['before_present']:value[row['key']]=row['before']
  else:value.pop(row['key'])
 return value
ig=groups(old,inputs,('objects',));hg=groups(old_history,history)
inverse=copy.deepcopy(inputs);ck('sole-object-append',inverse['objects'][:-1]==old['objects']);inverse['objects'].pop();inverse=undo(inverse,ig)
ck('whole-input-inverse',inverse==old and dumps(inverse)==read('baseline/INPUT_BINDINGS.json'))
inverse=undo(history,hg)
ck('whole-history-inverse',inverse==old_history and dumps(inverse)==read('baseline/PRIOR_ATTEMPT_HISTORY.json'))
write('INPUT_EXACT_DELTA.json',dumps({'schema':1,'baseline':pin(root/'baseline/INPUT_BINDINGS.json'),'current':pin(root/'INPUT_BINDINGS.json'),'groups':ig,'object_append':{'before_count':125,'after_count':126,'unchanged_prefix_exact':True,'appended':generic_record},'whole_inverse_exact':True}))
write('HISTORY_EXACT_DELTA.json',dumps({'schema':1,'baseline':pin(root/'baseline/PRIOR_ATTEMPT_HISTORY.json'),'current':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),'groups':hg,'whole_inverse_exact':True,'cost_reset':False}))
runner=read('verify_three_stages.py');baseline=read('baseline/verify_six_stages.py');delta=data('RUNNER_EXACT_DELTA.json')
forward=baseline
for e in delta['edits']:
 ck('runner-forward:'+e['id'],forward.count(e['before'])==1);forward=forward.replace(e['before'],e['after'],1)
ck('whole-runner-forward',forward==runner)
inverse=runner
for e in reversed(delta['edits']):
 ck('runner-inverse:'+e['id'],inverse.count(e['after'])==1);inverse=inverse.replace(e['after'],e['before'],1)
ck('whole-runner-inverse',inverse==baseline)
ck('whole-stage-engine-exact',runner[runner.index('current_charge=Decimal(0)'):]==baseline[baseline.index('current_charge=Decimal(0)'):])
tree=ast.parse(runner)
a=[n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='component_specs' for t in n.targets)]
components=ast.literal_eval(a[0].value)
ck('sole-actual-component',components==[['SeventeenOneU26OneFourteenMatchedReturn','source','audit',['same_u26_one_phase_b_fourteen_return'],['literal_same_u26_one_phase_b_fourteen_return']]])
ck('three-stage-authority',"assert authority['new_processes_allowed']==3" in runner)
ck('one-native-launch-site',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='subprocess' and n.func.attr=='Popen' for n in ast.walk(tree))==1)
ck('unchanged125-prefix',inputs['objects'][:-1]==old['objects'] and len(inputs['objects'])==126 and len({x['module'] for x in inputs['objects']})==126)
ck('unchanged1476-runtime',inputs['runtime_and_standard']==old['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
ck('only-two-actual-sources',set(inputs['sources'])=={'source','audit'})
for row in inputs['objects']:
 assert pin(row['path'])==row['binding'],row['module']
 assert (Path(row['path']).stat().st_mode & 0o777)==row['permissions'],row['module']
ck('physical126-objects',True)
for row in inputs['runtime_and_standard']:
 assert pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']},row['path']
 assert (Path(row['path']).stat().st_mode & 0o777)==row['permissions'],row['path']
ck('physical1476-runtime',True)
for row in inputs['sources'].values():
 assert pin(row['path'])==row['binding'] and (Path(row['path']).stat().st_mode & 0o777)==row['permissions']
ck('physical-two-sources',True)
for row in inputs['objects']:
 relative=Path(row['module'].replace('.','/')+'.olean')
 found=[Path(p)/relative for p in inputs['search_path']['LEAN_PATH'].split(':') if (Path(p)/relative).is_file()]
 assert found and found[0].samefile(Path(row['path'])),row['module']
ck('first-module-resolution-exact',True)
ck('compiler-search-unchanged',inputs['search_path']['PATH']==old['search_path']['PATH'] and inputs['search_path']['LD_LIBRARY_PATH']==old['search_path']['LD_LIBRARY_PATH'])
ck('saved-generic-object',pin(generic_path)==reuse['object']==result['generated_objects']['EightSeventeenFourteenMatchedReturn'])
ck('generic-threepass',reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and reuse['repeat_stages_allowed']==0 and reuse['stages']==result['stages'][:3])
ck('generic-source-audit',pin(root/'reference/CheckedGeneric/EightSeventeenFourteenMatchedReturn.lean')==reuse['source']['binding'] and pin(root/'reference/CheckedGeneric/EightSeventeenFourteenMatchedReturnAudit.lean')==reuse['audit']['binding'])
ck('generic-component-map',result['components']=={'EightSeventeenFourteenMatchedReturn':{'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':reuse['object']}})
ck('closed-four-stage-outcome',result['status']=='FAILED' and result['native_processes_started']==4 and [s['returncode'] for s in result['stages']]==[0,0,0,1] and not any(s['timed_out'] for s in result['stages']))
ck('actual-object-absent',result['stages'][3]['object'] is None and 'SeventeenOneU26OneFourteenMatchedReturn' not in result['generated_objects'])
ck('closed-baseline-bindings',result['input_bindings']==pin(root/'baseline/INPUT_BINDINGS.json') and result['history']==old_history)
closed=data('CLOSED_ACTUAL_ATTEMPT_BINDING.json')
for field,p in [('report_binding','LEAN_VERIFICATION.json'),('log_binding','04_compile.log'),('terminal_binding','EXEC_TERMINAL_RECEIPT.json'),('launch_binding','EXEC_LAUNCH_RECEIPT.json')]:
 ck('closed-pin:'+field,closed[field]==pin(root/'reference/ClosedBinderAttempt'/p))
ck('closed-root-session',data('reference/ClosedBinderAttempt/EXEC_LAUNCH_RECEIPT.json')['response']['session_id']==13958 and data('reference/ClosedBinderAttempt/EXEC_TERMINAL_RECEIPT.json')['exit_code']==1)
for s in result['stages']:
 ck('saved-log:'+s['label'],pin(root/'reference/ClosedBinderAttempt'/s['log'])==s['log_binding'])
 ck('saved-resource:'+s['label'],pin(root/'reference/ClosedBinderAttempt'/s['resource_file'])==s['resource_binding'])
 ck('saved-postcheck:'+s['label'],s['input_postcheck']=={'input_objects':125,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True})
 ck('saved-limits:'+s['label'],s['resources']=={'affinity':[3],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
for s in result['stages'][:3]:
 if s['stage']=='official_replay':
  ck('saved-default-replay',s['command']==[str(Path(inputs['runtime_root'])/'checker/.lake/build/bin/lean4checker'),'EightSeventeenFourteenMatchedReturn'])
  ck('saved-empty-replay',(root/'reference/ClosedBinderAttempt'/s['log']).read_bytes()==b'')
 else:
  text=read('reference/ClosedBinderAttempt/'+s['log']);pos=0
  for q in s['query_reports']:
   m=re.compile("'"+re.escape(q['name'])+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(text,pos)
   ck('saved-query:'+q['name'],m is not None)
   ax=sorted(x.strip() for x in (m.group(1) or '').split(',') if x.strip())
   ck('saved-axioms:'+q['name'],ax==q['axioms'] and set(ax)<={'propext','Quot.sound','Classical.choice'} and 'sorryAx' not in text)
   pos=m.end()
  ck('whole-log-end:'+s['label'],pos==len(text))
current=data('SOURCE_REVIEW.json');binding=data('SOURCE_REVIEW_BINDING.json');correction=data('SOURCE_CORRECTION.json')
ck('current-peer-pin',binding['review_commit']==spec['current_peer']['commit'] and binding['review_readback']==spec['current_peer']['readback'] and binding['review_binding']==pin(root/'SOURCE_REVIEW.json'))
ck('current-peer-status',current['status']=='PASS_INDEPENDENT_SINGLE_QUALIFICATION_SOURCE_REPAIR_NATIVE_PENDING')
ck('current-peer-source',current['candidate']['commit']==inputs['source_commit'] and current['candidate']['root']==inputs['source_root'] and current['readback']['commit']==inputs['source_readback'])
ck('current-peer-counts',current['data']['current_passed']==55 and current['data']['current_failed']==0 and current['native_runs']==current['old_suite_runs']==current['author_suite_runs']==0)
ck('current-peer-qualification',current['control_approval'] is False and current['native_acceptance'] is False and current['new_actual_object'] is None and current['public_interface']['arity']==50)
ck('peer-lineage',current['reused_peers']=={'mathematics':spec['mathematics_peer']['commit'],'mathematics_readback':spec['mathematics_peer']['readback'],'binder':spec['binder_peer']['commit'],'binder_readback':spec['binder_peer']['readback']})
before=read('reference/PRIOR_ACTUAL_SOURCE.lean.txt');after=read('source/SeventeenOneU26OneFourteenMatchedReturn.lean');edit=correction['edits'][0]
ck('sole-source-edit',len(correction['edits'])==1 and current['edit']==edit and before.count(edit['before'])==1 and after.count(edit['after'])==1)
ck('whole-source-inverse',before.replace(edit['before'],edit['after'],1)==after and after.replace(edit['after'],edit['before'],1)==before)
ck('source-peer-pins',pin(root/'reference/PRIOR_ACTUAL_SOURCE.lean.txt')==current['before']==correction['source_before'] and pin(root/'source/SeventeenOneU26OneFourteenMatchedReturn.lean')==current['after']==correction['source_after'])
ck('unchanged-literal-audit',inputs['sources']['audit']['binding']==result['sources']['audit']['binding'])
ck('unchanged-proof-and-compiler',all(correction[k] for k in ['actual_proof_body_unchanged','unchanged_actual_audit','unchanged_generic_source','unchanged_generic_audit','compiler_options_unchanged']))
ck('required-import','import EightSeventeenFourteenMatchedReturn' in after)
ck('checked-definition',current['definition']['complete_definition'] in read('reference/CheckedGeneric/EightSeventeenFourteenMatchedReturn.lean'))
binder=data('BINDER_SOURCE_REVIEW.json');bb=data('BINDER_SOURCE_REVIEW_BINDING.json');math=data('BASELINE_SOURCE_REVIEW.json')
ck('prior-binder-identity',bb['review_commit']==spec['binder_peer']['commit'] and bb['review_readback']==spec['binder_peer']['readback'] and bb['review_binding']==pin(root/'BINDER_SOURCE_REVIEW.json'))
ck('prior-binder-sources',all(binder['whole_source_and_audit_bindings']['source/'+r['relative_path']]==r['binding'] for r in result['sources'].values()))
ck('prior-math-distinct',data('BASELINE_SOURCE_REVIEW_BINDING.json')['review_commit']==spec['mathematics_peer']['commit'] and math['source']['commit']=='bf170ac8027b01c8e12a0fa8fedab6004e9762d8')
ck('historical-first-map',data('reference/FailedFirstAttempt/LEAN_VERIFICATION.json')['input_bindings']==pin(root/'historical_first/INPUT_BINDINGS.json'))
ck('current-stage-cost-sum',sum((Decimal(s['seconds']) for s in result['stages']),Decimal(0))==Decimal(result['current_charge_seconds']))
ck('current-total-cost',Decimal(result['prior_consumed_seconds'])+Decimal(result['current_charge_seconds'])==Decimal(spec['prior_column_seconds'])==Decimal(history['prior_consumed_seconds']))
ck('same-component-prior-cost',Decimal(old_history['new_component_prior_seconds'])+Decimal(result['current_charge_seconds'])==Decimal(history['new_component_prior_seconds'])==Decimal('149.172859015'))
ck('separate-phase-B',history['separate_phase_b_seconds']==old_history['separate_phase_b_seconds']==spec['separate_phase_b_seconds']=='191.541972642')
ck('no-reset-or-mixing',history['cost_reset'] is False and history['ledgers_not_silently_combined'] is True and history['lower_history_included'] is False and history['original153_history_included'] is False)
authority=data('PRELAUNCH_AUTHORITY.json');publication=data('PRELAUNCH_PUBLICATION.json');contract=data('ACTIVATION_CONTRACT.json')
ck('disabled',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
ck('same-Root-task',authority['agent']==468 and authority['fence']==5 and authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation')
ck('current-source-authority',authority['source_commit']==inputs['source_commit'] and authority['source_readback']==inputs['source_readback'])
ck('current-peer-authority',authority['root_source_review']==spec['current_peer']['commit'] and authority['root_source_review_readback']==spec['current_peer']['readback'])
ck('old-peer-authorities',authority['binder_source_review']==spec['binder_peer']['commit'] and authority['baseline_source_review']==spec['mathematics_peer']['commit'])
ck('same-caps',authority['limits']==spec['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
ck('authority-current-costs',authority['prior_consumed_seconds']==spec['prior_column_seconds'] and authority['separate_phase_b_seconds']==spec['separate_phase_b_seconds'])
ck('disabled-publication',publication['commit'] is None and publication['approved_preparation_commit'] is None)
ck('acyclic-and-stop',contract['acyclic'] is True and contract['stop_first_failure'] is True and contract['automatic_retry'] is False)
for row in contract['required_external_publication']['exact_file_pins']:ck('external-pin:'+row['field'],(root/row['file']).is_file())
def ints(v,p='',out=None):
 if out is None:out=[]
 if isinstance(v,bool):return out
 if isinstance(v,int) and abs(v)>2**53:out.append({'path':p,'decimal':str(v)})
 elif isinstance(v,dict):
  for k,x in v.items():ints(x,p+'/'+k.replace('~','~0').replace('/','~1'),out)
 elif isinstance(v,list):
  for k,x in enumerate(v):ints(x,p+'/'+str(k),out)
 return out
write('EXACT_INTEGER_PRESERVATION.json',dumps({'schema':1,'method':'Python arbitrary-precision JSON; saved original report bytes are never rewritten from parsed timestamps.','baseline_inputs':ints(old),'current_inputs':ints(inputs),'closed_actual_report':ints(result),'prior_history':ints(old_history),'new_history':ints(history),'raw_report_exact':pin(root/'reference/ClosedBinderAttempt/LEAN_VERIFICATION.json')==closed['report_binding']}))
write('CURRENT_PHYSICAL_BINDINGS.json',dumps({'schema':1,'status':'PASS_CURRENT_PHYSICAL_BYTES_AND_PERMISSIONS','input_objects':126,'inherited_records_unchanged':125,'new_checked_generic_inputs':1,'runtime_entries':1476,'source_files':2,'objects_read_in_place':True,'objects_copied':0,'first_module_resolution_exact':True,'native_runs':0}))
write('CURRENT_DATA_REPORT.json',dumps({'schema':1,'status':'PASS_DISABLED_ACTUAL_ONLY_QUALIFICATION_PREPARATION','count':len(checks),'failed':0,'checks':checks,'runner_inverse_groups':len(delta['edits']),'input_inverse_groups':len(ig)+1,'input_metadata_groups':len(ig),'input_object_append_groups':1,'history_inverse_groups':len(hg),'native_runs':0,'runner_imported_or_executed':False,'historical_source_or_control_suites_rerun':0,'accepted_generic_stages_repeated':0,'prior_column_seconds':spec['prior_column_seconds'],'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'P196':'UNDECIDED'}))
print(json.dumps({'status':'PASS_DISABLED_ACTUAL_ONLY_QUALIFICATION_PREPARATION','checks':len(checks),'failed':0,'runner_inverse_groups':len(delta['edits']),'input_inverse_groups':len(ig)+1,'history_inverse_groups':len(hg),'input_objects':126,'runtime_entries':1476,'sources':2,'native_runs':0}))
