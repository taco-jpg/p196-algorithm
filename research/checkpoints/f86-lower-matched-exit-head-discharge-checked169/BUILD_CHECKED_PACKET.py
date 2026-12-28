from pathlib import Path
from decimal import Decimal
import base64, hashlib, json, re

ROOT=Path(__file__).resolve().parent
PACKET=ROOT/'packet'
NATIVE=Path('/workspace/scratch/root468-lower-head-resolved169/native')
ASSESSMENT=Path('/workspace/scratch/root468-lower-head-checked169')
PEER=Path('/workspace/scratch/uniform-lower-head-discharge-independent-review-0001')
MODULE='LowerNineMatchedExitHeadResolved'
NAME='same_u26_nine_one_fourteen_lower_matched_exit_head_resolved'
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def copy(src,name):
 b=Path(src).read_bytes();p=PACKET/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);return pin(b)
def write(name,value):
 p=PACKET/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2)+'\n')
def header(t,name):
 start=t.index('theorem '+name+'\n')+len('theorem '+name);d=0
 for i in range(start,len(t)):
  if t[i] in '([{':d+=1
  elif t[i] in ')]}':d-=1
  elif t[i]==':' and d==0:return t[start:i],t[i+1:t.index(' := by',i)].strip()
 raise ValueError('header missing')
records=[]
def check(name,ok):records.append({'name':name,'pass':bool(ok)})
r=json.loads((NATIVE/'LEAN_VERIFICATION.json').read_text())
a=json.loads((ASSESSMENT/'ROOT_CHECKED_ASSESSMENT.json').read_text())
inputs=json.loads((NATIVE/'INPUT_BINDINGS.json').read_text())
check('closed exact Root assessment',a['status']=='PASS_ROOT_ASSESSMENT_THREE_STAGES' and a['session']==72766 and a['exit_code']==0)
check('three-stage report pass',r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(r['stages'])==3)
check('three processes no parent rerun',r['native_processes_started']==3 and r['accepted_parent_stages_rerun']==0)
check('full lower history',r['full_history_cost_lower_bound_seconds']=='358.00835215599588')
check('comparable lower history',r['comparable_native_history_seconds']=='235.68781026199588')
check('full wrapper charge',r['current_full_wrapper_seconds']=='55.422007629')
check('wrapper delta exact',Decimal(r['full_history_cost_lower_bound_seconds'])-Decimal(r['prior_full_history_lower_bound_seconds'])==Decimal(r['current_full_wrapper_seconds']))
check('historical unknown retained',r['historical_first_wrapper_overhead']=='UNKNOWN')
check('source lineage exact',r['source_commit']=='72c344c9828bfd197202fef751443fc28bc52950' and r['source_readback']=='eccc3957dc119e234518d89ab488df7b1ad3e535')
check('63 inputs 1476 runtime rows',len(inputs['objects'])==63 and len(inputs['runtime_and_standard'])==1476)
check('CPU0 contract',r['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0})
check('enabled readback parent',r['prelaunch_publication']['readback']['commit']=='6e797ab429487427b663f59800f4488cca9348c1')
for key,name in [('source',MODULE+'.lean'),('audit',MODULE+'Audit.lean')]:
 check('exact '+key,copy(NATIVE/'source'/name,'source/'+name)==r['sources'][key]['binding'])
for name in ['LEAN_VERIFICATION.json','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','verify_three_stages.py','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ACTIVATION_CONSUMED.json','ROOT_CURRENT_CONTROL_REVIEW.json','ROOT_CURRENT_FINAL_REVIEW.json','RUNNER_EXACT_DELTA.json','PREPARATION_SCOPE.json']:
 copy(NATIVE/name,name)
for name in ['ROOT_CHECKED_ASSESSMENT.json','EXEC_RECEIPTS.json']:copy(ASSESSMENT/name,name)
for name in ['PUBLICATION_COMPLETE.json','READBACK_COMPLETE.json']:copy(NATIVE/'actual_prelaunch_publication'/name,'reference/PRELAUNCH_'+name)
copy(NATIVE/'actual_prelaunch_publication/readback/SOURCE_READBACK.json','reference/PRELAUNCH_SOURCE_READBACK.json')
copy(PEER/'packet/INDEPENDENT_SOURCE_REVIEW.json','reference/SOURCE_PEER_REVIEW.json')
copy(PEER/'readback/SOURCE_READBACK.json','reference/SOURCE_PEER_READBACK.json')
raw=(NATIVE/'objects'/(MODULE+'.olean')).read_bytes();obj=pin(raw)
check('object exact report',obj==r['generated_objects'][MODULE])
check('object exact Root assessment',obj==a['object'][MODULE])
check('object exact assigned pin',obj['bytes']==312248 and obj['sha256']=='61315be04543165fd28b3bcbf7a2e55ed20d3ed8cc7dee9a82546ffb6ab00af7')
for idx,(label,kind) in enumerate([('01_compile','compile'),('02_official_replay','official_replay'),('03_literal_audit','literal_audit')]):
 s=r['stages'][idx]
 check(label+' identity/result',s['label']==label and s['stage']==kind and s['module']==MODULE and s['returncode']==0 and s['timed_out'] is False)
 check(label+' same object',s['object']==obj)
 for field,binding in [('log','log_binding'),('resource_file','resource_binding')]:check(label+' '+field,copy(NATIVE/s[field],s[field])==s[binding])
 check(label+' measured bounds',s['resources']=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[0]})
 check(label+' exact postcheck',s['input_postcheck']=={'input_objects':63,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True})
 log=(NATIVE/s['log']).read_text()
 if kind=='official_replay':check(label+' empty whole log',log=='')
 else:
  name='P196.Research.'+MODULE+'.'+NAME if kind=='compile' else 'literal_'+NAME
  m=re.fullmatch("'"+re.escape(name)+r"'\s+depends on axioms:\s*\[([^\]]*)\]\s*",log)
  check(label+' full axiom query',m is not None)
  check(label+' standard axioms',m is not None and {x.strip() for x in m.group(1).split(',')}=={'propext','Classical.choice','Quot.sound'})
  check(label+' no sorryAx','sorryAx' not in log)
 check(label+' measured phases',all(k in s for k in ['phase_timestamps','native_interval_seconds','wait_seconds','launch_seconds','timeout_cleanup_seconds','child_cpu_delta']))
encoded=base64.b64encode(raw).decode('ascii');parts=[]
for i in range(0,len(encoded),100000):
 text=encoded[i:i+100000];name='object/part'+str(i//100000).zfill(4)+'.b64.txt';p=PACKET/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text);parts.append({'path':name,**pin(text.encode())})
check('ordered object carrier exact',base64.b64decode(''.join((PACKET/x['path']).read_text() for x in parts),validate=True)==raw)
write('OBJECT_CARRIER.json',{'schema':1,'module':MODULE,'encoding':'base64','raw_object':obj,'original_object_path':str(NATIVE/'objects'/(MODULE+'.olean')),'base64_characters':len(encoded),'parts':parts,'parts_join_in_order':'Concatenate listed part texts, then strict base64 decode.','whole_roundtrip_matches':True,'raw_git_identity_is_computed':True,'native_executions_for_carrier':0})
st,sc=header((PACKET/'source'/(MODULE+'.lean')).read_text(),NAME)
at,ac=header((PACKET/'source'/(MODULE+'Audit.lean')).read_text(),'literal_'+NAME)
check('whole51 telescope preserved',' '.join(st.split())==' '.join(at.split()))
write('PUBLIC_INTERFACE.json',{'schema':1,'module':MODULE,'endpoint':'P196.Research.'+MODULE+'.'+NAME,'actual_arguments':51,'source_telescope':st,'source_conclusion':sc,'literal_telescope':at,'literal_conclusion':ac,'full_actual51_and_entire_parent_retained':a['full_actual51_and_entire_parent_retained'],'only_new_head_guard_discharge':True})
write('CHECKED_COMPONENT.json',{'schema':1,'status':'CHECKED_COMPILE_OFFICIAL_REPLAY_FULL_LITERAL_AUDIT','module':MODULE,'source_candidate':r['source_commit'],'source_readback':r['source_readback'],'actual_prelaunch_commit':r['prelaunch_publication']['commit'],'enabled_readback_parent':r['prelaunch_publication']['readback']['commit'],'Root_session':72766,'actual_arity':51,'source':r['sources']['source']['binding'],'audit':r['sources']['audit']['binding'],'object':obj,'saved_stage_count':3,'stage_charges_seconds':[s['seconds'] for s in r['stages']],'current_full_wrapper_seconds':r['current_full_wrapper_seconds'],'full_history_cost_lower_bound_seconds':r['full_history_cost_lower_bound_seconds'],'comparable_native_history_seconds':r['comparable_native_history_seconds'],'historical_first_wrapper_overhead':'UNKNOWN','first_timeout_cause':'UNESTABLISHED','accepted_inputs':63,'standard_objects':1471,'runtime_components':5,'source_peer_prior_pending_status':'Historical; the current C3 parent passed all stages before this head result.','publication_role':'Saved-evidence preservation and DATA joins, not a new independent proof review.','native_or_parent_reruns_for_publication':0,'canonical_pool_admission':False,'original153_ledger_separate_and_unchanged':True,'P196':'UNDECIDED'})
check('closed tool completion',json.loads((ASSESSMENT/'EXEC_RECEIPTS.json').read_text())['completion']['exit_code']==0)
data={'schema':1,'status':'PASS_SAVED_EVIDENCE_DATA' if all(x['pass'] for x in records) else 'FAIL_SAVED_EVIDENCE_DATA','checks':len(records),'failed':sum(not x['pass'] for x in records),'records':records,'new_native_processes':0,'historical_suites_rerun':False,'saved_object_replay_rerun':False}
write('PRESERVATION_DATA.json',data);copy(Path(__file__),'BUILD_CHECKED_PACKET.py')
for history_file in sorted((ROOT/'history').glob('*')):copy(history_file,'history/'+history_file.name)
(PACKET/'README.md').write_text('# Checked lower matched-exit head discharge\n\nThis preserves Root session72766: unchanged actual51 source and full literal audit, exact object carrier, all three logs/resources, complete input bindings, historical ledger, source authority, enabled prelaunch, Root assessment and closing receipts. The same object passed compile, official replay and full literal audit. The source derives the head exclusion from the existing original hypotheses and retains the SAME witness and entire parent.\n\nFull current wrapper55.422007629s; lower full-history cost lower bound358.00835215599588s; comparable native history235.68781026199588s. Historical first-wrapper overhead remains UNKNOWN. No native rerun, canonical-pool admission or full original196 closure is claimed. The separate original153 ceiling is unchanged.\n')
assert data['failed']==0,data
files={p.relative_to(PACKET).as_posix():p.read_text() for p in sorted(PACKET.rglob('*')) if p.is_file()}
rows=[{'path':n,**pin(t.encode())} for n,t in files.items()]
(ROOT/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':data['status'],'checks':data['checks'],'files':len(files),'object':obj,'carrier_parts':len(parts)}))
