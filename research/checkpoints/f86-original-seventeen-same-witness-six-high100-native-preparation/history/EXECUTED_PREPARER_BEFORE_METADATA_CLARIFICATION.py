from pathlib import Path
from decimal import Decimal
import hashlib,json,os,re,ast
ROOT=Path(__file__).resolve().parent
BASE=Path('/workspace/scratch/uniform-original17-shared-types-native-preparation-0001')
PACKET=Path('/workspace/scratch/uniform-original17-same-witness-high100-source-0001/packet')
CHECKED=Path('/workspace/scratch/uniform-original17-shared-types-checked-0001')
SOURCE_COMMIT='8b56448b42b6eeef71ac52a61311c21d59e08fdc'
SOURCE_ROOT='research/checkpoints/f86-original-seventeen-same-witness-six-high100-source'
SOURCE_READBACK='2da6000f189aa3821f8d6cfd4e59afd0a1d97820'
SOURCE_TASK='p196-f86-original17-same-witness-six-high100-attachment'
def pin(path):
 p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for block in iter(lambda:f.read(1048576),b''):s.update(block);g.update(block)
 return dict(bytes=n,sha256=s.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def textpin(s):
 b=s.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def write(name,text):
 p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_text()==text,('existing byte mismatch',str(p))
 else:p.write_text(text)
def put(name,j):write(name,json.dumps(j,indent=2,ensure_ascii=False)+'\n')
baseline=(BASE/'verify_six_stages.py').read_text();current=baseline;operations=[]
def replace(before,after,count=1):
 global current
 assert current.count(before)==count,(before[:100],current.count(before),count)
 operations.append({'before':before,'after':after,'count':count});current=current.replace(before,after)
replace("SOURCE_COMMIT='d10027d6c106be2646a6a5934303f95b494e38ad'",f"SOURCE_COMMIT='{SOURCE_COMMIT}'")
replace("SOURCE_ROOT='research/checkpoints/f86-original-seventeen-compact-shared-types-source'",f"SOURCE_ROOT='{SOURCE_ROOT}'")
replace("SOURCE_READBACK='12ac977d768c0ad2f34b9f0020ff9ea6a96534c3'",f"SOURCE_READBACK='{SOURCE_READBACK}'")
replace("TASK_ID='p196-f86-original17-two-checked-exit-successors-full153'",f"TASK_ID='{SOURCE_TASK}'")
replace("len(inputs['objects'])==228","len(inputs['objects'])==235")
replace("'input_objects':228,'standard_objects':1471,'runtime_components':5,'source_files':4","'input_objects':235,'standard_objects':1471,'runtime_components':5,'source_files':2")
replace("authority['fence']==3","authority['fence']==1")
replace("authority['task']['fence']==3","authority['task']['fence']==1")
replace("authority['new_processes_allowed']==6","authority['new_processes_allowed']==3")
replace("Decimal('792.242640543997596')","Decimal('987.701066582997596')")
replace("Decimal('407.757359456002404')","Decimal('212.298933417002404')")
replace("core=inputs['core_module'];module=inputs['module'];endpoint=inputs['endpoint']\nfor name in [core,module]:assert not (objects/(name.replace('.','/')+'.olean')).exists()","module=inputs['module'];endpoint=inputs['endpoint']\nassert not (objects/(module.replace('.','/')+'.olean')).exists()")
replace("source_readback['status']=='PASS_COMPLETE_SOURCE_ONLY_PUBLICATION_READBACK'","source_readback['status']=='PASS_COMPLETE_SOURCE_ONLY_READBACK'")
replace("source_readback['rows']","source_readback['physical_rows']")
replace("for k in ['witness_literal_bridge','audit']","for k in ['audit']")
replace("('runner','verify_six_stages.py')","('runner','verify_three_stages.py')")
start=current.index('core_names=');stop=current.index('def cleanup_process():',start)
replace(current[start:stop],'''stages=[
 ('01_compile',module,'compile',[str(lean),*flags,'-o',str(objects/(module.replace('.','/')+'.olean')),inputs['sources']['source']['relative_path']],[endpoint]),
 ('02_replay',module,'official_replay',[str(checker),module],[]),
 ('03_literal_audit',module,'literal_audit',[str(lean),*flags,inputs['sources']['audit']['relative_path']],['P196.Research.Original17SameWitnessHigh100LiteralAudit.full_quantified_high100_exact_iff',endpoint])]
''')
replace('PASS_BOTH_COMPONENTS_SIX_STAGES','PASS_ORIGINAL17_HIGH100_COMPILE_REPLAY_LITERAL_AUDIT',3)
inverse=current
for op in reversed(operations):
 assert inverse.count(op['after'])==op['count'],op['after'][:100]
 inverse=inverse.replace(op['after'],op['before'])
assert inverse==baseline
tree=ast.parse(current)
assert len([n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen'])==1
write('verify_three_stages.py',current)
write('reference/BASELINE_SIX_STAGE_RUNNER.py',baseline)
put('RUNNER_DELTA.json',{'schema':1,'baseline':{'checked_commit':'7eeec4a0b8512b2c7d1888e82f6f869b1cc61895','path':'verify_six_stages.py','binding':textpin(baseline)},'current':textpin(current),'operations':operations,'complete_inverse_exact':True,'core_and_parent_native_stages_removed':3,'unchanged_caps':{'cpu':1,'cpus':1,'wall_seconds':60,'cpu_seconds':60,'memory_bytes':8589934592,'stack_bytes':67108864,'log_bytes':67108864},'native_executions':0})

ids=json.loads((PACKET/'SOURCE_AND_AUDIT_IDENTITIES.json').read_text())
publication=json.loads((PACKET.parent/'PUBLICATION_COMPLETE.json').read_text())
assert publication['candidate']['commit']==SOURCE_COMMIT and publication['candidate']['root']==SOURCE_ROOT
assert publication['readback']['commit']==SOURCE_READBACK
baseline_inputs=json.loads((BASE/'INPUT_BINDINGS.json').read_text())
union=json.loads((PACKET/'EXACT_OBJECT_DEPENDENCY_UNION.json').read_text())
assert len(union['objects'])==235 and union['conflicts']==[]
object_rows=[]
for row in union['objects']:
 src=Path(row['local_exact_path']);expected=row['binding'];assert pin(src)==expected, str(src)
 relative=row['module'].replace('.','/')+'.olean';dst=ROOT/'objects'/relative
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():assert pin(dst)==expected and os.path.samefile(src,dst)
 else:os.link(src,dst)
 permissions=src.stat().st_mode&0o777
 assert dst.stat().st_mode&0o777==permissions and os.path.samefile(src,dst)
 object_rows.append({'module':row['module'],'relative_path':relative,'path':str(dst),'source_path':str(src),'binding':expected,'permissions':permissions,'method':'hardlink','authority':row['authority']})
runtime_rows=baseline_inputs['runtime_and_standard']
assert len(runtime_rows)==1476
for row in runtime_rows:
 assert pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']},row['path']
 assert Path(row['path']).stat().st_mode&0o777==row['permissions']
module=ids['module'];endpoint=ids['endpoint']
spec={'source':('source/'+module.replace('.','/')+'.lean',module.replace('.','/')+'.lean'),'audit':('audit/FullTypeAudit.lean','FullTypeAudit.lean')}
sources={};published_sources={}
for key,(candidate_path,native_path) in spec.items():
 src=PACKET/candidate_path;expected=ids[key];assert pin(src)==expected
 dst=ROOT/'source'/native_path;write('source/'+native_path,src.read_text())
 sources[key]={'path':str(dst),'relative_path':native_path,'candidate_path':candidate_path,'binding':expected,'source_commit':SOURCE_COMMIT,'source_root':SOURCE_ROOT,'source_readback':SOURCE_READBACK}
 published_sources[key]={'candidate_path':candidate_path,'native_path':native_path,'binding':expected}
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
inputs={'schema':1,'source_commit':SOURCE_COMMIT,'source_root':SOURCE_ROOT,'source_readback':SOURCE_READBACK,'source_readback_root':SOURCE_ROOT+'-readback','module':module,'endpoint':endpoint,'objects':object_rows,'sources':sources,'runtime_and_standard':runtime_rows,'search_path':{'LEAN_PATH':str(ROOT/'objects')+':'+str(runtime/'lean4/lib/lean'),'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin'},'original_binders':17,'original_premises':14,'conclusion_implications':5,'new_premises':0,'whole5145_runtime_equivalence_claimed':False,'native_processes_started':0,'global_pool_admission':False}
put('INPUT_BINDINGS.json',inputs)
rb_path=PACKET.parent/'readback/SOURCE_READBACK.json';rb_pin=pin(rb_path)
assert rb_pin=={k:publication['readback'][k] for k in rb_pin}
write('SOURCE_READBACK.json',rb_path.read_text())
source_publication={'schema':1,'source':publication['candidate'],'readback':{'commit':SOURCE_READBACK,'root':SOURCE_ROOT+'-readback','file':'SOURCE_READBACK.json','binding':rb_pin},'files':published_sources}
put('SOURCE_PUBLICATION_BINDINGS.json',source_publication)
put('INPUT_MATERIALIZATION.json',{'schema':1,'status':'PASS_EXACT_EXISTING_INPUTS_ONLY','objects':235,'hardlinks':235,'standard_objects':1471,'runtime_components':5,'source_files':2,'source_commit':SOURCE_COMMIT,'source_readback':SOURCE_READBACK,'new_target_present':(ROOT/'objects'/(module.replace('.','/')+'.olean')).exists(),'input_map':pin(ROOT/'INPUT_BINDINGS.json'),'native_executions':0,'accepted_parent_reruns':0,'provider_requests':0})

closed_ledger=json.loads((CHECKED/'packet/CUMULATIVE_EXECUTION_LEDGER.json').read_text())
write('history/ORIGINAL153_CLOSED_LEDGER.json',(CHECKED/'packet/CUMULATIVE_EXECUTION_LEDGER.json').read_text())
write('history/SHARED_TYPES_SIX_STAGE_REPORT.json',(CHECKED/'packet/LEAN_VERIFICATION.json').read_text())
write('history/ROOT_CLOSED_RESULT_REVIEW.json',(CHECKED/'packet/ROOT_CLOSED_RESULT_REVIEW.json').read_text())
write('history/PRIOR_ATTEMPT_HISTORY_BEFORE_SHARED_SUCCESS.json',(CHECKED/'packet/PRIOR_ATTEMPT_HISTORY.json').read_text())
history={'schema':1,'ceiling_seconds':'1200','prior_consumed_seconds':'987.701066582997596','remaining_seconds':'212.298933417002404','reset':False,'prior_status':'Closed shared-types SIXPASS after preserved original153 failures','closed_checked_commit':'7eeec4a0b8512b2c7d1888e82f6f869b1cc61895','closed_readback':'448d74b144e38349d64ecfcaee829bfd93ee853d','closed_ledger':pin(ROOT/'history/ORIGINAL153_CLOSED_LEDGER.json'),'closed_report':pin(ROOT/'history/SHARED_TYPES_SIX_STAGE_REPORT.json'),'current_source_commit':SOURCE_COMMIT,'current_new_native_attempts':0,'scope':'All new stage and control costs share the retained original153 1200-second ceiling. The source packet separates closed-history custody only; no new budget is created.','following_lower_history':'Separate task; none of its costs or execution authority is substituted here.'}
assert Decimal(history['prior_consumed_seconds'])+Decimal(history['remaining_seconds'])==Decimal(1200)
put('PRIOR_ATTEMPT_HISTORY.json',history)
claim=json.loads((PACKET/'ACTUAL_SOURCE_CLAIM.json').read_text())['task']
assert claim['taskId']==SOURCE_TASK and claim['fence']==1 and claim['agentNumber']==468
put('ACTUAL_SOURCE_TASK_SNAPSHOT.json',claim)
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':1}
source_fields={'source_commit':SOURCE_COMMIT,'source_root':SOURCE_ROOT,'source_readback':SOURCE_READBACK,'source_readback_root':SOURCE_ROOT+'-readback'}
review={'status':'PENDING_CURRENT_INDEPENDENT_SOURCE_AND_CONTROL_REVIEW',**source_fields,'complete_current_source_and_controls':False,'review_commit':None,'native_approval':False}
put('CURRENT_GENUINE_REVIEW.json',review)
authority={'schema':1,'native_enabled':False,'agent':468,'fence':1,'task':claim,'task_snapshot_role':'Frozen source-task issuance proposed for this continuation; Root must explicitly authorize and refresh execution.','new_processes_allowed':3,'limits':limits,**source_fields,'approved_preparation_commit':None,'review':{'commit':None,'artifact_kind':None,**source_fields,'complete_current_source_and_controls':False,'binding':None},'audit_selection':{'selected':False,**source_fields,'files':{'audit':sources['audit']['binding']}},'canonical_pool_admission':False}
put('DISABLED_PRELAUNCH_AUTHORITY.json',authority)
descriptor={'schema':1,'status':'DISABLED_PENDING_ROOT_AUTHORITY_AND_COMPLETE_READBACK','commit':None,'approved_preparation_commit':None,**source_fields,'runner':pin(ROOT/'verify_three_stages.py'),'inputs':pin(ROOT/'INPUT_BINDINGS.json'),'authority':None,'history':pin(ROOT/'PRIOR_ATTEMPT_HISTORY.json'),'source_publication':pin(ROOT/'SOURCE_PUBLICATION_BINDINGS.json'),'source_readback_body':pin(ROOT/'SOURCE_READBACK.json'),'genuine_review':None}
put('PRELAUNCH_PUBLICATION.json',descriptor)
put('ROOT_PROMOTION_REQUIREMENTS.json',{'schema':1,'status':'DISABLED','actual_authority_filename':'PRELAUNCH_AUTHORITY.json','actual_authority_absent':not (ROOT/'PRELAUNCH_AUTHORITY.json').exists(),'required_gates':['Current independent source review','Root current source/control and exact 235-input review','Live Root task issuance and explicit native authorization','Exact selected full literal audit','Complete immutable enabled prelaunch readback'],'authority_reference_rule':'Enabled authority binds the already-existing reviewed disabled preparation commit. External post-publication descriptor names the later enabled commit. Neither contains its own future SHA.','new_processes':3,'new_modules':1,'accepted_parent_processes':0,'original153_budget':history,'source':source_fields,'no_native_execution':True})
print(json.dumps({'status':'DISABLED_PREPARATION_MATERIALIZED','runner':pin(ROOT/'verify_three_stages.py'),'inverse_operations':len(operations),'objects':235,'runtime':1476,'source_files':2,'prior_consumed_seconds':history['prior_consumed_seconds'],'remaining_seconds':history['remaining_seconds'],'authority_present':(ROOT/'PRELAUNCH_AUTHORITY.json').exists(),'native_executions':0},indent=2))
