from pathlib import Path
import ast, copy, hashlib, json, shutil
ROOT=Path(__file__).resolve().parent
OLD=Path('/home/agent/uniform_six_native_prep_0001/packet')
REPAIR=ROOT/'packet'
OUT=ROOT/'retry_gate'
NEW_ROOT='research/checkpoints/f86-middle-eleven-twelve-through-seventeen-r92-custody-native-20261225'
OLD_STEM='f86-middle-eleven-twelve-through-seventeen-native'
NEW_STEM='f86-middle-eleven-twelve-through-seventeen-r92-custody-native'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def readj(p):return json.loads(p.read_bytes())
def put(n,b):
 p=OUT/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b if isinstance(b,bytes) else b.encode())
def js(n,v):put(n,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def archive(n):put('history/first_gate/'+n,(OLD/n).read_bytes())
OUT.mkdir(exist_ok=True)
shutil.copytree(OLD,OUT,dirs_exist_ok=True)
shutil.copytree(REPAIR,OUT/'repair',dirs_exist_ok=True)
put('repair/CORRECTION_READBACK.json',(ROOT/'CORRECTION_READBACK.json').read_bytes())
claim=readj(REPAIR/'issuance/ACTUAL_NATIVE_CLAIM.json')
issuance=readj(REPAIR/'issuance/REPAIR_SCOPE_AND_HISTORY.json')
assert claim==issuance['claim']
source=(REPAIR/'run_gate.CORRECTION.py').read_text();ops=copy.deepcopy(readj(REPAIR/'CONTROLLER_DELTA.json')['operations'])
for key,value in [('TASK',claim['taskId']),('BRANCH',issuance['branch']),('WORKFLOW_PATH',issuance['workflow']),('EXACT_CLAIM',claim)]:
 node=next(n for n in ast.parse(source).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==key for t in n.targets))
 before=ast.get_source_segment(source,node);after=key+' = '+repr(value)
 assert source.count(before)==1;source=source.replace(before,after);ops.append({'name':'current_'+key,'before':before,'after':after})
original=(OLD/'run_gate.py').read_text();back=source
for op in reversed(ops):
 assert back.count(op['after'])==1;back=back.replace(op['after'],op['before'])
assert back==original
archive('run_gate.py');put('run_gate.py',source)
workflow=(OLD/'WORKFLOW.yml').read_text();count=workflow.count(OLD_STEM);assert count==7
new_workflow=workflow.replace(OLD_STEM,NEW_STEM);assert new_workflow.replace(NEW_STEM,OLD_STEM)==workflow
archive('WORKFLOW.yml');put('WORKFLOW.yml',new_workflow)
archive('ACTUAL_NATIVE_CLAIM.json');put('ACTUAL_NATIVE_CLAIM.json',(REPAIR/'issuance/ACTUAL_NATIVE_CLAIM.json').read_bytes())
put('accepted62/INPUTS38_HANDOFF.json',(REPAIR/'accepted62/INPUTS38_HANDOFF.json').read_bytes())
archive('CONTROLLER_COMPOSITION.json')
js('CONTROLLER_COMPOSITION.json',{'schema':1,'baseline':{'commit':'cfe1e60104db4dcd69c32eb3494164053282c8db','file':'history/first_gate/run_gate.py','pin':fp(original.encode())},'current':fp(source.encode()),'operations':ops,'inverse_exact':True,'preserved_functions':['bind_restored','restore_inputs63','main'],'native_unit_unchanged':True,'historical_composition':'history/first_gate/CONTROLLER_COMPOSITION.json','narrow_repair':'296fd2bf4d47b8166549d4162f79a3c33d129138'})
archive('WORKFLOW_DELTA.json')
js('WORKFLOW_DELTA.json',{'schema':1,'baseline':{'commit':'cfe1e60104db4dcd69c32eb3494164053282c8db','file':'history/first_gate/WORKFLOW.yml','pin':fp(workflow.encode())},'current':fp(new_workflow.encode()),'operations':[{'before':OLD_STEM,'after':NEW_STEM,'count':count}],'inverse_exact':True,'runtime_hydration_unchanged':True,'archive_and_projection_unchanged':True,'historical_delta':'history/first_gate/WORKFLOW_DELTA.json'})
for name in ['CONTROL_REVIEW_REQUIREMENTS.json','FINALIZATION_CONTRACT.json','CURRENT_SCOPE_AND_PROVENANCE.json','ORIGINAL_ACQUISITION_LEDGER.json','ORIGINAL_INPUT_API_CONTRACT.json','README.json','BODY_BINDINGS.json','gate_pins.json']:
 archive(name)
requirements=readj(OLD/'CONTROL_REVIEW_REQUIREMENTS.json');requirements['native_task']=claim
requirements['current_review_scope']+=['exact R92 historical custody producer/forwarder/consumer relationship and all35 records','distinct retry route/claim and separate closed first-attempt ledger','13 complete current original-context references, including the exact historical custody handoff']
js('CONTROL_REVIEW_REQUIREMENTS.json',requirements)
final=readj(OLD/'FINALIZATION_CONTRACT.json');final['route']=issuance['branch'];final['workflow_path']=issuance['workflow'];final['native_task']=claim['taskId'];final['native_fence']=claim['fence'];js('FINALIZATION_CONTRACT.json',final)
scope=readj(OLD/'CURRENT_SCOPE_AND_PROVENANCE.json');scope['native_issuance_commit']='97aa96de9d06f4012ccbbfa148289cf88e715c54';scope['frozen_claim']=claim;scope['previous_failed_attempt']=issuance['first_attempt'];scope['current_repair']='296fd2bf4d47b8166549d4162f79a3c33d129138';js('CURRENT_SCOPE_AND_PROVENANCE.json',scope)
ledger=readj(OLD/'ORIGINAL_ACQUISITION_LEDGER.json');ledger['task']=claim;ledger['closed_previous_attempt']=issuance['first_attempt'];js('ORIGINAL_ACQUISITION_LEDGER.json',ledger)
api=readj(OLD/'ORIGINAL_INPUT_API_CONTRACT.json');api['current_reference_paths'].append('accepted62/INPUTS38_HANDOFF.json');api['closed_previous_attempt']=issuance['first_attempt'];api['verifier_route_compatibility']='Unchanged verifier consumes the exact current context route/claim and checks every frozen packet file plus all13 reference bindings.';js('ORIGINAL_INPUT_API_CONTRACT.json',api)
readme=readj(OLD/'README.json');readme['purpose']='Disabled exact R92 custody repair retry over63 accepted objects; six unchanged endpoints and18 strict stages.';readme['start_here']=['CURRENT_RETRY_AMENDMENT.json','CONTROLLER_COMPOSITION.json','WORKFLOW_DELTA.json']+readme['start_here'][2:];js('README.json',readme)
js('CURRENT_RETRY_AMENDMENT.json',{'schema':1,'status':'DISABLED_PENDING_GENUINE_CURRENT_CONTROLS_AND_ROOT_ACTIVATION','baseline_disabled':'fca2d5af37371f9940e5618714c47c3aec4aa411','failed_active':'cfe1e60104db4dcd69c32eb3494164053282c8db','narrow_correction':'296fd2bf4d47b8166549d4162f79a3c33d129138','issuance':'97aa96de9d06f4012ccbbfa148289cf88e715c54','claim':claim,'scope':issuance['scope'],'limits':issuance['limits'],'first_attempt':issuance['first_attempt'],'current_original_counts':{'artifact':0,'job_log':0,'compact_decoder':0,'verifier':0,'native':0},'historical_author_data':['AUTHOR_DATA_CHECKER.py','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json','EARLY_DATA_CHECKER.py.txt','EARLY_DATA_CHECKS.json'],'current_author_data':'CURRENT_RETRY_DATA_CHECKS.json','qualification':'The old218 and independent428 records remain exact historical scope; they missed the actual original35 call-site mismatch. Current313 argument checks and bounded current retry joins supply new evidence.','new_sources_or_runtime_changes':False,'genuine_current_control_review':None,'activation':False})
print(json.dumps({'root':str(OUT),'controller':fp(source.encode()),'workflow':fp(new_workflow.encode()),'controller_operations':len(ops),'workflow_replacements':count},indent=2))
