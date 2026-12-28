from pathlib import Path
import copy,hashlib,json,shutil
R=Path(__file__).resolve().parent;G=R/'retry_gate';O=R/'retry_context';OLD=Path('/home/agent/uniform_six_native_prep_0001/context_publication')
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def readj(p):return json.loads(p.read_bytes())
def put(n,b):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b if isinstance(b,bytes) else b.encode())
def js(n,v):put(n,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
O.mkdir(exist_ok=True)
oldraw=(OLD/'CURRENT_ORIGINAL_CONTEXT.json').read_bytes();old=json.loads(oldraw);ctx=copy.deepcopy(old)
candidate=readj(R/'FINAL_GATE_IDENTITY.json');claim=readj(G/'ACTUAL_NATIVE_CLAIM.json');issue=readj(G/'repair/issuance/REPAIR_SCOPE_AND_HISTORY.json');api=readj(G/'ORIGINAL_INPUT_API_CONTRACT.json')
ctx['candidate']={**candidate,'qualification':'Current immutable disabled retry gate; Root alone attaches genuine control identity and actual execution metadata.'}
ctx['claim']=claim;ctx['route']={'branch':issue['branch'],'workflow':issue['workflow']}
ctx['reference_bindings']={n:fp((G/n).read_bytes()) for n in api['current_reference_paths']}
ctx['reviewed_disabled_pins_text']=(G/'gate_pins.json').read_text()
ctx['current_original_ledger']=readj(G/'ORIGINAL_ACQUISITION_LEDGER.json')
ctx['qualifications']=old['qualifications']+['The first six-target run failed before any Lean stage with missing original35 custody; its closed artifact1/log0/decoder0/verifier0 ledger is retained separately.','The retry uses the exact historical INPUTS38 handoff and unchanged archive/member/mode/trace/key guards, with13 complete current reference bodies.','The genuine prior controls missed the call-site mismatch; current independent control/code/context review remains required.']
ctx['previous_failed_attempt']=issue['first_attempt']
ctx['current_repair']={'narrow_commit':'296fd2bf4d47b8166549d4162f79a3c33d129138','issuance_commit':'97aa96de9d06f4012ccbbfa148289cf88e715c54','whole_historical_handoff':ctx['reference_bindings']['accepted62/INPUTS38_HANDOFF.json'],'current_controller':ctx['reference_bindings']['run_gate.py'],'current_workflow':ctx['reference_bindings']['WORKFLOW.yml'],'current_control_review_pending':True}
assert all(v is None for v in ctx['actual'].values())
assert ctx['authority']['control_review_commit'] is None and ctx['authority']['control_review_sha256'] is None
js('CURRENT_ORIGINAL_CONTEXT.json',ctx);put('history/FIRST_PREACTIVATION_CONTEXT.json',oldraw)
ops=[]
for k in sorted(set(old)|set(ctx)):
 if old.get(k)!=ctx.get(k) or (k in old)!=(k in ctx):ops.append({'key':k,'before_present':k in old,'before':old.get(k),'after':ctx.get(k)})
back=copy.deepcopy(ctx)
for op in reversed(ops):
 if op['before_present']:back[op['key']]=op['before']
 else:del back[op['key']]
assert back==old
js('CONTEXT_DELTA.json',{'schema':1,'baseline':{'commit':'aec29d0ffa748ad6d75b948b8866bc1e367f0890','root':'research/checkpoints/f86-middle-eleven-twelve-through-seventeen-original-context-20261225','file':'history/FIRST_PREACTIVATION_CONTEXT.json','binding':fp(oldraw)},'current':fp((O/'CURRENT_ORIGINAL_CONTEXT.json').read_bytes()),'operations':ops,'whole_json_inverse_exact':True,'unchanged_keys':sorted(k for k in old if k in ctx and old[k]==ctx[k])})
for n in api['current_reference_paths']:put('reference/'+n,(G/n).read_bytes())
for src,dest in [('ORIGINAL_INPUT_API_CONTRACT.json','ORIGINAL_API_CONTRACT.json'),('ORIGINAL_ACQUISITION_LEDGER.json','ORIGINAL_ACQUISITION_LEDGER.json'),('ACTUAL_NATIVE_CLAIM.json','ACTUAL_NATIVE_CLAIM.json'),('repair/issuance/REPAIR_SCOPE_AND_HISTORY.json','ROOT_ISSUANCE_SCOPE.json'),('original_data/VERIFY_SIX_NATIVE_ORIGINAL.py','VERIFY_SIX_NATIVE_ORIGINAL.py')]:put(dest,(G/src).read_bytes())
js('CURRENT_GATE_REFERENCE_BINDINGS.json',{'schema':1,'candidate':candidate,'complete_reference_count':13,'references':ctx['reference_bindings']})
js('CONTEXT_BINDING_CONTRACT.json',{'schema':1,'status':'EXACT_CURRENT_PREACTIVATION_CONTEXT_PENDING_GENUINE_COMBINED_REVIEW','candidate':candidate,'reference_count':13,'scope':ctx['scope'],'limits':ctx['limits'],'verifier':api['verifier'],'required_control_status':ctx['required_control_status'],'authority_slots_pending':['control_review_commit','control_review_sha256','current_original_code_context_review_commit'],'actual_fields_pending':list(ctx['actual']),'root_allowed_later_bindings':'Exact genuine current control identity, active head/pins and actual run/job/workflow/original metadata only; immutable references and source/runtime/scopes remain exact.','prior_first_attempt_closed':True,'native_or_original_action_by_author':False})
put('BUILD_RETRY_CONTEXT.py',Path(__file__).read_bytes())
print(json.dumps({'files':len([p for p in O.rglob('*') if p.is_file()]),'context':fp((O/'CURRENT_ORIGINAL_CONTEXT.json').read_bytes()),'operations':len(ops),'references':13},indent=2))
