from pathlib import Path
import copy,hashlib,json,shutil
HERE=Path(__file__).resolve().parent;P=HERE/'packet';OUT=HERE/'context'
BASE=Path('/home/agent/uniform_six_r92_handoff_repair_0001/retry_context')
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def enc(v):return json.dumps(v,indent=2,ensure_ascii=False)+'\n'
def read(p):return json.loads(p.read_bytes())
def put(n,b):
    p=OUT/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b if isinstance(b,bytes) else b.encode())
def js(n,v):put(n,enc(v))
def archive(n):put('history/r92_context/'+n,(BASE/n).read_bytes())
OUT.mkdir(exist_ok=True);shutil.copytree(BASE,OUT,dirs_exist_ok=True)
old=read(BASE/'CURRENT_ORIGINAL_CONTEXT.json');current=copy.deepcopy(old)
candidate=read(HERE/'inputs/CURRENT_GATE_CANDIDATE.json');issue=read(P/'issuance/PREPARATION_ISSUANCE.json')
pins=read(P/'gate_pins.json');claim=read(P/'ACTUAL_NATIVE_CLAIM.json');ledger=read(P/'ORIGINAL_ACQUISITION_LEDGER.json')
api=read(P/'ORIGINAL_INPUT_API_CONTRACT.json');source_review=read(P/'authority/middle/CURRENT_REVIEW_LOCATOR.json')
changed=['CURRENT_ORIGINAL_CONTEXT.json','CONTEXT_BINDING_CONTRACT.json','CURRENT_GATE_REFERENCE_BINDINGS.json','ROOT_ISSUANCE_SCOPE.json','ACTUAL_NATIVE_CLAIM.json','ORIGINAL_ACQUISITION_LEDGER.json','ORIGINAL_API_CONTRACT.json','CONTEXT_DELTA.json']
for n in changed:archive(n)
for n in api['current_reference_paths']:
    if (BASE/'reference'/n).read_bytes() != (P/n).read_bytes():archive('reference/'+n)
    put('reference/'+n,(P/n).read_bytes())
current['candidate']={**candidate,'qualification':'Exact immutable disabled R98 gate. No activated head, native run or current originals exist.'}
current['claim']=claim;current['route']={'branch':issue['branch'],'workflow':issue['workflow_path']}
current['targets']=pins['targets'];current['endpoints']=read(P/'ENDPOINTS.json')['endpoints']
current['source_authorities']=read(P/'SOURCE_CURRENT_BINDINGS.json')['source_authorities']
current['projection']=read(P/'CURRENT_PROJECTION_CONTRACT.json')
current['reference_bindings']={n:fp((P/n).read_bytes()) for n in api['current_reference_paths']}
current['reviewed_disabled_pins_text']=(P/'gate_pins.json').read_text()
current['current_original_ledger']=ledger
current['previous_failed_attempt']={'custody_commit':issue['prior_failed_original'],
    'identity':read(P/'history/r92_failure/BOUND_AUTHORITY.json')['identity'],
    'original_ledger':ledger['closed_previous_attempt'],
    'failure_summary':read(P/'history/r92_failure/FAILURE_SUMMARY.json')}
current['current_repair']={'source_commit':'fd85cae74af3213bac48facd8d774a18b9191a06',
    'source_readback':'ec1e5fa38157c75c7c85c4db9e4e7d817207cefd','source_review':source_review,
    'issuance_commit':'ef1838b6c8d10438543d645a66da56b2763c108b',
    'whole_historical_handoff':old['current_repair']['whole_historical_handoff'],
    'current_controller':fp((P/'run_gate.py').read_bytes()),'current_workflow':fp((P/'WORKFLOW.yml').read_bytes()),
    'current_control_review_pending':True,'all_five_other_sources_and_all_six_audits_exact':True,
    'full_Middle_consumer_compiled':False,'isolated_scalar_evidence_is_not_full_consumer_acceptance':True}
current['qualifications']+=['The R92 attempt is closed after the actual first Middle compile OOM; its sole artifact and the earlier original35 startup-failure ledger remain separate.',
    'The new Middle private proof has a genuine current source-only review. Its full public source and literal audit types are unchanged; only its source fingerprint and authority are current.',
    'Source/controller/workflow/target/projection and all13 reference bindings use the R98 candidate. Original verifier19311, artifact prefix, receipt schema,39 members and resource limits are exact.',
    'The genuine Root source receipt omits control_approval; no value is inferred. Current independent controls and this context approval remain pending.',
    'Prior context/checker/reports remain historical. No historical suite, original verifier, controller, native process or provider request is executed in this preparation.']
assert current['authority']==old['authority'] and all(v is None for v in current['actual'].values())
ops=[]
for k in sorted(set(old)|set(current)):
    if old.get(k)!=current.get(k):ops.append({'key':k,'before_present':k in old,'before':old.get(k),'after_present':k in current,'after':current.get(k)})
back=copy.deepcopy(current)
for op in reversed(ops):
    assert back[op['key']]==op['after']
    if op['before_present']:back[op['key']]=op['before']
    else:del back[op['key']]
assert enc(back)==(BASE/'CURRENT_ORIGINAL_CONTEXT.json').read_text()
js('CURRENT_ORIGINAL_CONTEXT.json',current)
js('CONTEXT_DELTA.json',{'schema':1,'baseline':{'commit':'6bc933daebdd3d50a87ac0f8e0ba31ba16a17e5c','file':'history/r92_context/CURRENT_ORIGINAL_CONTEXT.json',**fp((BASE/'CURRENT_ORIGINAL_CONTEXT.json').read_bytes())},
    'current':fp(enc(current).encode()),'operations':ops,'canonical_and_whole_byte_inverse_exact':True,
    'unchanged_fields':[k for k in old if k not in {op['key'] for op in ops}],
    'no_actual_output_or_current_control_claimed':True})
contract=read(BASE/'CONTEXT_BINDING_CONTRACT.json');contract['candidate']=candidate
contract['prior_first_attempt_closed']=True;contract['prior_R92_OOM_attempt_closed']=True
contract['current_source_repair']='fd85cae74af3213bac48facd8d774a18b9191a06'
js('CONTEXT_BINDING_CONTRACT.json',contract)
js('CURRENT_GATE_REFERENCE_BINDINGS.json',{'schema':1,'candidate':candidate,'reference_count':13,'references':current['reference_bindings']})
put('ROOT_ISSUANCE_SCOPE.json',(P/'issuance/PREPARATION_ISSUANCE.json').read_bytes())
put('ACTUAL_NATIVE_CLAIM.json',(P/'ACTUAL_NATIVE_CLAIM.json').read_bytes())
put('ORIGINAL_ACQUISITION_LEDGER.json',(P/'ORIGINAL_ACQUISITION_LEDGER.json').read_bytes())
put('ORIGINAL_API_CONTRACT.json',(P/'ORIGINAL_INPUT_API_CONTRACT.json').read_bytes())
put('BUILD_R98_CONTEXT.py',Path(__file__).read_bytes())
js('R98_CONTEXT_PROVENANCE.json',{'schema':1,'candidate':candidate,'baseline_context':'6bc933daebdd3d50a87ac0f8e0ba31ba16a17e5c',
    'baseline_genuine_review':'c54abd9ebaf788125c2b7a543135c9877a84d867','baseline_genuine_readback':'b0b9bc9c043bce4cef38c804df237becb626416f',
    'current_source_review':source_review,'frozen_issuance':'ef1838b6c8d10438543d645a66da56b2763c108b',
    'source_and_authority_join_only':True,'current_artifacts':0,'current_logs':0,'current_decoder':0,'current_verifier':0,'current_native':0,
    'historical_checks_not_rerun':['CURRENT_CONTEXT_DATA_CHECKS.json','CURRENT_CONTEXT_DATA_CHECKER.py','CURRENT_CONTEXT_DATA_INPUT_RECIPE.json'],
    'current_report':'R98_CONTEXT_DATA_CHECKS.json','genuine_controls_and_context_pending':True,
    'changed_or_archived_files':changed})
print(json.dumps({'candidate':candidate,'context':fp(enc(current).encode()),'inverse_groups':len(ops),'reference_count':13,'current_actual_fields_null':True},indent=2))
