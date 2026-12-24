#!/usr/bin/env python3
"""Prepare one Foundation-only certificate gate from the accepted 5ff840 baseline."""
from pathlib import Path
import ast, difflib, hashlib, json, subprocess, sys, time

ROOT=Path(__file__).resolve().parent
RESEARCH=ROOT.parent
OUT=ROOT/'native-gate'
BASE=RESEARCH/'runs/51672522868/intake/original/checkout-controls'
BASE_WORKFLOW=RESEARCH/'gate/workflow.yml'
PACKET_REL='research/ci/serotine5_rank_certificate/clock0100111000'
SOURCE_REL='research/checkpoints/serotine5-clock0100111000/source-packet/P196/Actual196NongrowthAdjacency/Clock0100111000Control.lean.txt'
FOUNDATION='P196.Foundations.LychrelDigitSums'
MODULE='P196.Actual196NongrowthAdjacency.Clock0100111000Control'
EXPECTED_SOURCE='7bab7f1ffb52281c693267d21ab3cd60f671c8361846209b240f3a7481fadeda'
EXPECTED_AUDIT='0d269683bddda9dc740fc6ba5c69994c0b7930bea479a95a804b5018ede65ae4'

def pin(path):
    raw=path.read_bytes()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def write(name, raw):
    path=OUT/name;path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream:stream.write(raw)

def save(name, value):
    write(name,(json.dumps(value,indent=2,sort_keys=True)+'\n').encode())

def replace_once(text, old, new):
    assert text.count(old)==1, (old[:100],text.count(old))
    return text.replace(old,new,1)

def function_text(text,name):
    node=next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name==name)
    return ast.get_source_segment(text,node)

def main():
    assert not OUT.exists(), 'Do not overwrite an existing gate preparation'
    OUT.mkdir()
    manifest=json.loads((ROOT/'certificate_source_manifest.json').read_bytes())
    source=ROOT/'P196/Actual196NongrowthAdjacency/Clock0100111000Control.lean'
    audit=ROOT/'audits/Clock0100111000Control.lean'
    assert pin(source)['sha256']==EXPECTED_SOURCE and pin(source)['bytes']==9220
    assert pin(audit)['sha256']==EXPECTED_AUDIT and pin(audit)['bytes']==4985
    endpoints=[MODULE+'.ordinary_control',MODULE+'.row_one_third_coefficient_eq_fourteen']
    assert manifest['module']==MODULE and manifest['endpoints']==endpoints
    assert manifest['dependency']['module']==FOUNDATION
    assert manifest['actual196_membership_claim'] is False and manifest['all_width_claim'] is False
    candidate={'module':MODULE,'source':SOURCE_REL,'sha256':EXPECTED_SOURCE,'bytes':9220,
        'audit':{'path':'audits/Clock0100111000Control.lean','sha256':EXPECTED_AUDIT,'bytes':4985},
        'endpoints':endpoints}
    original=(BASE/'strict_gate.py').read_text()
    assert pin(BASE/'strict_gate.py')['sha256']=='5a4275ffe3049de5fe3b3207f0be492997fd3ef4dc891f71f62e0fc2d30a87f4'
    controller=replace_once(original,
        'Finite prior11 gate: two accepted imports, two new modules, four endpoints.',
        'Finite clock0100111000 gate: one accepted import, one new module, two endpoints.')
    node=next(n for n in ast.parse(controller).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='CANDIDATES' for t in n.targets))
    declaration=ast.get_source_segment(controller,node)
    controller=replace_once(controller,declaration,"CANDIDATES=json.loads(r'''"+json.dumps([candidate],separators=(',',':'))+"''')")
    start=controller.index('CONTROL="P196.')
    end=controller.index('FOUNDATION_TRACE=',start)
    controller=controller[:start]+'''ORIGINAL_RECEIPT="fe957dc781a172e73ced728f21e2f10a62d5a337"
EXPECTED_IMPORTS={
 FOUNDATION:("ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
             "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4")}
'''+controller[end:]
    old_receipt=function_text(controller,'original_receipt')
    new_receipt='''def original_receipt(raw):
    blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\\0"+raw).hexdigest()
    if blob!=ORIGINAL_RECEIPT:return False
    doc=js(raw)
    need(sha(raw)=="8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",
         "Original canonical report identity mismatch")
    need(doc["status"]=="passed" and doc["errors"]==[] and doc["toolchain"]==TOOLCHAIN and
         doc["source_commit"]=="92af573a93dc23479019fd189ca711318fb086a1",
         "Original canonical report acceptance mismatch")
    need(doc["verification_script_sha256"]=="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9" and
         doc["verification_support_sha256"]["lean_source.py"]==POLICY_SHA,
         "Original canonical verifier identity mismatch")
    need(all(doc["phases"][stage]["status"]=="passed" for stage in ("rules","build","kernel_replay","axioms")) and
         doc["phases"]["kernel_replay"]["incomplete_count"]==0,
         "Original canonical phases incomplete")
    need(set(doc["allowed_axioms"])==ALLOWED and
         doc["source_modules_sha256"][FOUNDATION]==EXPECTED_IMPORTS[FOUNDATION][0] and
         doc["phases"]["kernel_replay"]["accepted_module_keys"][FOUNDATION]==FOUNDATION_KEY,
         "Original Foundation report binding mismatch")
    return True'''
    controller=replace_once(controller,old_receipt,new_receipt)
    controller=replace_once(controller,'"expected_endpoint_count":4','"expected_endpoint_count":2')
    controller=replace_once(controller,
        'Two prior11 controls; six new native stages only. Accepted imports are never built or replayed. P196 remains undecided.',
        'One clock0100111000 certificate; three new native stages only. Foundation is never built or replayed. P196 remains undecided.')
    controller=replace_once(controller,'Exactly the two accepted imports are required','Exactly the accepted Foundation import is required')
    controller=replace_once(controller,'Exact original Control receipt was not bound','Exact original Foundation canonical report was not bound')
    controller=replace_once(controller,
        '        need(imported[CONTROL]["trace"] is None and imported[CONTROL]["accepted_key"] is None,\n             "Unexpected synthetic Control cache record")\n','')
    controller=replace_once(controller,'result["native_proof_invocations"]==6 and len(result["axioms"])==4',
        'result["native_proof_invocations"]==3 and len(result["axioms"])==2')
    ast.parse(controller)
    unchanged_functions=[n.name for n in ast.parse(original).body if isinstance(n,ast.FunctionDef) and n.name not in ['original_receipt','main']]
    assert all(function_text(controller,name)==function_text(original,name) for name in unchanged_functions)
    assert 'CONTROL' not in {n.id for n in ast.walk(ast.parse(controller)) if isinstance(n,ast.Name)}
    old_runtime_start=original.index('        need(all((a.lean,a.checker,a.runtime_receipt,a.expected_runtime_receipt))')
    new_runtime_start=controller.index('        need(all((a.lean,a.checker,a.runtime_receipt,a.expected_runtime_receipt))')
    old_runtime_end=original.index('        snapshot();need(result["native_proof_invocations"]==6',old_runtime_start)
    new_runtime_end=controller.index('        snapshot();need(result["native_proof_invocations"]==3',new_runtime_start)
    assert original[old_runtime_start:old_runtime_end]==controller[new_runtime_start:new_runtime_end]
    write('strict_gate.py',controller.encode())
    for name in ['runtime_setup.sh','lean_source.py']:write(name,(BASE/name).read_bytes())
    write(candidate['audit']['path'],audit.read_bytes())
    write('source/Clock0100111000Control.lean.txt',source.read_bytes())
    write('certificate_source_manifest.json',(ROOT/'certificate_source_manifest.json').read_bytes())
    old_imports=json.loads((BASE/'accepted_inputs.json').read_bytes())
    foundation,=[r for r in old_imports['modules'] if r['module']==FOUNDATION]
    accepted={'schema':old_imports['schema'],'provenance':{
        'original_foundation_source_commit':'92af573a93dc23479019fd189ca711318fb086a1',
        'original_canonical_report_git_blob':'fe957dc781a172e73ced728f21e2f10a62d5a337',
        'original_canonical_report_sha256':'8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d',
        'original_carrier_checkpoint':'f98bf49ee17b27b43eac1abc5da8835ca7191971',
        'original_carrier_git_blob':'fabfc5d80648ca37d934cafa5739c5c0956d3c42',
        'accepted_dependency_builds_requested':0,'accepted_dependency_replays_requested':0,
        'note':'Only the authentic Foundation source/object/trace is selected from the unchanged original carrier; its historical report/key is preserved.'},
        'modules':[foundation]}
    assert accepted['modules'][0]==foundation
    save('accepted_inputs.json',accepted)
    old_inputs=json.loads((BASE/'inputs.json').read_bytes())
    inputs={**old_inputs,'source_checkpoint':'f98bf49ee17b27b43eac1abc5da8835ca7191971',
        'import_manifests':[{'path':'accepted_inputs.json',**{k:pin(OUT/'accepted_inputs.json')[k] for k in ['bytes','sha256']}}],
        'control_files':{name:{k:pin(OUT/name)[k] for k in ['bytes','sha256']} for name in ['strict_gate.py','runtime_setup.sh','lean_source.py']}}
    assert inputs['carriers']==old_inputs['carriers']
    save('inputs.json',inputs)
    workflow=BASE_WORKFLOW.read_text()
    assert pin(BASE_WORKFLOW)['sha256']=='7ae97ec1f8ca1d7a443639e6febf2d13dfd9f3a5802be992dc264d4337cfe7a2'
    workflow=replace_once(workflow,'name: serotine5 prior11 first-hit controls','name: serotine5 clock0100111000 certificate')
    workflow=workflow.replace('research/ci/serotine5_rank_certificate/prior11',PACKET_REL)
    workflow=replace_once(workflow,"research/checkpoints/serotine5-prior11-firsthit/source-packet/P196/Actual196NongrowthAdjacency/PriorEleven*.lean.txt",SOURCE_REL)
    workflow=replace_once(workflow,'timeout-minutes: 190','timeout-minutes: 140')
    workflow=replace_once(workflow,'timeout-minutes: 125','timeout-minutes: 65')
    workflow=replace_once(workflow,'7f00e3d9026e35cdde1b2d9b15d7f415387d24270ebdb155b81e6e269f247347',pin(OUT/'inputs.json')['sha256'])
    workflow=replace_once(workflow,'Bind two accepted imports without proof execution','Bind the accepted Foundation import without proof execution')
    workflow=replace_once(workflow,'Run exactly six new native stages','Run exactly three new native stages')
    workflow=workflow.replace("('serotine5-prior11-'+token)","('serotine5-clock0100111000-'+token)")
    workflow=workflow.replace('serotine5-prior11-${{ github.run_id }}-${{ github.run_attempt }}','serotine5-clock0100111000-${{ github.run_id }}-${{ github.run_attempt }}')
    write('workflow.yml',workflow.encode())
    syntax=(RESEARCH/'next-gate/check_syntax.py').read_text()
    syntax=replace_once(syntax,'len(candidates)==2 and sum(len(r["endpoints"]) for r in candidates)==4',
        'len(candidates)==1 and sum(len(r["endpoints"]) for r in candidates)==2')
    write('check_syntax.py',syntax.encode())
    diff=[]
    for name,old,new in [('strict_gate.py',original,controller),('accepted_inputs.json',(BASE/'accepted_inputs.json').read_text(),(OUT/'accepted_inputs.json').read_text()),
        ('inputs.json',(BASE/'inputs.json').read_text(),(OUT/'inputs.json').read_text()),('workflow.yml',BASE_WORKFLOW.read_text(),workflow)]:
        diff.extend(difflib.unified_diff(old.splitlines(keepends=True),new.splitlines(keepends=True),fromfile='accepted-5ff840/'+name,tofile='clock0100111000/'+name))
    write('control_delta.patch',''.join(diff).encode())
    start=time.monotonic()
    proc=subprocess.run([sys.executable,str(OUT/'check_syntax.py')],capture_output=True,text=True,timeout=60)
    save('syntax_execution.json',{'schema':1,'argv':[sys.executable,str(OUT/'check_syntax.py')],
        'exit_code':proc.returncode,'seconds':time.monotonic()-start,'stdout':proc.stdout,'stderr':proc.stderr,
        'gate_calls':0,'runtime_calls':0,'compiler_calls':0,'checker_calls':0})
    assert proc.returncode==0,proc.stderr
    limits={'per_native_action':{'memory_bytes':8589934592,'cpu_seconds':1200,'wait_wall_seconds':1200,
        'termination_grace_seconds':5,'process_group_disappearance_poll_seconds':1,'cpu_affinity_count':1,'LEAN_NUM_THREADS':'1'},
        'native_processes':3,'native_stage_order':['compile','replay','audit'],'proof_step_minutes':65,'job_minutes':140,
        'runtime_setup_sha256':pin(OUT/'runtime_setup.sh')['sha256'],'runtime_setup_unchanged':True}
    scope={'schema':1,'status':'SOURCE_ONLY_NATIVE_ACCEPTANCE_PENDING','target_module':MODULE,
        'candidate':candidate,'full_literal_audit':audit.read_text(),'passive_imports':[FOUNDATION],
        'mathematical_scope':manifest,'limits':limits,'allowed_axioms':['propext','Classical.choice','Quot.sound'],
        'expected_evidence':{'terminal_status':'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS',
            'native_proof_invocations':3,'expected_endpoint_count':2,'same_object_across_stages':True,
            'complete_stage_records':['compile','replay','audit'],'literal_type_checks':2,
            'axiom_endpoints':endpoints,'original_sources_objects_audits_logs_receipts_retained':True,
            'partial_or_failed_artifact_is_acceptance':False,'new_trace_or_lake_key':None},
        'current_accepted_object':None,'current_native_records':[],'copy_gate_hold_unchanged':True}
    save('proof_scope.json',scope)
    prep={'schema':1,'status':'SOURCE_BINDINGS_AND_SYNTAX_PASS_INDEPENDENT_SCOPE_REVIEW_PENDING',
        'baseline_source_commit':'5ff8402188a34b0a00ea4d8a0f5868776bb6bab0','baseline_run':51672522868,
        'baseline_controller':pin(BASE/'strict_gate.py'),'baseline_workflow':pin(BASE_WORKFLOW),
        'same_495239_runtime_and_policy':True,'unchanged_functions':unchanged_functions,
        'runtime_validation_and_native_proof_loop_byte_identical':True,'foundation_manifest_row_identical':True,
        'candidate_manifest':pin(ROOT/'certificate_source_manifest.json'),
        'native_stage_count':3,'target_module_count':1,'audit_endpoint_count':2,'passive_import_count':1,
        'limits':limits,'syntax_execution_count':1,'preflight_binder_calls':0,'native_calls':0,
        'runtime_calls':0,'git_mutations':0,'workflow_activations':0,'copy_gate_hold_unchanged':True}
    save('preparation_receipt.json',prep)
    operational=['strict_gate.py','runtime_setup.sh','lean_source.py','accepted_inputs.json','inputs.json','workflow.yml',
        'audits/Clock0100111000Control.lean','source/Clock0100111000Control.lean.txt','proof_scope.json']
    ready={'schema':1,'status':'FROZEN_NATIVE_EXECUTION_PENDING','parent_commit':None,
        'existing_branch':'research/serotine5-rank-certificate','workflow_path':'.github/workflows/research-serotine5-rank-certificate.yml',
        'active_packet':PACKET_REL,'candidates':[candidate],'scope':{'target_modules':1,'audit_endpoints':2,'native_stages':3,'passive_imports':1},
        'limits':limits,'files':{name:pin(OUT/name) for name in operational},
        'original_carrier':{'git_blob':'fabfc5d80648ca37d934cafa5739c5c0956d3c42',**old_inputs['carriers']['r93']},
        'source_review':'PENDING_SEPARATE_FORMALIZER_REVIEW','gate_scope_review':'PENDING',
        'accepted_object':None,'native_calls':0,'binder_calls':0,'runtime_calls':0,'remote_mutations':0,
        'root_owns_publication_and_activation':True,'p196_status':'UNDECIDED'}
    save('ready_packet.json',ready)
    publication={}
    for name in ['strict_gate.py','runtime_setup.sh','lean_source.py','accepted_inputs.json','inputs.json','audits/Clock0100111000Control.lean']:
        publication[PACKET_REL+'/'+name]={'local_path':str(OUT/name),**pin(OUT/name)}
    publication[SOURCE_REL]={'local_path':str(OUT/'source/Clock0100111000Control.lean.txt'),**pin(OUT/'source/Clock0100111000Control.lean.txt')}
    publication['.github/workflows/research-serotine5-rank-certificate.yml']={'local_path':str(OUT/'workflow.yml'),**pin(OUT/'workflow.yml')}
    evidence='research/checkpoints/serotine5-clock0100111000/native-gate-preparation/'
    for name in ['ready_packet.json','proof_scope.json','preparation_receipt.json','control_delta.patch',
        'check_syntax.py','syntax_receipt.json','syntax_execution.json','certificate_source_manifest.json']:
        publication[evidence+name]={'local_path':str(OUT/name),**pin(OUT/name)}
    publication[evidence+'prepare_native_gate.py']={'local_path':str(Path(__file__)),**pin(Path(__file__))}
    save('publication_manifest.json',{'schema':1,'status':'SOURCE_ONLY_NO_REMOTE_ACTION','files':publication,
        'parent_commit':None,'accepted_carrier_reused_verbatim':old_inputs['carriers']['r93'],'copy_gate_hold_unchanged':True})
    print(json.dumps({'status':ready['status'],'native_gate_directory':str(OUT),
        'ready_packet':pin(OUT/'ready_packet.json'),'publication_manifest':pin(OUT/'publication_manifest.json'),
        'inputs':pin(OUT/'inputs.json'),'controller':pin(OUT/'strict_gate.py'),'workflow':pin(OUT/'workflow.yml'),
        'native_calls':0,'binder_calls':0,'runtime_calls':0,'remote_mutations':0},sort_keys=True))

if __name__=='__main__':
    main()
