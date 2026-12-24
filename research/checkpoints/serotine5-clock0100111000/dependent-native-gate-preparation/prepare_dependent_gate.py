#!/usr/bin/env python3
"""Prepare two dependent certificates from the actual accepted ca25 controller."""
from pathlib import Path
import argparse,ast,difflib,hashlib,json,re,subprocess,sys,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'dependent-gate'
BASE=ROOT/'runs/51687621225/intake/original/checkout-controls'
BASE_WORKFLOW=ROOT/'native-gate/workflow.yml'
CARRIER_ROOT=ROOT/'runs/51687621225'
CARRIER_PATH='research/checkpoints/serotine5-prior11-firsthit/clock0100111000/accepted/run51687621225/dependency/clock0100111000-accepted-dependency.tar.gz'
PACKET_REL='research/ci/serotine5_rank_certificate/clock0100111000-dependent'
SOURCE_PREFIX='research/checkpoints/serotine5-clock0100111000/dependent-source-packet/'
FOUNDATION='P196.Foundations.LychrelDigitSums'
CLOCK='P196.Actual196NongrowthAdjacency.Clock0100111000Control'

def pin(path):
    raw=path.read_bytes()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
        'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def write(name,raw):
    path=OUT/name;path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream:stream.write(raw)

def save(name,value):write(name,(json.dumps(value,indent=2,sort_keys=True)+'\n').encode())

def replace_once(text,old,new):
    assert text.count(old)==1,(old[:100],text.count(old))
    return text.replace(old,new,1)

def function_text(text,name):
    node=next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name==name)
    return ast.get_source_segment(text,node)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--accepted-checkpoint',required=True)
    parser.add_argument('--incoming-source-sha',required=True)
    parser.add_argument('--incoming-audit-sha',required=True)
    parser.add_argument('--incoming-manifest-sha',required=True)
    args=parser.parse_args()
    assert re.fullmatch('[0-9a-f]{40}',args.accepted_checkpoint)
    assert all(re.fullmatch('[0-9a-f]{64}',value) for value in [args.incoming_source_sha,args.incoming_audit_sha,args.incoming_manifest_sha])
    assert not OUT.exists(),'Do not overwrite a dependent gate preparation'
    OUT.mkdir()
    target_specs=[
        ('additive','Clock0100111000ElevenControl','eleven_divisible_ordinary_control',
         'dbe4522eefd11f0ea854a766a2135fb8f32e4f04d35c5ab28da5cceb841deeec',
         '8d318b9d97437068c67bf272efcda687d8f3189643491dab8aa554b891cc1d9a'),
        ('incoming_nongrowth','Clock0100111000NongrowthPredecessor','nongrowing_predecessor_control',
         args.incoming_source_sha,args.incoming_audit_sha)]
    candidates=[];target_sources=[];source_manifests=[]
    for folder,short,endpoint,source_sha,audit_sha in target_specs:
        base=ROOT/folder;module='P196.Actual196NongrowthAdjacency.'+short
        source=base/('P196/Actual196NongrowthAdjacency/'+short+'.lean')
        audit=base/('audits/'+short+'.lean')
        manifest_path=base/'source_manifest.json'
        manifest=json.loads(manifest_path.read_bytes())
        if folder=='incoming_nongrowth':assert pin(manifest_path)['sha256']==args.incoming_manifest_sha
        assert manifest['module']==module and manifest['endpoints']==[module+'.'+endpoint]
        sp,ap=pin(source),pin(audit)
        assert sp['sha256']==source_sha and ap['sha256']==audit_sha
        imports=[part for line in source.read_text().splitlines() if re.match(r'^\s*import\s+',line) for part in line.split('--',1)[0].split()[1:]]
        assert imports==[CLOCK]
        candidate={'module':module,'source':SOURCE_PREFIX+'P196/Actual196NongrowthAdjacency/'+short+'.lean.txt',
            'sha256':source_sha,'bytes':sp['bytes'],'audit':{'path':'audits/'+short+'.lean','sha256':audit_sha,'bytes':ap['bytes']},
            'endpoints':[module+'.'+endpoint]}
        candidates.append(candidate);target_sources.append(source)
        source_manifests.append({'path':str(manifest_path),**pin(manifest_path)})
        write('source/'+short+'.lean.txt',source.read_bytes());write(candidate['audit']['path'],audit.read_bytes())
    carrier=CARRIER_ROOT/'clock0100111000-accepted-dependency.tar.gz'
    assert pin(carrier)=={'bytes':94407,'sha256':'732f7d9663e212ddbb3bab4a065b6f184e3a1cfa698c936b82cee3cf9e393369','git_blob':'9ec8d7059176013868e9dbfe26f0db3e6697da18'}
    transport=json.loads((CARRIER_ROOT/'clock_dependency_transport_manifest.json').read_bytes())
    primary_path=CARRIER_ROOT/'intake/original/proof/result.json'
    primary=json.loads(primary_path.read_bytes())
    assert pin(primary_path)['git_blob']=='79ec1f62a6eff86cefa5d9cc46dbd163aa62f022'
    old_accepted=json.loads((BASE/'accepted_inputs.json').read_bytes())
    foundation,=old_accepted['modules']
    def carrier_file(member):
        row=transport['files'][member]
        return {'carrier':'clock','member':member,'bytes':row['bytes'],'sha256':row['sha256']}
    assertions=[]
    for pointer,value in [('/status',primary['status']),('/source_commit',primary['source_commit']),
        ('/native_proof_invocations',3),('/expected_endpoint_count',2),('/old_dependency_builds',0),
        ('/old_dependency_replays',0),('/errors',[]),('/imports',primary['imports']),
        ('/accepted_targets',primary['accepted_targets']),('/original_receipt_git_blob','fe957dc781a172e73ced728f21e2f10a62d5a337')]:
        assertions.append({'pointer':pointer,'equals':value})
    stem=CLOCK.replace('.','/')
    clock_row={'module':CLOCK,'source':carrier_file(stem+'.lean'),'object':carrier_file(stem+'.olean'),
        'evidence':[{'file':carrier_file('proof/result.json'),'assertions':assertions}]}
    accepted={'schema':old_accepted['schema'],'provenance':{
        **old_accepted['provenance'],'accepted_clock_source_commit':'ca25a674b6f053c892d6c1a11317586d4a981bdf',
        'accepted_clock_workflow_run':51687621225,'accepted_clock_workflow_job':159777948626,
        'accepted_clock_artifact':17809692609,'accepted_clock_checkpoint':args.accepted_checkpoint,
        'accepted_clock_receipt_git_blob':'79ec1f62a6eff86cefa5d9cc46dbd163aa62f022',
        'accepted_clock_carrier_git_blob':'9ec8d7059176013868e9dbfe26f0db3e6697da18',
        'note':'Foundation retains its original source/object/trace/key. Clock retains the exact three-stage native receipt and has no synthetic trace or Lake key.'},
        'modules':[foundation,clock_row]}
    assert accepted['modules'][0]==foundation
    save('accepted_inputs.json',accepted)
    original=(BASE/'strict_gate.py').read_text()
    assert pin(BASE/'strict_gate.py')['sha256']=='14ec74ea3a8afb72315289264524de1124498ef07a738aa36cba7a238322ac29'
    controller=replace_once(original,'Finite clock0100111000 gate: one accepted import, one new module, two endpoints.',
        'Finite dependent clock gate: two accepted imports, two new modules, two endpoints.')
    node=next(n for n in ast.parse(controller).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='CANDIDATES' for t in n.targets))
    controller=replace_once(controller,ast.get_source_segment(controller,node),"CANDIDATES=json.loads(r'''"+json.dumps(candidates,separators=(',',':'))+"''')")
    controller=replace_once(controller,'FOUNDATION="P196.Foundations.LychrelDigitSums"',
        'FOUNDATION="P196.Foundations.LychrelDigitSums"\nCLOCK="P196.Actual196NongrowthAdjacency.Clock0100111000Control"\nCLOCK_RECEIPT="79ec1f62a6eff86cefa5d9cc46dbd163aa62f022"')
    controller=replace_once(controller,'"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4")}',
        '"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"),\n CLOCK:("7bab7f1ffb52281c693267d21ab3cd60f671c8361846209b240f3a7481fadeda",\n        "0a906f70b3bf2c74363165bc7925fd4ebedd0a932e90f58aa43a3f62f2e05104")}')
    clock_validator='''def clock_receipt(raw):
    blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\\0"+raw).hexdigest()
    if blob!=CLOCK_RECEIPT:return False
    need(len(raw)==7424 and sha(raw)=="56978eb873a25e17d6162d3a3986410a9defaba98fd81bff9826b175b85d05b1","Original Clock receipt identity")
    doc=js(raw)
    need(doc["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS" and
         doc["source_commit"]=="ca25a674b6f053c892d6c1a11317586d4a981bdf" and doc["errors"]==[],"Original Clock acceptance status/source")
    need(doc["inputs_sha256"]=="794683ca1ad1787e5d0694f2e65f8577784f7f6121cc173b78207532ec0f1210" and
         doc["controller_sha256"]=="14ec74ea3a8afb72315289264524de1124498ef07a738aa36cba7a238322ac29","Original Clock gate binding")
    need(doc["native_proof_invocations"]==3 and doc["expected_endpoint_count"]==2 and
         doc["old_dependency_builds"]==doc["old_dependency_replays"]==0 and
         doc["original_receipt_git_blob"]==ORIGINAL_RECEIPT,"Original Clock proof scope")
    need(set(doc["imports"])=={FOUNDATION},"Original Clock import scope")
    bound=doc["imports"][FOUNDATION]
    need((bound["source_sha256"],bound["object_sha256"])==EXPECTED_IMPORTS[FOUNDATION] and
         bound["trace_sha256"]==FOUNDATION_TRACE and bound["accepted_key"]==FOUNDATION_KEY,"Original Clock Foundation binding")
    expected_axioms={CLOCK+".ordinary_control":["propext","Quot.sound"],
                     CLOCK+".row_one_third_coefficient_eq_fourteen":["propext","Quot.sound"]}
    need(doc["axioms"]==expected_axioms,"Original Clock complete axiom audit")
    expected_target={"source_sha256":EXPECTED_IMPORTS[CLOCK][0],"object_sha256":EXPECTED_IMPORTS[CLOCK][1],
        "object_bytes":251744,"audit_source_sha256":"0d269683bddda9dc740fc6ba5c69994c0b7930bea479a95a804b5018ede65ae4",
        "axioms":expected_axioms,"status":"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"}
    need(doc["accepted_targets"]=={CLOCK:expected_target},"Original Clock accepted-target binding")
    records=doc["records"]
    need([r["stage"] for r in records]==["compile","replay","audit"],"Original Clock stage order")
    for r in records:
        need(r["module"]==CLOCK and r["status"]=="PASS" and r["exit_code"]==0 and
             r["timed_out"] is False and r["parent_reaped"] is True and r["process_group_gone"] is True,"Original Clock native outcome")
        need((r["source_sha256"],r["object_sha256"])==EXPECTED_IMPORTS[CLOCK] and r["object_bytes"]==251744 and
             r["audit_source_sha256"]==expected_target["audit_source_sha256"],"Original Clock source/object/audit identity")
        need(r["input_object_sha256"]==(None if r["stage"]=="compile" else EXPECTED_IMPORTS[CLOCK][1]),"Original Clock same-object binding")
    return True


'''
    controller=replace_once(controller,'def main():',clock_validator+'def main():')
    controller=replace_once(controller,
        'One clock0100111000 certificate; three new native stages only. Foundation is never built or replayed. P196 remains undecided.',
        'Two dependent clock certificates; six new native stages only. Foundation and Clock are never built or replayed. P196 remains undecided.')
    controller=replace_once(controller,'imported={};original_receipt_seen=False','imported={};original_receipt_seen=False;clock_receipt_seen=False')
    controller=replace_once(controller,'                    original_receipt_seen=original_receipt(eraw) or original_receipt_seen',
        '                    original_receipt_seen=original_receipt(eraw) or original_receipt_seen\n                    clock_receipt_seen=clock_receipt(eraw) or clock_receipt_seen')
    controller=replace_once(controller,'Exactly the accepted Foundation import is required','Exactly the accepted Foundation and Clock imports are required')
    controller=replace_once(controller,'        need(original_receipt_seen,"Exact original Foundation canonical report was not bound")',
        '        need(original_receipt_seen,"Exact original Foundation canonical report was not bound")\n        need(clock_receipt_seen,"Exact original Clock receipt was not bound")')
    controller=replace_once(controller,'        result["original_receipt_git_blob"]=ORIGINAL_RECEIPT',
        '        need(imported[CLOCK]["trace"] is None and imported[CLOCK]["accepted_key"] is None,"No synthetic Clock trace or Lake key")\n        result["original_receipt_git_blob"]=ORIGINAL_RECEIPT\n        result["accepted_clock_receipt_git_blob"]=CLOCK_RECEIPT')
    controller=replace_once(controller,'result["native_proof_invocations"]==3 and len(result["axioms"])==2',
        'result["native_proof_invocations"]==6 and len(result["axioms"])==2')
    ast.parse(controller)
    unchanged_functions=[n.name for n in ast.parse(original).body if isinstance(n,ast.FunctionDef) and n.name!='main']
    assert all(function_text(original,name)==function_text(controller,name) for name in unchanged_functions)
    begin='        need(all((a.lean,a.checker,a.runtime_receipt,a.expected_runtime_receipt))'
    ending='        snapshot();need(result["native_proof_invocations"]=='
    assert original[original.index(begin):original.index(ending)]==controller[controller.index(begin):controller.index(ending)]
    write('strict_gate.py',controller.encode())
    for name in ['runtime_setup.sh','lean_source.py']:write(name,(BASE/name).read_bytes())
    old_inputs=json.loads((BASE/'inputs.json').read_bytes())
    carriers={**old_inputs['carriers'],'clock':{'path':CARRIER_PATH,'bytes':94407,'sha256':pin(carrier)['sha256']}}
    inputs={**old_inputs,'source_checkpoint':args.accepted_checkpoint,'carriers':carriers,
        'accepted_clock_producer_commit':'ca25a674b6f053c892d6c1a11317586d4a981bdf',
        'accepted_clock_receipt_git_blob':'79ec1f62a6eff86cefa5d9cc46dbd163aa62f022',
        'import_manifests':[{'path':'accepted_inputs.json',**{k:pin(OUT/'accepted_inputs.json')[k] for k in ['bytes','sha256']}}],
        'control_files':{name:{k:pin(OUT/name)[k] for k in ['bytes','sha256']} for name in ['strict_gate.py','runtime_setup.sh','lean_source.py']}}
    save('inputs.json',inputs)
    workflow=BASE_WORKFLOW.read_text()
    assert pin(BASE_WORKFLOW)['sha256']=='8c42185c86b64b0d90906642223c086829f15212cb935919732053953c756079'
    workflow=replace_once(workflow,'name: serotine5 clock0100111000 certificate','name: serotine5 dependent clock certificates')
    workflow=workflow.replace('research/ci/serotine5_rank_certificate/clock0100111000',PACKET_REL)
    old_source="      - 'research/checkpoints/serotine5-clock0100111000/source-packet/P196/Actual196NongrowthAdjacency/Clock0100111000Control.lean.txt'"
    workflow=replace_once(workflow,old_source,'\n'.join("      - '"+row['source']+"'" for row in candidates))
    workflow=replace_once(workflow,'timeout-minutes: 140','timeout-minutes: 200')
    workflow=replace_once(workflow,'timeout-minutes: 65','timeout-minutes: 125')
    workflow=replace_once(workflow,'794683ca1ad1787e5d0694f2e65f8577784f7f6121cc173b78207532ec0f1210',pin(OUT/'inputs.json')['sha256'])
    workflow=replace_once(workflow,'Bind the accepted Foundation import without proof execution','Bind Foundation and accepted Clock without proof execution')
    workflow=replace_once(workflow,'Run exactly three new native stages','Run exactly six new native stages')
    workflow=workflow.replace("('serotine5-clock0100111000-'+token)","('serotine5-clock0100111000-dependent-'+token)")
    workflow=workflow.replace('serotine5-clock0100111000-${{ github.run_id }}-${{ github.run_attempt }}','serotine5-clock0100111000-dependent-${{ github.run_id }}-${{ github.run_attempt }}')
    write('workflow.yml',workflow.encode())
    syntax=(ROOT/'native-gate/check_syntax.py').read_text()
    syntax=replace_once(syntax,'len(candidates)==1 and sum(len(r["endpoints"]) for r in candidates)==2',
        'len(candidates)==2 and sum(len(r["endpoints"]) for r in candidates)==2')
    write('check_syntax.py',syntax.encode())
    diff=[]
    for name,old,new in [('strict_gate.py',original,controller),('accepted_inputs.json',(BASE/'accepted_inputs.json').read_text(),(OUT/'accepted_inputs.json').read_text()),
        ('inputs.json',(BASE/'inputs.json').read_text(),(OUT/'inputs.json').read_text()),('workflow.yml',BASE_WORKFLOW.read_text(),workflow)]:
        diff.extend(difflib.unified_diff(old.splitlines(keepends=True),new.splitlines(keepends=True),fromfile='accepted-ca25/'+name,tofile='dependent-clock/'+name))
    write('control_delta.patch',''.join(diff).encode())
    start=time.monotonic()
    proc=subprocess.run([sys.executable,str(OUT/'check_syntax.py')],capture_output=True,text=True,timeout=60)
    save('syntax_execution.json',{'schema':1,'argv':[sys.executable,str(OUT/'check_syntax.py')],
        'exit_code':proc.returncode,'seconds':time.monotonic()-start,'stdout':proc.stdout,'stderr':proc.stderr,
        'gate_calls':0,'runtime_calls':0,'compiler_calls':0,'checker_calls':0})
    assert proc.returncode==0,proc.stderr
    limits={'per_native_action':{'memory_bytes':8589934592,'cpu_seconds':1200,'wait_wall_seconds':1200,
        'termination_grace_seconds':5,'process_group_disappearance_poll_seconds':1,'cpu_affinity_count':1,'LEAN_NUM_THREADS':'1'},
        'native_processes':6,'stages_per_target':['compile','replay','audit'],'proof_step_minutes':125,'job_minutes':200,
        'runtime_setup_sha256':pin(OUT/'runtime_setup.sh')['sha256'],'runtime_setup_unchanged':True}
    scope={'schema':1,'status':'SOURCE_ONLY_NATIVE_ACCEPTANCE_PENDING','candidates':candidates,
        'full_literal_audits':{r['module']:(OUT/r['audit']['path']).read_text() for r in candidates},
        'passive_imports':[FOUNDATION,CLOCK],'source_manifests':source_manifests,'limits':limits,
        'accepted_clock_source_commit':'ca25a674b6f053c892d6c1a11317586d4a981bdf',
        'accepted_clock_checkpoint':args.accepted_checkpoint,'accepted_clock_carrier':{'path':CARRIER_PATH,**pin(carrier)},
        'accepted_clock_primary_receipt':pin(primary_path),'clock_trace':None,'clock_lake_accepted_key':None,
        'allowed_axioms':['propext','Classical.choice','Quot.sound'],
        'expected_evidence':{'terminal_status':'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS',
            'native_proof_invocations':6,'expected_endpoint_count':2,'same_object_per_target_across_stages':True,
            'literal_type_checks_per_target':1,'original_sources_objects_audits_logs_receipts_retained':True,
            'partial_or_failed_artifact_is_acceptance':False},
        'current_accepted_targets':{},'current_native_records':[],'held_copy_gate_and_diagnostic_unchanged':True}
    save('proof_scope.json',scope)
    prep={'schema':1,'status':'SOURCE_BINDINGS_AND_SYNTAX_PASS_INDEPENDENT_DELTA_REVIEW_PENDING',
        'baseline_source_commit':'ca25a674b6f053c892d6c1a11317586d4a981bdf','baseline_run':51687621225,
        'baseline_controller':pin(BASE/'strict_gate.py'),'baseline_workflow':pin(BASE_WORKFLOW),
        'unchanged_functions':unchanged_functions,'runtime_validation_and_native_proof_loop_byte_identical':True,
        'foundation_manifest_row_identical':True,'clock_carrier_reused_verbatim':True,
        'clock_original_primary_receipt_git_blob':'79ec1f62a6eff86cefa5d9cc46dbd163aa62f022',
        'source_manifests':source_manifests,'native_stage_count':6,'target_module_count':2,
        'audit_endpoint_count':2,'passive_import_count':2,'limits':limits,'syntax_execution_count':1,
        'preflight_binder_calls':0,'native_calls':0,'runtime_calls':0,'git_mutations':0,'workflow_activations':0,
        'held_copy_gate_and_diagnostic_unchanged':True,'preparer':pin(Path(__file__)),
        'preparation_arguments':vars(args)}
    save('preparation_receipt.json',prep)
    operational=['strict_gate.py','runtime_setup.sh','lean_source.py','accepted_inputs.json','inputs.json','workflow.yml','proof_scope.json']
    operational += [r['audit']['path'] for r in candidates]
    operational += ['source/'+r['module'].rsplit('.',1)[1]+'.lean.txt' for r in candidates]
    ready={'schema':1,'status':'FROZEN_DEPENDENT_NATIVE_EXECUTION_PENDING','parent_commit':None,
        'accepted_dependency_checkpoint':args.accepted_checkpoint,'existing_branch':'research/serotine5-rank-certificate',
        'workflow_path':'.github/workflows/research-serotine5-rank-certificate.yml','active_packet':PACKET_REL,
        'candidates':candidates,'scope':{'target_modules':2,'audit_endpoints':2,'native_stages':6,'passive_imports':2},
        'limits':limits,'files':{name:pin(OUT/name) for name in operational},'carriers':carriers,
        'independent_gate_delta_review':'PENDING','accepted_targets':{},'native_calls':0,'binder_calls':0,
        'runtime_calls':0,'remote_mutations':0,'root_owns_publication_and_activation':True,'p196_status':'UNDECIDED'}
    save('ready_packet.json',ready)
    publication={}
    for name in ['strict_gate.py','runtime_setup.sh','lean_source.py','accepted_inputs.json','inputs.json']+[r['audit']['path'] for r in candidates]:
        publication[PACKET_REL+'/'+name]={'local_path':str(OUT/name),**pin(OUT/name)}
    for candidate in candidates:
        local=OUT/('source/'+candidate['module'].rsplit('.',1)[1]+'.lean.txt')
        publication[candidate['source']]={'local_path':str(local),**pin(local)}
    publication['.github/workflows/research-serotine5-rank-certificate.yml']={'local_path':str(OUT/'workflow.yml'),**pin(OUT/'workflow.yml')}
    evidence='research/checkpoints/serotine5-clock0100111000/dependent-native-gate-preparation/'
    for name in ['ready_packet.json','proof_scope.json','preparation_receipt.json','control_delta.patch','check_syntax.py','syntax_receipt.json','syntax_execution.json']:
        publication[evidence+name]={'local_path':str(OUT/name),**pin(OUT/name)}
    for folder,short,*_ in target_specs:
        for name in ['source_manifest.json','independent_source_review.json']:
            local=ROOT/folder/name
            publication[evidence+short+'/'+name]={'local_path':str(local),**pin(local)}
    publication[evidence+'prepare_dependent_gate.py']={'local_path':str(Path(__file__)),**pin(Path(__file__))}
    save('publication_manifest.json',{'schema':1,'status':'SOURCE_ONLY_NO_REMOTE_ACTION','files':publication,
        'parent_commit':None,'accepted_dependency_checkpoint':args.accepted_checkpoint,
        'accepted_carriers_reused_verbatim':carriers,'held_copy_gate_and_diagnostic_unchanged':True})
    print(json.dumps({'status':ready['status'],'native_gate_directory':str(OUT),
        'ready_packet':pin(OUT/'ready_packet.json'),'publication_manifest':pin(OUT/'publication_manifest.json'),
        'inputs':pin(OUT/'inputs.json'),'controller':pin(OUT/'strict_gate.py'),'workflow':pin(OUT/'workflow.yml'),
        'native_calls':0,'binder_calls':0,'runtime_calls':0,'remote_mutations':0},sort_keys=True))

if __name__=='__main__':
    main()
