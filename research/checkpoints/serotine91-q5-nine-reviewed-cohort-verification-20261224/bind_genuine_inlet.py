"""Finalize the three-target proposal from Root's already-collected originals.

Only JSON, hashing, source parsing and receipt validation occur here. No generated
preparer/driver main, provider request, proof process, ref or acceptance action runs.
The separate binding config must identify Root's actual published custody commit.
"""
import argparse, ast, copy, hashlib, importlib.util, json, re, sys
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode=True
ROOT=Path(__file__).parent
FOUNDATION='P196.Foundations.LychrelDigitSums'
INLET='P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore'
DRAFT_SHA='9d091c0d05155c7d505d56d990cf8a827a8bb0cfcb6b827478eec6dfee71cdc4'
CUSTODY_SHA='2e824691d9ddab77bbd0bec59cf35900e5080226e20b28d6b155992e6b9a4543'
checks=[]
def check(name,value):
    if not value: raise AssertionError(name)
    checks.append(name)
def dump(value): return json.dumps(value,ensure_ascii=False,indent=2)+'\n'
def pin(raw):
    b=raw.encode() if isinstance(raw,str) else raw
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def item(raw): return dict(content=raw,**pin(raw))
def p3(row): return {key:row[key] for key in ('bytes','sha256','git_blob')}
def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    obj=importlib.util.module_from_spec(spec); spec.loader.exec_module(obj); return obj
def exact_commit(value): return isinstance(value,str) and re.fullmatch('[0-9a-f]{40}',value) is not None
def git_tree(files):
    root={}; records=[]
    for name,record in files.items():
        node=root; parts=name.split('/')
        for component in parts[:-1]: node=node.setdefault(component,{})
        node[parts[-1]]=record['git_blob']
    def visit(node,path):
        entries=[]
        for name,value in node.items():
            directory=isinstance(value,dict)
            sha=visit(value,path+name+'/') if directory else value
            entries.append((name+('/' if directory else ''),(b'40000' if directory else b'100644')+b' '+name.encode()+b'\0'+bytes.fromhex(sha)))
        body=b''.join(v for _,v in sorted(entries,key=lambda v:v[0].encode()))
        sha=hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
        records.append(dict(path=path.rstrip('/'),git_tree=sha,entry_count=len(entries)))
        return sha
    return visit(root,''),records

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--binding-config',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
check('fresh final output directory',not args.output.exists())
draft_raw=(ROOT/'completed_frozen/DRAFT_PACKET.json').read_text()
check('exact frozen 4c697 draft',pin(draft_raw)==dict(bytes=2371343,sha256=DRAFT_SHA,git_blob='4c6974f6795563d65b76dc541e09b31236d4d672'))
draft=json.loads(draft_raw); files=copy.deepcopy(draft['files']); old_files=copy.deepcopy(files)
check('exact known draft tree',git_tree(files)[0]=='d8a84e741760474415c29bc13a182410e609dd07')
files['history/unbound-draft/cohort_binding.py']=old_files['cohort_binding.py']
files['cohort_binding.py']=item((ROOT/'cohort_binding.py').read_text())
custody_raw=(ROOT/'ORIGINAL_INLET_R1_CUSTODY.json').read_text()
check('exact Root-collected custody',pin(custody_raw)==dict(bytes=2850539,sha256=CUSTODY_SHA,git_blob='76fcc0377875fda937144b1a2abea12960de920b'))
custody=json.loads(custody_raw)
config_raw=args.binding_config.read_text(); config=json.loads(config_raw)
check('Root publication config concrete',config['status']=='ROOT_PUBLISHED_ORIGINAL_INLET_R1_ACCEPTANCE')
check('actual commit and candidate syntax',exact_commit(config['carrier']) and exact_commit(config['source_candidate']))
check('actual candidate and original workflow',config['source_candidate']==custody['candidate']=='78ec6ae1df63807fca5860406eaccdb2e60c8632' and str(config['workflow_run'])==str(custody['run_id'])=='51895828876')
check('custody blob not misclassified as a commit',config['carrier'] not in ('76fcc0377875fda937144b1a2abea12960de920b','8b614f9374b8d41ec8998bad52a8afe2d48c1a2c'))
spec=json.loads(files['input.json']['content'])
adapter=load_module('cohort_binding_actual_data_only',ROOT/'cohort_binding.py')
engine_path=ROOT/'completed_frozen/payload/successor_gate.py'
engine=load_module('cohort_inherited_data_functions',engine_path)
check('native counter initially zero',engine.NATIVE_PROCESSES==0)
rolemap=json.loads((ROOT/'ORIGINAL_TRANSPORT_ROLE_MAP.json').read_text())['roles']
check('all sixteen binding descriptors concrete',set(config['files'])==set(adapter.REQUIRED))
material={}
for role in adapter.REQUIRED:
    descriptor=config['files'][role]
    if role=='root_acceptance':
        raw=Path(config['root_acceptance_local_path']).read_bytes()
    else:
        name=rolemap[role]
        raw=(ROOT/'original_inlet_r1'/name).read_bytes()
        check('actual original member descriptor '+role,descriptor['original_console_path']==name)
        check('actual original member carrier '+role,descriptor['commit']==config['carrier'])
        check('same collected raw member '+role,pin(raw)['bytes']==custody['files'][name]['bytes'] and pin(raw)['sha256']==custody['files'][name]['sha256'])
    check('actual immutable raw pin '+role,pin(raw)==p3(descriptor))
    path=PurePosixPath(descriptor['path'])
    check('actual safe carrier path '+role,not path.is_absolute() and '..' not in path.parts and path.as_posix()==descriptor['path'])
    material[role]=raw
check('actual original object Git identity',pin(material['object'])==dict(bytes=1894304,sha256='934795a59716e1f325895d37e8877b595a6cefe83385df0860790a5e363df961',git_blob='6bd16ab5d3df26adb5f903c02756ab459c520339'))
check('Root approval receipt JSON exact',json.loads(material['root_acceptance'])==config['root_acceptance_json'])
identity=copy.deepcopy(config['identity'])
check('actual accepted source/object identity',identity['source_sha256']=='db1c5a164ecd1182a227663e01001e26d5844847ba1fc7e149358e6374a58a86' and identity['object_sha256']==pin(material['object'])['sha256'] and identity['status']=='ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT')
bound=dict(status='ROOT_ACCEPTED_ORIGINAL_INLET_R1_FULL2',module=INLET,source_candidate=config['source_candidate'],carrier=config['carrier'],workflow_run=str(config['workflow_run']),original_imports=[FOUNDATION],original_endpoint_count=2,original_native_processes=3,native_reruns=0,identity=identity,object_bytes=len(material['object']),files=copy.deepcopy(config['files']),original_accepted_import=copy.deepcopy(config['root_acceptance_json']['entry']['accepted_import']),root_approval=dict(decision='ACCEPTED_ORIGINAL_FULL2',module=INLET,artifact=copy.deepcopy(config['files']['root_acceptance']),approval_binding=config['approval_binding']))
spec['status']='READY_WITH_GENUINE_INLET_R1'; spec['dependencies'][INLET]=identity; spec['accepted_inlet']=bound
expected_row=json.loads(files['inlet/EXPECTED_ROW.json']['content'])
original_require=adapter.require
receipt_checks=[]
def observed_require(value,message):
    original_require(value,message)
    receipt_checks.append(message)
adapter.require=observed_require
receipt=adapter.validate_inlet(spec,material,expected_row,engine.parse_axioms)
check('whole actual original receipt validator passed',receipt['status']=='EXACT_ORIGINAL_INLET_R1_FULL2_VALIDATED_COPY_ONLY')
check('data-only receipt validator left native counter zero',engine.NATIVE_PROCESSES==0)
prepared=json.loads(material['prepared_control']); run_control=custody['files']['r91-mirrored-inlet-run/control.json']['text'].encode()
check('different original encodings preserved',run_control!=material['prepared_control'])
check('all original control values equal',json.loads(run_control)==prepared)
check('exact ASCII run control reproduced',(json.dumps(prepared,indent=2)+'\n').encode()==run_control)

# Preserve historical drafts and Root's original evidence, without duplicating the old object.
for name in ('input.json','PREREQUISITES.json','README.md','AUTHOR_STATIC_CHECKS.json','payload_manifest.json'):
    files['history/unbound-draft/'+name]=old_files[name]
files['input.json']=item(dump(spec))
files['ORIGINAL_BINDING_CONFIG.json']=item(config_raw)
files['original-inlet-r1/ROOT_ACCEPTANCE.json']=item(material['root_acceptance'].decode())
files['original-inlet-r1/ROOT_CUSTODY_DESCRIPTOR.json']=item(dump(dict(schema='p196-genuine-inlet-original-custody-reference-v1',custody=pin(custody_raw),candidate=custody['candidate'],run_id=custody['run_id'],job_id=custody['job_id'],carrier=config['carrier'],original_log=custody['original_log'],provider_artifact_acquisitions=custody['provider_artifact_acquisitions'],explicitly_absent=custody['explicitly_absent'],root_binding_status=custody['original_binding_report']['status'],root_binding_checks=custody['original_binding_report']['checks_passed'],transport_roles=bound['files'],old_object_body_embedded_here=False)))
validation=dict(schema='p196-q5-nine-actual-inlet-receipt-validation-v1',status='PASS_GENUINE_ORIGINAL_FULL2_COPY_ONLY',custody=pin(custody_raw),original_candidate=custody['candidate'],original_run=str(custody['run_id']),carrier=config['carrier'],receipt=receipt,executed_validator=pin(files['cohort_binding.py']['content']),check_count=len(receipt_checks),checks=receipt_checks,root_decision_artifact=bound['files']['root_acceptance'],prepared_control=pin(material['prepared_control']),run_control=pin(run_control),controls_equal_as_json=True,controls_equal_as_bytes=False,exact_ascii_run_serialization=True,original_trace_present=False,original_stage_seconds=[json.loads(material[k])['seconds'] for k in ('compile','replay','audit_record')],original_object=pin(material['object']),this_program=dict(native_executions=0,provider_acquisitions=0,ref_changes=0,acceptance_publications=0,generated_preparer_main=False,generated_driver_main=False))
files['ORIGINAL_INLET_R1_VALIDATION.json']=item(dump(validation))
files['PREREQUISITES.json']=item(dump(dict(schema='p196-q5-nine-cohort-prerequisites-v1',status='GENUINE_INLET_R1_ACCEPTANCE_BOUND_READY_FOR_INDEPENDENT_CONTROLLER_REVIEW',accepted_inlet=bound,source_reviews=draft['source_authorities'],old_native_stages_in_this_cohort=0,authoritative_collector_and_approver='/root',interrupted_u4='OUT_OF_SCOPE_NO_RESTART_NO_TERMINAL_OUTCOME_INFERRED',remaining=['Independent current controller review','Concrete inactive candidate binding','Root sole final guards and activation'],activate=False)))
files['README.md']=item('''# Q5 and Nine reviewed cohort: final inactive proposal

The fixed topological order is Q5 incoming R1, Q5 center R1, then NineAdvance R1. Each new module has one complete literal endpoint audit and the same three native stages. The scope is three new modules, three endpoint types and nine new stages. Only Foundation and the genuinely accepted InletCore R1 are restored, giving closure five and zero old compilation or replay.

The exact Inlet source and object are bound to Root's original run 51895828876. Every original source, object, full2 audit, stage record, raw stage log, complete input context, runtime receipt and Root acceptance artifact is pinned. The data-only validator passes on those genuine bytes. Prepared and run controls have equal JSON values; their distinct UTF-8 and ASCII-escaped byte identities are preserved separately. The original missing trace remains explicitly absent.

All three new source packets and independent full1 reviews remain byte-identical to the draft. The whole native engine, runtime hydrator, source policy, per-target native-call block and fixed limits remain unchanged. Source and object restoration uses only immutable pinned Git blobs. The new workflow keeps explicit bash, read-only permissions, the established narrow runtime directory setup, exact console framing and complete original artifact preservation. It contains no acceptance publisher.

The old null-receipt draft is preserved under history and by its immutable full-packet pin. The current input and deterministic prepared control bind the actual accepted object. A generated driver or preparer main has not been run by the author. This is an inactive proposal; Root independently reviews the controller and alone owns publication, activation and original collection. The interrupted U4 is outside this scope and is not restarted.
''')

# Deterministically reconstruct the preparer's file map without fetching or staging old proofs.
prepared_files={}
def staged(name,raw):
    check('unique prepared path '+name,name not in prepared_files)
    prepared_files[name]={k:pin(raw)[k] for k in ('bytes','sha256')}
for name in ('q5_nine_cohort_gate.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py','cohort_binding.py'):
    staged(name,files[name]['content'])
for row in spec['modules']:
    short=row['module'].split('.')[-1]
    staged('work/'+row['module'].replace('.','/')+'.lean',files['sources/'+short+'.lean.txt']['content'])
    staged(row['audit_path'],files[row['audit_path']]['content'])
    for name in ('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json'):
        rel='targets/'+short+'/'+name
        staged('provenance/'+rel,files[rel]['content'])
origin=json.loads(files['FOUNDATION_ORIGIN.json']['content']); copied=[]
check('unchanged exact Foundation identity',origin['accepted_identity']==spec['dependencies'][FOUNDATION])
for suffix,key in (('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')):
    descriptor=origin['material'][suffix]
    check('unchanged Foundation original authority '+suffix,descriptor['commit']=='17b2cf7b36f12dc5536cda75ca7510ac842755c3' and descriptor['path'].endswith('P196/Foundations/LychrelDigitSums'+suffix) and descriptor['sha256']==origin['accepted_identity'][key])
    prepared_files['work/'+FOUNDATION.replace('.','/')+suffix]={k:descriptor[k] for k in ('bytes','sha256')}
    copied.append(dict(suffix=suffix,**p3(descriptor)))
for role,suffix in (('source','.lean'),('object','.olean')):
    staged('work/'+INLET.replace('.','/')+suffix,material[role])
for role,raw in material.items():
    if role not in ('source','object'): staged('provenance/inlet/'+role,raw)
for name in ('input.json','FOUNDATION_ORIGIN.json','inlet/EXPECTED_ROW.json'):
    staged('provenance/'+name,files[name]['content'])
staged('provenance/INLET_COPY_RECEIPT.json',dump(receipt))
foundation_receipt=dict(status='EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE',carrier=origin['carrier'],files=copied,native_processes=0,dependency_compilations=0,dependency_replays=0,provider_proof_archives_downloaded=0)
staged('provenance/FOUNDATION_COPY_RECEIPT.json',dump(foundation_receipt))
control=dict(schema='p196-r91-q5-nine-cohort-control-v1',status=spec['status'],modules=spec['modules'],dependencies=spec['dependencies'],accepted_inlet=bound,toolchain=spec['toolchain'],checker_commit=spec['checker_commit'],runtime=spec['runtime'],source_origins=spec['source_origins'],dependency_compilations=0,dependency_replays=0,files=dict(sorted(prepared_files.items())))
control_raw=dump(control); control_pin=pin(control_raw)
check('concrete control has no pending input','PENDING' not in repr(control))
check('exact two old dependencies',set(control['dependencies'])=={FOUNDATION,INLET})
check('exact requested current scope',len(control['modules'])==3 and draft['scope']==dict(new_module_count=3,new_endpoint_count=3,new_native_processes=9,old_module_count=2,old_native_processes=0,project_import_closure_count=5))
check('control below fixed console limit',control_pin['bytes']<=262144 and len(files['input.json']['content'].encode())<=262144)
check('old native zero throughout receipt',receipt['native_processes']==receipt['dependency_compilations']==receipt['dependency_replays']==0)
files['PREPARED_CONTROL_REPRODUCED.json']=item(control_raw)
files['PREPARATION_FILE_MAP.json']=item(dump(dict(status='DATA_ONLY_PIN_RECONSTRUCTION',files=control['files'],source_of_old_foundation_bytes='Original accepted immutable Git descriptors; not downloaded or rebuilt by this program',actual_old_inlet_material=pin(material['object']),generated_preparer_executed=False,native_executions=0,provider_requests=0)))

# Validate all target source/audit boundaries using the unchanged pure source policy.
policy=load_module('cohort_existing_source_policy',ROOT/'completed_frozen/payload/lean_source.py')
available={FOUNDATION,INLET}
for row in spec['modules']:
    short=row['module'].split('.')[-1]
    source=files['sources/'+short+'.lean.txt']['content'].encode()
    audit=files[row['audit_path']]['content'].encode()
    engine.validate_source(source,policy,row['imports'])
    engine.validate_source(audit,policy,[row['module']])
    check('actual pure source policy '+short,True)
    check('actual source and audit pins '+short,len(source)==row['source_bytes'] and pin(source)['sha256']==row['source_sha256'] and len(audit)==row['audit_bytes'] and pin(audit)['sha256']==row['audit_sha256'])
    check('complete literal full1 '+short,audit.decode()==row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+name+'\n' for name in row['endpoints']) and len(row['endpoints'])==len(row['type_examples'])==1)
    check('topological existing project imports '+short,set(m for m in row['imports'] if m.startswith('P196.'))<=available)
    available.add(row['module'])
check('full declared closure five',len(available)==5)
for name in ('q5_nine_cohort_gate.py','prepare_cohort.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py','export_console_evidence.py','save_job_outcomes.py','workflow.template.yml'):
    check('whole inherited draft control unchanged '+name,files[name]==old_files[name])
for name,record in files.items():
    if name.endswith('.py'):
        check('actual Python AST '+name,isinstance(ast.parse(record['content']),ast.Module))
native_driver=files['q5_nine_cohort_gate.py']['content']
native_start=native_driver.index('            before = h.NATIVE_PROCESSES')
native=native_driver[native_start:native_start+1015]
check('exact native block retained',pin(native)['sha256']=='8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224')
engine_text=files['successor_gate.py']['content']
tree_ast=ast.parse(engine_text)
run=next(n for n in tree_ast.body if isinstance(n,ast.FunctionDef) and n.name=='run_stage')
run_span=ast.get_source_segment(engine_text,run)+'\n'
check('exact run_stage retained',pin(run_span)==dict(bytes=2118,sha256='a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2',git_blob=pin(run_span)['git_blob']))
check('unchanged whole engine',pin(engine_text)['bytes']==29007 and pin(engine_text)['sha256']=='a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
check('data-only functions left native counter zero',engine.NATIVE_PROCESSES==0)
current_adapter=files['cohort_binding.py']['content']; original_adapter=old_files['cohort_binding.py']['content']
before={n.name:ast.get_source_segment(original_adapter,n) for n in ast.parse(original_adapter).body if isinstance(n,ast.FunctionDef)}
after={n.name:ast.get_source_segment(current_adapter,n) for n in ast.parse(current_adapter).body if isinstance(n,ast.FunctionDef)}
check('same receipt validator functions',set(before)==set(after))
for name in before:
    if name!='validate_inlet': check('unchanged receipt function '+name,before[name]==after[name])
check('only strengthened receipt function changes',before['validate_inlet']!=after['validate_inlet'])
files['FINAL_BINDING_DELTA.json']=item(dump(dict(schema='p196-q5-nine-real-receipt-binding-delta-v1',original_draft=pin(draft_raw),current_original_custody=pin(custody_raw),genuine_root_approval=pin(material['root_acceptance']),old_receipt_adapter=pin(original_adapter),current_receipt_adapter=pin(current_adapter),adapter_change='One exact published Root approval SHA and direct semantic comparison of its original source/object/full2 types/stages/axioms/import descriptor; original receipt guards remain.',whole_driver_preparer_native_runtime_exporter_template_unchanged=True,old_input_preserved='history/unbound-draft/input.json',no_original_proof_reexecution=True,no_original_provider_recollection=True,prepared_control=control_pin,root_published_carrier=config['carrier'])))

program=Path(__file__).read_text()
files['bind_genuine_inlet.py']=item(program)
files['build_actual_binding_config.py']=item((ROOT/'build_actual_binding_config.py').read_text())
files['extract_actual_inlet.py']=item((ROOT/'extract_actual_inlet.py').read_text())
files['ORIGINAL_EXTRACTION_REPORT.json']=item((ROOT/'ORIGINAL_EXTRACTION_REPORT.json').read_text())
report=dict(schema='p196-q5-nine-final-author-data-binding-checks-v1',status='PASS_ACTUAL_ORIGINAL_BINDINGS_AND_INACTIVE_CONTROLS',check_count=len(checks),checks=checks.copy(),original_receipt_check_count=len(receipt_checks),original_receipt_checks=receipt_checks,draft=pin(draft_raw),prior_draft_checks_retained_not_recounted=180,program=pin(program),root_custody=pin(custody_raw),root_approval=pin(material['root_acceptance']),current_receipt_adapter=pin(current_adapter),prepared_control=control_pin,scope=draft['scope'],roles=draft['roles'],generated_preparer_main=False,generated_driver_main=False,data_only_original_validator=True,pure_source_policy=True,python_ast=True,native_processes=0,old_native_processes=0,provider_requests=0,ref_changes=0,remaining=['Independent full current controller review','Concrete inactive candidate binding','Root sole final guards and activation'])
files['AUTHOR_STATIC_CHECKS.json']=item(dump(report))
manifest=dict(schema='p196-q5-nine-cohort-payload-v1',files={name:{k:row[k] for k in ('bytes','sha256')} for name,row in sorted(files.items()) if name!='payload_manifest.json'})
files['payload_manifest.json']=item(dump(manifest))
template=files['workflow.template.yml']['content']
workflow=template.replace('__PAYLOAD_MANIFEST_SHA256__',files['payload_manifest.json']['sha256']).replace('__PREPARED_CONTROL_SHA256__',control_pin['sha256'])
check('rendered workflow has no unresolved pins','__PAYLOAD_MANIFEST_SHA256__' not in workflow and '__PREPARED_CONTROL_SHA256__' not in workflow)
check('rendered workflow explicit bash','defaults:\n  run:\n    shell: bash\n' in workflow)
check('rendered workflow read-only permissions','permissions:\n  contents: read\n  actions: read\n' in workflow)
final_checks=[]
for name,record in files.items():
    if pin(record['content'])!=p3(record): raise AssertionError('Final exact member '+name)
    final_checks.append('Final exact member '+name)
if set(manifest['files'])|{'payload_manifest.json'}!=set(files): raise AssertionError('Final manifest membership')
final_checks.append('Final manifest membership')
for name,row in manifest['files'].items():
    if row!={k:pin(files[name]['content'])[k] for k in ('bytes','sha256')}: raise AssertionError('Final manifest pin '+name)
    final_checks.append('Final manifest pin '+name)
payload_tree,trees=git_tree(files)
changed=[name for name in old_files if files[name]!=old_files[name]]
added=[name for name in files if name not in old_files]
packet=dict(schema='p196-q5-nine-three-module-final-inactive-proposal-v1',status='READY_WITH_GENUINE_INLET_R1_PENDING_INDEPENDENT_CONTROLLER_REVIEW',repository=draft['repository'],directory=draft['directory'],branch=draft['branch'],workflow_path=draft['workflow_path'],driver=draft['driver'],scope=draft['scope'],files=files,payload_file_count=len(files),computed_payload_tree=payload_tree,computed_trees=trees,manifest=pin(files['payload_manifest.json']['content']),workflow=item(workflow),expected_prepared_control=control_pin,accepted_inlet=bound,candidate=None,proposed_primary_parent=config['carrier'],proposed_additional_commit_parents=[config['source_candidate']],branch_created=False,workflow_installed=False,activated=False,source_authorities=draft['source_authorities'],author_checks=report,render_checks=checks[report['check_count']:],final_file_checks=dict(status='PASS',check_count=len(final_checks),checks=final_checks),change_from_draft=dict(changed=changed,added=added,removed=[],prior=pin(draft_raw)),roles=draft['roles'],native_executions=0,old_native_executions=0,provider_proof_archives_acquired=0,limitations=report['remaining'])
args.output.mkdir()
for name,record in files.items():
    destination=args.output/'payload'/name; destination.parent.mkdir(parents=True,exist_ok=True); destination.write_text(record['content'])
final_raw=dump(packet)
(args.output/'FINAL_PROPOSAL.json').write_text(final_raw)
(args.output/'AUTHOR_FINAL_REPORT.json').write_text(dump(report))
(args.output/'PREPARED_CONTROL.json').write_text(control_raw)
(args.output/'workflow.yml').write_text(workflow)
total=len(checks)+len(receipt_checks)+len(final_checks)
summary=dict(status=packet['status'],current_executed_checks=total,static_and_data=len(checks),original_receipt=len(receipt_checks),final_file_bindings=len(final_checks),packet=pin(final_raw),payload_files=len(files),payload_tree=payload_tree,manifest=packet['manifest'],prepared_control=control_pin,workflow=pin(workflow),carrier=config['carrier'],scope=draft['scope'],changed=changed,added=added,native_processes=0,provider_requests=0)
(args.output/'FREEZE.json').write_text(dump(summary))
print(dump(summary))
