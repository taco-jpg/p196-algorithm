"""Construct and statically verify an inactive three-module cohort; no native/provider calls."""
import ast, copy, hashlib, importlib.util, json, re
from pathlib import Path
ROOT=Path(__file__).parent
data=json.loads((ROOT/'INPUTS.json').read_text()); baseline=data['baseline_packet']; old=baseline['files']; targets=data['targets']
checks=[]
def check(n,v):
    if not v: raise AssertionError(n)
    checks.append(n)
def dump(v): return json.dumps(v,ensure_ascii=False,indent=2)+'\n'
def pin(s):
    b=s.encode() if isinstance(s,str) else s
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def item(s): return dict(content=s,**pin(s))
def p3(v): return {k:v[k] for k in ('bytes','sha256','git_blob')}
def git_tree(files):
    root={}; records=[]
    for path,v in files.items():
        node=root; pieces=path.split('/')
        for piece in pieces[:-1]: node=node.setdefault(piece,{})
        node[pieces[-1]]=v['git_blob']
    def visit(node,path):
        entries=[]
        for name,value in node.items():
            directory=isinstance(value,dict); sha=visit(value,path+name+'/') if directory else value
            entries.append((name+('/' if directory else ''),(b'40000' if directory else b'100644')+b' '+name.encode()+b'\0'+bytes.fromhex(sha)))
        body=b''.join(v for _,v in sorted(entries,key=lambda x:x[0].encode())); sha=hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
        records.append(dict(path=path.rstrip('/'),git_tree=sha,entry_count=len(entries))); return sha
    return visit(root,''),records
FOUNDATION='P196.Foundations.LychrelDigitSums'; INLET='P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore'
MODULES=[t['metadata']['module'] for t in targets]
DIRECTORY='research/checkpoints/serotine91-q5-nine-reviewed-cohort-verification-20261224'
BRANCH='research/serotine91-q5-nine-reviewed-cohort-verify-20261224'
WORKFLOW='.github/workflows/serotine91-q5-nine-reviewed-cohort.yml'
source_origins={}; rows=[]; files={}
for t in targets:
    md=t['metadata']; module=md['module']; short=module.split('.')[-1]
    for key in ('source','audit','packet','review'):
        raw=t[key+'_raw']; check(short+' exact '+key,pin(raw)==t[key])
    review=json.loads(t['review_raw'])
    for kind in ('source','audit'): check(short+' current reviewed '+kind,all(review[kind][k]==t[kind][k] for k in ('bytes','sha256','git_blob')))
    imports=re.findall(r'^import\s+(\S+)$',t['source_raw'],re.M)
    if 'imports' in md: check(short+' exact metadata imports',imports==md['imports'])
    check(short+' full1 metadata',len(md['endpoints'])==len(md['type_examples'])==1 and md['audit_layout']=='batched')
    check(short+' entire literal full1 audit',t['audit_raw']==md['audit_header']+'\n'.join(md['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in md['endpoints']))
    origin=dict(kind='EXACT_IMMUTABLE_REPAIRED_SOURCE_PACKET_WITH_INDEPENDENT_FULL1_REVIEW',packet_blob=t['packet']['git_blob'],packet_bytes=t['packet']['bytes'],packet_sha256=t['packet']['sha256'],review_blob=t['review']['git_blob'],review_bytes=t['review']['bytes'],review_sha256=t['review']['sha256'],source_blob=t['source']['git_blob'],audit_blob=t['audit']['git_blob'],source_owner_commit=None)
    source_origins[module]=origin
    row=dict(module=module,source_sha256=t['source']['sha256'],source_bytes=t['source']['bytes'],original_source_commit=None,source_origin=origin,imports=imports,endpoints=md['endpoints'],audit_path='audits/'+short+'.lean.txt',type_examples=md['type_examples'],audit_header=md['audit_header'],audit_layout=md['audit_layout'],audit_bytes=t['audit']['bytes'],audit_sha256=t['audit']['sha256'])
    rows.append(row); files['sources/'+short+'.lean.txt']=item(t['source_raw']); files[row['audit_path']]=item(t['audit_raw'])
    for name,key in [('SOURCE_PACKET.json','packet_raw'),('ENDPOINTS.json','metadata_raw'),('support_source_review.json','review_raw')]: files['targets/'+short+'/'+name]=item(t[key])
available={FOUNDATION,INLET}
for row in rows:
    check(row['module']+' topological existing import closure',set(row['imports'])<=available); available.add(row['module'])
check('exact five-module reachable inventory',len(available)==5)
base_input=json.loads(old['input.json']['content'])
spec=dict(schema='p196-r91-q5-nine-cohort-input-v1',status='DRAFT_PENDING_GENUINE_INLET_R1',expected_branch=BRANCH,modules=rows,dependencies={FOUNDATION:base_input['dependencies'][FOUNDATION],INLET:None},accepted_inlet=None,source_origins=source_origins,toolchain=base_input['toolchain'],checker_commit=base_input['checker_commit'],runtime=base_input['runtime'],scope=dict(new_module_count=3,new_endpoint_count=3,new_native_processes=9,old_module_count=2,old_native_processes=0,project_import_closure_count=5))
files['input.json']=item(dump(spec)); files['FOUNDATION_ORIGIN.json']=old['FOUNDATION_ORIGIN.json']; files['inlet/EXPECTED_ROW.json']=item(dump(base_input['module']))
for name in ('successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'): files[name]=old[name]
files['prepare_cohort.py']=item((ROOT/'prepare_cohort.py').read_text()); files['cohort_binding.py']=item((ROOT/'cohort_binding.py').read_text())
driver=old['mirrored_inlet_core_gate.py']['content']; replacements=[]
def replace(a,b,count=1):
    global driver
    check('driver exact replacement '+str(len(replacements)),driver.count(a)==count)
    driver=driver.replace(a,b); replacements.append(dict(before=a,after=b,count=count))
replace('MODULES = ["'+INLET+'"]','MODULES = '+json.dumps(MODULES))
replace('COUNTS = [2]','COUNTS = [1, 1, 1]')
replace('BRANCH = "'+baseline['branch']+'"','BRANCH = "'+BRANCH+'"')
replace('SOURCE_PACKET = "377e30c65a956d64fcc6db3d93454d0e8b3a7d91"\nSOURCE_REVIEW = "7f52d3624c9c85e3f84ca5c0182809b433afc97d"','INLET = "'+INLET+'"\nSOURCE_AUTHORITIES = '+repr({m:{'packet_blob':o['packet_blob'],'review_blob':o['review_blob']} for m,o in source_origins.items()}))
replace('GROUPS = ["five_four_mirrored_inlet_core2"]','GROUPS = ["five_four_five_incoming_core1", "five_four_five_center_gap1", "five_four_mirrored_nine_advance1"]')
old_scope='One new Foundation-only physical core, two complete imported endpoint types and three new proof stages. The exact accepted Foundation source/object/trace are copied from original carrier17b2cf with zero old compilation or replay. Root alone collects and publishes original outcomes.'
scopes=['New Q5 incoming R1 full1, copied accepted Foundation and InletCore; zero old native.','New Q5 center R1 full1, using the SAME new incoming object accepted earlier in this original cohort; zero old native.','New NineAdvance R1 full1, using the exact original accepted InletCore R1 object; zero old native.']
replace('SCOPES = ["'+old_scope+'"]','SCOPES = '+json.dumps(scopes))
replace('"mirrored_inlet_core_gate.py"','"q5_nine_cohort_gate.py"')
replace('Exactly one new mirrored-inlet core required','Exactly the three frozen new cohort modules required')
replace('["batched"] * 1','["batched"] * 3')
replace('p196-r91-five-four-mirrored-inlet-core-control-v1','p196-r91-q5-nine-cohort-control-v1')
replace('''    h.require(set(control["dependencies"]) == {FOUNDATION}
              and len(control["dependencies"]) == 1,
              "Only the exact accepted Foundation may be staged")''','''    h.require(set(control["dependencies"]) == {FOUNDATION, INLET}
              and len(control["dependencies"]) == 2,
              "Only exact accepted Foundation and InletCore may be staged")''')
replace('''    h.require(control["source_origin"]["packet_blob"] == SOURCE_PACKET
              and control["source_origin"]["review_blob"] == SOURCE_REVIEW,
              "Exact source packet and independent full2 review required")''','''    h.require(set(control["source_origins"]) == set(MODULES), "All three exact source authorities required")
    for name in MODULES:
        h.require(all(control["source_origins"][name][key] == value
                      for key, value in SOURCE_AUTHORITIES[name].items()), "Exact new source/review authority differs")
    adapter = load("r91_cohort_copy_only_binding", packet / "cohort_binding.py")
    bound = adapter.require_ready(control)
    h.require(control["dependencies"][INLET] == bound["identity"], "Original accepted Inlet identity differs")
    material = {}
    for role in adapter.REQUIRED:
        if role in {"source", "object"}:
            suffix = ".lean" if role == "source" else ".olean"
            path = packet / "work" / (INLET.replace(".", "/") + suffix)
        else:
            path = packet / "provenance/inlet" / role
        material[role] = path.read_bytes()
    expected_inlet = json.loads((packet / "provenance/inlet/EXPECTED_ROW.json").read_text())
    adapter.validate_inlet(control, material, expected_inlet, h.parse_axioms)''')
replace('len(endpoints) == len(set(endpoints)) == 2, "Exactly two distinct endpoints required"','len(endpoints) == len(set(endpoints)) == 3, "Exactly three distinct endpoints required"')
replace('row["source_origin"] == control["source_origin"]','row["source_origin"] == control["source_origins"][name]')
replace('''    h.require(closure == set(sources) == set(MODULES) | {FOUNDATION}
              and len(closure) == 2, "Exact one-new/one-old reachable closure differs")''','''    h.require(closure == set(sources) == set(MODULES) | {FOUNDATION, INLET}
              and len(closure) == 5, "Exact three-new/two-old reachable closure differs")''')
replace('h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"','h.NATIVE_PROCESSES == 9, "Exactly nine new native proof stages required"')
replace('"ONE_MODULE_TWO_ENDPOINTS_PASS"','"THREE_MODULES_THREE_ENDPOINTS_PASS"',2)
replace('"native_processes": 3','"native_processes": 9')
replace(old_scope,'Three new reviewed targets in fixed order, three complete endpoint audits and nine new stages. Exact original Foundation and accepted InletCore are copied with zero old native. Each later target is blocked if an earlier target fails; complete original partial outcomes remain preserved.')
files['q5_nine_cohort_gate.py']=item(driver)

template=old['workflow.template.yml']['content']; workflow_replacements=[]
def wr(a,b,count=None):
    global template
    found=template.count(a); check('workflow replacement '+str(len(workflow_replacements)),found>0 and (count is None or found==count))
    template=template.replace(a,b); workflow_replacements.append(dict(before=a,after=b,count=found))
wr('Serotine91 Five Four Mirrored Inlet Core','Serotine91 Q5 and Nine Reviewed Cohort',1)
wr(baseline['directory'],DIRECTORY); wr(baseline['branch'],BRANCH)
wr(baseline['workflow_path'],WORKFLOW)
wr('serotine91-five-four-mirrored-inlet-core','serotine91-q5-nine-reviewed-cohort')
wr('prepare_packet.py','prepare_cohort.py'); wr('mirrored_inlet_core_gate.py','q5_nine_cohort_gate.py')
wr('r91-mirrored-inlet','r91-q5-nine-cohort')
wr('Copy only pinned Foundation Git blobs and prepare the new full2 core','Validate and copy genuine Foundation and Inlet receipts then prepare three new full1 targets',1)
wr('Compile the new core replay the same object and audit both complete types','Compile three new targets replay each same object and audit each complete endpoint',1)
files['workflow.template.yml']=item(template)
outcomes=old['save_job_outcomes.py']['content'].replace('p196-mirrored-inlet-original-job-outcomes-v1','p196-q5-nine-cohort-original-job-outcomes-v1')
files['save_job_outcomes.py']=item(outcomes)
exporter=old['export_console_evidence.py']['content']; begin=exporter.index('ALLOWLIST = ('); end=exporter.index('\n\n\ndef sha256',begin)
p='r91-q5-nine-cohort'; allow=[(p+'-prepare/preparation.json',131072),(p+'-prepare/packet/control.json',262144),(p+'-prepare/packet/provenance/input.json',262144),(p+'-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json',65536),(p+'-prepare/packet/provenance/FOUNDATION_ORIGIN.json',65536),(p+'-prepare/packet/provenance/INLET_COPY_RECEIPT.json',131072),(p+'-preflight/control.json',262144),(p+'-preflight/result.json',131072),(p+'-runtime-receipt.json',262144),(p+'-run/control.json',262144),(p+'-run/result.json',1048576),(p+'-run/progress.json',1048576)]
for index,row in enumerate(rows):
    short=row['module'].split('.')[-1]; rel=row['module'].replace('.','/')
    allow += [(p+'-prepare/packet/work/'+rel+'.lean',131072),(p+'-prepare/packet/'+row['audit_path'],65536)]
    allow += [(p+'-run/work/'+rel+suffix,limit) for suffix,limit in [('.lean',131072),('.olean',16777216),('.trace',1048576)]]
    module=p+'-run/modules/'+str(index).zfill(2)+'-'+short
    allow += [(module+'/ImportedAudit.lean',65536),(module+'/result.json',524288),(module+'/evidence/control.json',131072),(module+'/evidence/dependency-reuse.json',131072)]
    for stage in ('compile','replay','audit'): allow += [(module+'/evidence/'+stage+'.json',131072),(module+'/evidence/'+stage+'.log',1048576)]
allow += [(p+'-'+name+'.log',1048576) for name in ('prepare','preflight','runtime','gate')]+[(p+'-job-outcomes.json',65536)]
allow_text='ALLOWLIST = (\n'+''.join('    ('+json.dumps(n)+', '+str(limit)+'),\n' for n,limit in allow)+')'
exporter=exporter[:begin]+allow_text+exporter[end:]
exporter=exporter.replace('P196_R91_INLET_BYTES_V1','P196_R91_Q5_NINE_COHORT_BYTES_V1').replace('literal new-inlet evidence allowlist','literal three-new-module evidence allowlist')
files['export_console_evidence.py']=item(exporter)
check('all literal console members unique',len(allow)==len(set(n for n,_ in allow)))
check('old Inlet and Foundation object/source bodies absent from console',not any((INLET.replace('.','/') in n or FOUNDATION.replace('.','/') in n) for n,_ in allow))
check('only three new objects on console allowlist',len([n for n,_ in allow if n.endswith('.olean')])==3)
files['history/inlet_r1_controller_proposal.json']=item(dump(baseline))
files['BASELINE_METADATA_NOTE.json']=item(dump(dict(schema='p196-q5-nine-baseline-metadata-note-v1',baseline_proposal=data['baseline_pin'],historical_error='The archived Inlet R1 proposal incorrectly used its original failure custody blob as an additional commit parent.',correct_custody=dict(kind='git_blob',sha='8b614f9374b8d41ec8998bad52a8afe2d48c1a2c'),current_parent_commit_selection=None,current_parent_selection_requires_actual_genuine_inlet_outcome=True,no_historical_custody_blob_used_as_commit_parent=True,executable_impact=False,correction_authority='Root direct immutable-object type check; preserved in the current task messages')))
files['PREREQUISITES.json']=item(dump(dict(schema='p196-q5-nine-cohort-prerequisites-v1',status='BLOCKED_PENDING_GENUINE_INLET_R1_ACCEPTANCE',accepted_inlet=None,required_source_sha256=base_input['module']['source_sha256'],required_full2_audit_sha256=base_input['module']['audit_sha256'],required_original_prepared_control_sha256=baseline['expected_prepared_control']['sha256'],required_original_imports=[FOUNDATION],required_original_native_stages=3,required_original_endpoint_count=2,old_native_stages_in_this_cohort=0,authoritative_collector_and_approver='/root',source_reviews={t['metadata']['module']:t['review'] for t in targets},interrupted_u4='OUT_OF_SCOPE_NO_RESTART_NO_TERMINAL_OUTCOME_INFERRED',activate=False)))
files['README.md']=item('''# Q5 and Nine reviewed cohort: inactive draft

The fixed topological target order is Q5 incoming R1 (ec05), Q5 center R1 (b71), then NineAdvance R1 (134c). Each target has one complete literal endpoint audit and three unchanged native stages. New scope is three modules / three endpoints / nine stages. The two old modules are Foundation and the eventual genuinely accepted InletCore R1, giving closure five and zero old compilation or replay.

All three exact source packets, full audits and independent source reviews are included. The original source metadata is retained verbatim, including its author-time pending labels. Current independent reviews are separately pinned. The preparer derives the incoming core's missing metadata import list from its literal Foundation import, without changing its source metadata.

## Deliberate readiness block

accepted_inlet is null. No current InletCore success is invented. Both preparer and driver invoke the independent readiness guard before original-object use or proof execution. A final successor must bind Root's actual accepted InletCore R1 source/object, full2 audit, complete original one-import context, all three successful same-object stage records/raw logs, original control/result/runtime and Root approval artifact. The exact old prepared-control hash is fixed. The original sixteen-file transport descriptors must be backed by genuine immutable carrier files, with commits distinguished from blobs. No fallback compiles or replays an old module.

The complete executable driver, copy-only original validator and preparer are prepared here. The workflow remains an uninstalled template, expected prepared-control pin is null, and no candidate or branch is created. Filling the actual receipt requires a new complete data-only control reproduction, independent controller review and Root's final guards before activation.

## Preserved execution and custody

The whole accepted successor engine, run_stage, source policy, runtime hydrator and per-target native-call block are unchanged. Each target uses one thread, 8 GiB, 1,200 CPU/wall seconds and warningAsError; replay and its full1 audit use the same new object. The earlier target's accepted result and object are retained and later targets stop after any failure. Foundation and Inlet are copied only through pinned repository Git blobs; the unchanged accepted runtime is the only provider archive. The isolated workflow keeps explicit bash, read-only permissions and always-uploaded original outcomes, with no automatic acceptance publisher.

The console exporter retains the existing read-only framing and 24 MiB raw / 36 MiB console bounds, with an explicit allowlist for only the three new objects and their current source/audit/control/log bytes. Old Foundation and Inlet bodies are excluded. Any bounded console omission remains explicit and the complete uploaded artifact stays authoritative. U4 is outside this cohort and is not restarted.
''')

native_start=driver.index('            before = h.NATIVE_PROCESSES'); native=driver[native_start:native_start+1015]
check('same literal 1015-byte native block',pin(native)['sha256']=='8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224')
for name in ('successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'): check('whole inherited helper '+name,files[name]==old[name])
for name,record in files.items():
    if name.endswith('.py'): check('actual Python AST '+name,isinstance(ast.parse(record['content']),ast.Module))
for n in ('export_console_evidence.py','q5_nine_cohort_gate.py'):
    previous=old['export_console_evidence.py' if n.startswith('export') else 'mirrored_inlet_core_gate.py']['content']; current=files[n]['content']
    a={x.name:ast.get_source_segment(previous,x) for x in ast.parse(previous).body if isinstance(x,ast.FunctionDef)}
    b={x.name:ast.get_source_segment(current,x) for x in ast.parse(current).body if isinstance(x,ast.FunctionDef)}
    check(n+' same function names',set(a)==set(b))
    for name in a:
        if name=='main' and n=='q5_nine_cohort_gate.py': continue
        check(n+' unchanged function '+name,a[name]==b[name])
check('driver exact inverse recipe',isinstance(replacements,list))
reverse=driver
for edit in reversed(replacements):
    check('driver inverse uniqueness '+edit['before'][:35],reverse.count(edit['after'])==edit['count']); reverse=reverse.replace(edit['after'],edit['before'])
check('driver whole exact inverse',reverse==old['mirrored_inlet_core_gate.py']['content'])
modspec=importlib.util.spec_from_file_location('cohort_binding_data_only',ROOT/'cohort_binding.py'); adapter=importlib.util.module_from_spec(modspec); modspec.loader.exec_module(adapter)
for label,value in [('draft_input',spec),('status_only_without_receipt',{**spec,'status':'READY_WITH_GENUINE_INLET_R1'})]:
    rejected=False
    try: adapter.require_ready(value)
    except ValueError: rejected=True
    check('actual data-only readiness rejection '+label,rejected)
check('no pretend accepted Inlet descriptor',spec['accepted_inlet'] is None and spec['dependencies'][INLET] is None)
check('binary tree algorithm reproduces exact Inlet R1 baseline',git_tree(old)[0]==baseline['computed_payload_tree'])
check('entire exact R1 baseline raw wrapper',pin(files['history/inlet_r1_controller_proposal.json']['content'])==data['baseline_pin'])
files['CONTROLLER_DERIVATION.json']=item(dump(dict(schema='p196-q5-nine-cohort-derivation-v1',baseline_proposal=data['baseline_pin'],driver_replacements=replacements,workflow_replacements=workflow_replacements,native_call_block=pin(native),scope=spec['scope'],semantic_old_modules=[FOUNDATION,INLET],original_inlet_context=[FOUNDATION],new_topological_order=MODULES,source_review_independence='Support reviewed all three new sources; this controller author authored only the center source and does not claim its independent self-review',generated_preparer_executed=False,generated_driver_executed=False,old_native_executions=0,new_native_executions=0)))
program=Path(__file__).read_text(); files['build_draft.py']=item(program)
report=dict(schema='p196-q5-nine-cohort-author-draft-checks-v1',status='PASS_SOURCE_CONTROL_DRAFT_NOT_READY',check_count=len(checks),checks=checks.copy(),baseline_proposal=data['baseline_pin'],program=pin(program),python_ast=True,pure_readiness_guard_checks=True,generated_preparer=False,generated_driver=False,runtime_hydration=False,provider_requests=0,native_processes=0,ref_changes=0,remaining=['Genuine accepted InletCore R1 sixteen-file original receipt and Root approval','Final prepared-control reproduction using actual accepted identities','Independent full controller review and immutable candidate binding','Root sole activation'])
files['AUTHOR_STATIC_CHECKS.json']=item(dump(report))
manifest=dict(schema='p196-q5-nine-cohort-payload-v1',files={n:{k:v[k] for k in ('bytes','sha256')} for n,v in sorted(files.items())})
files['payload_manifest.json']=item(dump(manifest))
tree,trees=git_tree(files); final_checks=[]
for name,v in files.items():
    if pin(v['content'])!=p3(v): raise AssertionError('Final raw member '+name)
    final_checks.append('Final raw member '+name)
if set(manifest['files'])|{'payload_manifest.json'}!=set(files): raise AssertionError('Final manifest member set')
final_checks.append('Final manifest member set')
for name,v in manifest['files'].items():
    if v!={k:pin(files[name]['content'])[k] for k in ('bytes','sha256')}: raise AssertionError('Final manifest pin '+name)
    final_checks.append('Final manifest pin '+name)
packet=dict(schema='p196-q5-nine-three-module-inactive-draft-v1',status='DRAFT_PENDING_GENUINE_INLET_R1_ACCEPTANCE',repository='taco-jpg/p196-algorithm',directory=DIRECTORY,branch=BRANCH,workflow_path=WORKFLOW,driver='q5_nine_cohort_gate.py',scope=spec['scope'],files=files,payload_file_count=len(files),computed_payload_tree=tree,computed_trees=trees,manifest=pin(files['payload_manifest.json']['content']),workflow=None,expected_prepared_control=None,accepted_inlet=None,candidate=None,branch_created=False,workflow_installed=False,activated=False,source_authorities=source_origins,author_checks=report,final_file_checks=dict(status='PASS',check_count=len(final_checks),checks=final_checks),roles=dict(controller_author='/root/verification_route',independent_controller_reviewer='/root',source_review_authority='/root/support_witness_lean',activation_original_collection_acceptance='/root'),native_executions=0,old_native_executions=0,provider_proof_archives_acquired=0,limitations=report['remaining'])
out=ROOT/'completed_frozen'; out.mkdir(exist_ok=False)
(out/'DRAFT_PACKET.json').write_text(dump(packet)); (out/'AUTHOR_DRAFT_REVIEW.json').write_text(dump(report))
for name,record in files.items():
    path=out/'payload'/name; path.parent.mkdir(parents=True,exist_ok=True); path.write_text(record['content'])
print(dump(dict(status=packet['status'],check_count=len(checks)+len(final_checks),author_checks=len(checks),final_file_checks=len(final_checks),packet=pin(dump(packet)),manifest=packet['manifest'],payload_file_count=len(files),payload_tree=tree,module_order=MODULES,scope=spec['scope'],accepted_inlet=None,workflow_installed=False,native_executions=0)))
