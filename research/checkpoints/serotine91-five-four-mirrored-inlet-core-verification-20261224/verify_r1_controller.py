#!/usr/bin/env python3
"""Pure-data Inlet R1 review/completion. Never execute candidate/native/network code."""
import ast, copy, hashlib, json, re
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).parent
SOURCE = 'sources/ElevenFiveFourMirroredInletCore.lean.txt'
AUDIT = 'audits/ElevenFiveFourMirroredInletCore.lean.txt'
MODULE = 'P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
BASE_SHA = 'b953b900a76ecb6078d78708d469eb95fd446798e79be3f7ad2b4b0309b687d6'
PART_SHA = 'e661507a4963ecf929646205c73b3480d557d6a99f39a705ef0a16cfdd6cc342'
BASE_BLOB = 'cd9614e2f58983b66a297fd105a51ea2a9a8c740'
PART_BLOB = '04b237758cf5d374bf227c5931c199261bff98cb'
NEW_PACKET = '377e30c65a956d64fcc6db3d93454d0e8b3a7d91'
NEW_REVIEW = '7f52d3624c9c85e3f84ca5c0182809b433afc97d'
OLD_REVIEW = '79f6547a1afedbc90712d5259e5ef2b164220027'
FAILED = '2ce49a4645310fe8023986b97ecf79304ff04035'
CUSTODY = '8b614f9374b8d41ec8998bad52a8afe2d48c1a2c'
CONTROL = 'd3b55d66df8dc57182777186493ebdba59fd3c508b78f347f27d1b9a4b76e7c7'
checks = []
def check(name, condition):
    if not condition: raise AssertionError(name)
    checks.append(name)
def dump(x): return json.dumps(x, ensure_ascii=False, indent=2)+'\n'
def pin(x):
    b = x.encode() if isinstance(x,str) else x
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def p3(x):
    derived=pin(x['content']) if 'content' in x else {}
    return {k:x[k] if k in x else derived[k] for k in ('bytes','sha256','git_blob')}
def p2(x): return {k:x[k] for k in ('bytes','sha256')}
def entry(s): return dict(content=s,**pin(s))
def tree_of(files):
    root={}; trees=[]
    for path,v in files.items():
        node=root; parts=path.split('/')
        for part in parts[:-1]: node=node.setdefault(part,{})
        node[parts[-1]]=v['git_blob']
    def visit(node,path):
        entries=[]
        for n,v in node.items():
            directory=isinstance(v,dict); h=visit(v,path+n+'/') if directory else v
            entries.append((n+('/' if directory else ''),(b'40000' if directory else b'100644')+b' '+n.encode()+b'\0'+bytes.fromhex(h)))
        b=b''.join(v for _,v in sorted(entries,key=lambda x:x[0].encode()))
        h=hashlib.sha1(b'tree '+str(len(b)).encode()+b'\0'+b).hexdigest()
        trees.append(dict(path=path.rstrip('/'),git_tree=h,entry_count=len(entries)))
        return h
    return visit(root,''),trees
def function(raw,name):
    n=next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef) and n.name==name)
    return ast.get_source_segment(raw,n)+'\n'

base_raw=(ROOT/'baseline.json').read_text(); part_raw=(ROOT/'root_partial.json').read_text()
base=json.loads(base_raw); part=json.loads(part_raw); old=base['files']; current=part['files']
check('actual original final proposal',pin(base_raw)==dict(bytes=414262,sha256=BASE_SHA,git_blob=BASE_BLOB))
check('actual Root partial proposal',pin(part_raw)==dict(bytes=448220,sha256=PART_SHA,git_blob=PART_BLOB))
for label,files in [('baseline',old),('current',current)]:
    for n,v in files.items():
        check(label+' exact member '+n,pin(v['content'])==p3(v))
        v['git_blob']=pin(v['content'])['git_blob']
        path=PurePosixPath(n)
        check(label+' safe member '+n,not path.is_absolute() and '..' not in path.parts and '\\' not in n and path.as_posix()==n)
check('baseline tree field honestly uncomputed or exact',base['computed_payload_tree'] is None or tree_of(old)[0]==base['computed_payload_tree'])
changed={'prepare_packet.py','mirrored_inlet_core_gate.py',SOURCE,'source/ENDPOINTS.json','source/SOURCE_PACKET.json','reviews/support_source_review.json','input.json','CONTROL_PREVIEW.json'}
check('exact current changed set',{n for n in old if old[n]['content']!=current[n]['content']}==changed)
check('one exact added original-review body',set(current)-set(old)=={'reviews/original_support_source_review.json'})
check('no removed baseline body',not set(old)-set(current))
for n in sorted(set(old)-changed): check('Root unchanged '+n,old[n]==current[n])

constant_edits=[('SOURCE_PACKET = "3aa7840789aef83472e3552bb3d609948b7a2778"','SOURCE_PACKET = "'+NEW_PACKET+'"'),('SOURCE_REVIEW = "'+OLD_REVIEW+'"','SOURCE_REVIEW = "'+NEW_REVIEW+'"')]
before='''        require(source_review["status"] == "PASS_COMPLETE_SOURCE_API_FULL2_SAME_PHYSICAL_ROWS_NO_NATIVE"
                and source_review["module"] == MODULE and source_review["full_type_audits"] == 2
                and source_review["check_count"] == 190 and source_review["finding_count"] == 18,
                "Complete independent source review differs")'''
after='''        original_review_raw = payload["reviews/original_support_source_review.json"]
        original_review = json.loads(original_review_raw)
        require(pin(original_review_raw)["git_blob"] == "79f6547a1afedbc90712d5259e5ef2b164220027"
                and original_review["status"] == "PASS_COMPLETE_SOURCE_API_FULL2_SAME_PHYSICAL_ROWS_NO_NATIVE"
                and original_review["module"] == MODULE and original_review["full_type_audits"] == 2,
                "Original complete independent full2 review differs")
        require(source_review["status"] == "PASS_SOURCE_DELTA_API_MATH_NATIVE_PENDING"
                and source_review["module"] == MODULE and source_review["check_count"] == 86
                and source_review["original_full2_review"]["blob"] == "79f6547a1afedbc90712d5259e5ef2b164220027"
                and source_review["delta"]["public_statements_unchanged"] is True
                and source_review["delta"]["public_proofs_unchanged"] is True
                and source_review["delta"]["audit_unchanged"] is True,
                "Genuine R1 source delta and unchanged complete intended types are required")'''
prep_edits=constant_edits+[(before,after),('pin(source) == source_review["source"]','pin(source) == {k: source_review["source"][k] for k in ["bytes", "sha256", "git_blob"]}'),('pin(audit) == source_review["audit"]','pin(audit) == {k: source_review["audit"][k] for k in ["bytes", "sha256", "git_blob"]}'),('"reviews/support_source_review.json", "input.json", "FOUNDATION_ORIGIN.json"]:','"reviews/support_source_review.json", "reviews/original_support_source_review.json",\n                     "input.json", "FOUNDATION_ORIGIN.json"]:')]
recipes={}
for n,edits in [('prepare_packet.py',prep_edits),('mirrored_inlet_core_gate.py',constant_edits)]:
    s=old[n]['content']; recipes[n]=[]
    for i,(a,b) in enumerate(edits):
        check(n+' unique replacement '+str(i),s.count(a)==1); s=s.replace(a,b,1)
        recipes[n].append(dict(before=a,after=b,count=1))
    check(n+' exact entire forward reconstruction',s==current[n]['content'])
    for a,b in reversed(edits):
        check(n+' unique inverse',s.count(b)==1); s=s.replace(b,a,1)
    check(n+' exact entire reverse reconstruction',s==old[n]['content'])

for n in ['prepare_packet.py','mirrored_inlet_core_gate.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py','export_console_evidence.py','save_job_outcomes.py']:
    a=ast.parse(old[n]['content']); b=ast.parse(current[n]['content'])
    check(n+' actual Python AST parses',isinstance(b,ast.Module))
    aa={x.name:ast.get_source_segment(old[n]['content'],x) for x in a.body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
    bb={x.name:ast.get_source_segment(current[n]['content'],x) for x in b.body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
    check(n+' same declaration set',set(aa)==set(bb))
    for f in aa:
        if n=='prepare_packet.py' and f=='main': continue
        check(n+' unchanged declaration '+f,aa[f]==bb[f])
engine=current['successor_gate.py']['content']; driver=current['mirrored_inlet_core_gate.py']['content']
check('exact whole stage engine',pin(engine)['sha256']=='a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
run_stage=function(engine,'run_stage')
check('actual 2118-byte run_stage',pin(run_stage)['bytes']==2118 and pin(run_stage)['sha256']=='a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2')
i=driver.index('            before = h.NATIVE_PROCESSES'); native=driver[i:i+1015]
check('actual 1015-byte native block',pin(native)['sha256']=='8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224')
spec=json.loads(current['input.json']['content']); oldspec=json.loads(old['input.json']['content'])
sp=json.loads(current['source/SOURCE_PACKET.json']['content']); meta=json.loads(current['source/ENDPOINTS.json']['content'])
review=json.loads(current['reviews/support_source_review.json']['content']); original=json.loads(current['reviews/original_support_source_review.json']['content']); row=spec['module']
check('actual R1 packet Git identity',current['source/SOURCE_PACKET.json']['git_blob']==NEW_PACKET)
check('actual R1 review Git identity',current['reviews/support_source_review.json']['git_blob']==NEW_REVIEW)
check('original full2 review byte-exact',current['reviews/original_support_source_review.json']['content']==old['reviews/support_source_review.json']['content'])
check('original full2 review scope',original['check_count']==190 and original['finding_count']==18 and original['full_type_audits']==2)
check('independent R1 delta 86+10 scope',review['status']=='PASS_SOURCE_DELTA_API_MATH_NATIVE_PENDING' and review['check_count']==86 and review['mathematical_finding_count']==10 and review['module']==MODULE)
check('R1 unchanged full public proof/API/audit',all(review['delta'][k] is True for k in ['public_statements_unchanged','public_proofs_unchanged','audit_unchanged']))
check('original review linked in current delta',review['original_full2_review']['blob']==OLD_REVIEW)
for n,v in sp['files'].items(): check('source packet member '+n,pin(v['content'])==p3(v))
check('exact R1 source body',current[SOURCE]['content']==sp['files']['ElevenFiveFourMirroredInletCore.lean.txt']['content'])
check('entire original audit preserved',current[AUDIT]['content']==old[AUDIT]['content']==sp['files']['ImportedAudit.lean.txt']['content'])
check('original failed source body preserved',old[SOURCE]['content']==sp['files']['history/ElevenFiveFourMirroredInletCore.v0.lean.txt']['content'])
for k in ['module','imports','endpoints','type_examples','audit_header','audit_layout']: check('exact unchanged full API '+k,row[k]==oldspec['module'][k]==meta[k])
for k in ['dependencies','runtime','toolchain','checker_commit','scope','expected_branch']: check('unchanged input section '+k,spec[k]==oldspec[k])
for kind,n in [('source',SOURCE),('audit',AUDIT)]:
    actual=pin(current[n]['content'])
    check(kind+' delta review three content pins',all(review[kind][k]==actual[k] for k in actual))
    check(kind+' metadata three content pins',all(meta[kind][k]==actual[k] for k in actual))
    check(kind+' input exact pin',row[kind+'_bytes']==actual['bytes'] and row[kind+'_sha256']==actual['sha256'])
audit=row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['endpoints'])
check('full2 literal audit independently rendered',audit==current[AUDIT]['content'])
check('two exact distinct endpoint names',row['endpoints']==review['endpoints'] and len(set(row['endpoints']))==2)
check('only Foundation import',row['imports']==[FOUNDATION] and set(spec['dependencies'])=={FOUNDATION} and re.findall(r'^import\s+(\S+)$',current[SOURCE]['content'],re.M)==[FOUNDATION])
check('exact blob source authority',row['original_source_commit'] is None and row['source_origin']==spec['source_origin']==part['source_origin'])
origin=json.loads(current['FOUNDATION_ORIGIN.json']['content'])
check('exact sole inherited Foundation identity',origin['accepted_identity']==spec['dependencies'][FOUNDATION] and current['FOUNDATION_ORIGIN.json']==old['FOUNDATION_ORIGIN.json'])
prepared={}
def add(n,s): prepared[n]=p2(pin(s))
for n in ['mirrored_inlet_core_gate.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py']: add(n,current[n]['content'])
add('work/'+MODULE.replace('.','/')+'.lean',current[SOURCE]['content']); add(row['audit_path'],current[AUDIT]['content'])
for n in ['source/SOURCE_PACKET.json','source/ENDPOINTS.json','reviews/support_source_review.json','reviews/original_support_source_review.json','input.json','FOUNDATION_ORIGIN.json']: add('provenance/'+n,current[n]['content'])
completed=[]
for suffix,k in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]:
    d=origin['material'][suffix]
    check('Foundation original descriptor '+suffix,d['sha256']==origin['accepted_identity'][k] and d['commit']=='17b2cf7b36f12dc5536cda75ca7510ac842755c3')
    prepared['work/'+FOUNDATION.replace('.','/')+suffix]=p2(d); completed.append(dict(suffix=suffix,**p3(d)))
receipt=dict(status='EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE',carrier=origin['carrier'],files=completed,native_processes=0,dependency_compilations=0,dependency_replays=0,provider_proof_archives_downloaded=0)
check('copy-receipt preview exact data construction',dump(receipt)==current['FOUNDATION_COPY_RECEIPT_PREVIEW.json']['content'])
add('provenance/FOUNDATION_COPY_RECEIPT.json',dump(receipt)); prepared=dict(sorted(prepared.items()))
control=dict(schema='p196-r91-five-four-mirrored-inlet-core-control-v1',modules=[row],dependencies=spec['dependencies'],toolchain=spec['toolchain'],checker_commit=spec['checker_commit'],runtime=spec['runtime'],source_origin=spec['source_origin'],dependency_compilations=0,dependency_replays=0,files=prepared)
control_raw=dump(control)
check('Python full control exactly reproduced',control_raw==current['CONTROL_PREVIEW.json']['content'])
check('current prepared control 9336/d3b55',pin(control_raw)['bytes']==9336 and pin(control_raw)['sha256']==CONTROL)
check('all sixteen prepared bytes/SHA pins exact',len(prepared)==16 and prepared=={n:p2(v) for n,v in part['prepared_file_pins'].items()})
check('original full2 authority in prepared provenance','provenance/reviews/original_support_source_review.json' in prepared)
failed={n:v for n,v in sp['files'].items() if n.startswith('original_failure/')}
check('seven original decoded failure records retained',len(failed)==7)
for suffix,key in [('compile.log','compile_log'),('compile.json','receipt')]:
    v=next(v for n,v in failed.items() if n.endswith('/'+suffix)); check('exact original failure '+suffix,p3(v)==review['original_failure'][key])
check('original failure remains unaccepted',review['original_failure']['exit_code']==1 and review['original_failure']['accepted_modules']==0)
template=current['workflow.template.yml']['content']
check('whole original workflow template unchanged',template==old['workflow.template.yml']['content'])
check('explicit bash shell retained','defaults:\n  run:\n    shell: bash\n' in template)
check('exact three current control render slots',template.count('__PREPARED_CONTROL_SHA256__')==3 and template.count('__PAYLOAD_MANIFEST_SHA256__')==1)
check('single original runtime artifact only',template.count('curl --fail')==1 and '/actions/artifacts/17786433755/zip' in template)
check('three always-custody steps retained',template.count('if: always()')==3 and 'export_console_evidence.py' in template)
check('permissions remain read-only','permissions:\n  contents: read\n  actions: read\n' in template and 'persist-credentials: false' in template)
check('exact narrow hosted setup',template.count('sudo mkdir -p /workspace/scratch/ffba608bf883')==1 and template.count('sudo chown "$USER" /workspace/scratch/ffba608bf883')==1)

program=Path(__file__).read_text()
check('current verifier actual Python AST parses',isinstance(ast.parse(program),ast.Module))
roles={**part['roles'],'original_controller_author':'/root/verification_route','r1_executable_delta_author':'/root','independent_r1_executable_delta_reviewer':'/root/verification_route','r1_metadata_completion_author':'/root/verification_route','final_controller_binding_activation_collection_publication':'/root'}
failure=dict(schema='p196-inlet-r1-original-failure-custody-v1',candidate=FAILED,run_id='51892576198',job_id='160437209077',complete_original_custody_commit=CUSTODY,original_file_count_reported_by_root=24,raw_provider_log_blob='7478f5f587927924685654acbda787a1b0d0175a',included_decoded_records={n:p3(v) for n,v in failed.items()},review_bound_outcome=review['original_failure'],original_source=pin(old[SOURCE]['content']),original_proposal=pin(base_raw),original_custody_recollected=False,proof_reexecuted=False)
derivation=dict(schema='p196-inlet-r1-exact-root-delta-v1',baseline_candidate=FAILED,baseline_proposal=pin(base_raw),root_partial=pin(part_raw),roles=roles,reversible_recipes=recipes,unchanged_execution_components={n:p3(current[n]) for n in ['successor_gate.py','consumer_runtime_hydrate.py','lean_source.py','export_console_evidence.py','save_job_outcomes.py','workflow.template.yml']},native_call_block=pin(native),run_stage=pin(run_stage),source_packet=NEW_PACKET,delta_review=NEW_REVIEW,original_full2_review=OLD_REVIEW,scope=part['scope'],prepared_control=pin(control_raw),prepared_file_count=len(prepared),simulation_mode='DATA_ONLY_EXACT_CURRENT_RAW_BODIES_PLUS_INHERITED_FOUNDATION_DESCRIPTORS',foundation_objects_acquired_or_copied=False,generated_preparer_executed=False,generated_driver_executed=False,native_executions=0)
files=copy.deepcopy(current)
files['history/failed_initial/FINAL_PROPOSAL.json']=entry(base_raw)
files['history/failed_initial/author_static_verify.js']=files.pop('author_static_verify.js')
files['verify_r1_controller.py']=entry(program)
files['CONTROLLER_DERIVATION.json']=entry(dump(derivation))
files['ORIGINAL_FAILURE.json']=entry(dump(failure))
scope=json.loads(files['workflow_scope.json']['content'])
scope.update(roles=roles,historical_branch_and_workflow_exist=True,new_r1_candidate=None,new_r1_ref_mutations=0,new_r1_workflow_revision_installed=False,new_r1_activated=False,prior_failed_candidate=FAILED,original_failed_run='51892576198',historical_false_flags_scope='branch_created/workflow_installed/activated are actions by this inactive proposal, not absence of the existing failed branch')
files['workflow_scope.json']=entry(dump(scope))
files['README.md']=entry('''# Five Four Mirrored Inlet Core R1

This inactive retry uses repaired source packet 377e30c65a956d64fcc6db3d93454d0e8b3a7d91. Support's independent 86-check, 10-finding delta review binds the repaired private proof. The original 190-check, 18-finding full2 review is retained verbatim. Both public statements, both public proof bodies and the complete 3,062-byte imported audit are unchanged.

## Scope and original failure

One repaired new module, two full endpoint types and three native stages; one accepted Foundation dependency, zero old native executions and closure two. The actual initial candidate 2ce49a4645310fe8023986b97ecf79304ff04035 failed in run 51892576198. Root's complete 24-file custody remains at 8b614f9374b8d41ec8998bad52a8afe2d48c1a2c, and seven exact decoded records remain inside the current source packet. The entire exact old proposal and all its original source/control/metadata bodies are preserved in history/failed_initial/FINAL_PROPOSAL.json. The old JavaScript verifier is historical and does not certify R1.

## Controller delta and roles

Root authored two driver-constant replacements and six preparer substitutions. The preparer validates the current independent delta plus the exact original full2 report, compares the three content-pin keys because current review descriptors also contain a path, and copies the original review into prepared provenance. Verification independently reconstructed and reversed Root's complete executable delta, then completed current metadata, manifest and workflow rendering. Verification authored the baseline and does not claim an independent self-review of that original controller. Root retains final review/binding, branch activation, original collection and acceptance publication.

## Runtime, custody and control

The full 29,007-byte engine, 2,118-byte run_stage, 1,015-byte native-call block, hydrator, policy, exporter, outcome recorder and explicit-bash workflow template remain byte-exact to the actual failed candidate. Each new process retains one thread, 8 GiB, 1,200 CPU/wall seconds and warningAsError. The new object is replayed and then used by the complete full2 audit. Only the three original pinned Foundation Git blobs are copied. The only provider archive is the unchanged accepted runtime. Narrow hosted setup, read-only permissions, partial-failure console export and complete always-upload artifact are unchanged; no automatic acceptance publisher exists.

## Data-only validation

verify_r1_controller.py parses actual Python ASTs and reproduces the exact 9,336-byte prepared control from current raw bodies and unchanged original Foundation descriptors. It never executes the candidate preparer, driver, hydrator, compiler or checker and never acquires or copies old objects. The receipt preview is a data construction, not an actual copy or native receipt. The complete current manifest binds all metadata; the original workflow template is rendered with the new manifest/control hashes. No new R1 outcome or acceptance is claimed. The interrupted U4 route is untouched and never restarted.
''')
pre_report=dict(schema='p196-inlet-r1-independent-root-delta-review-v1',status='PASS',review_scope='Independent review of Root-authored executable delta; author completion of current metadata. The original controller was authored by this reviewer and is not independently self-reviewed.',roles=roles,check_count=len(checks),checks=checks.copy(),baseline=pin(base_raw),root_partial=pin(part_raw),source=pin(current[SOURCE]['content']),audit=pin(current[AUDIT]['content']),prepared_control=pin(control_raw),program=pin(program),executions=dict(python_ast=True,pure_python_control_simulation=True,generated_preparer=False,generated_driver=False,runtime_hydration=False,provider_requests=0,native_processes=0,old_native_processes=0,ref_mutations=0),limitations=['Foundation bodies are not reacquired or copied; the exact inherited original descriptors generate the control prediction.','Original complete 24-file custody is referenced without duplicate collection; the seven included records are independently pinned.','Final candidate publication, activation and original R1 results remain Root-owned and pending.'])
files['AUTHOR_STATIC_CHECKS.json']=entry(dump(pre_report))
manifest=dict(schema='p196-five-four-mirrored-inlet-payload-v1',files={n:p2(files[n]) for n in sorted(files) if n!='payload_manifest.json'})
files['payload_manifest.json']=entry(dump(manifest))
workflow=template.replace('__PAYLOAD_MANIFEST_SHA256__',files['payload_manifest.json']['sha256']).replace('__PREPARED_CONTROL_SHA256__',CONTROL)
tree,trees=tree_of(files)
proposal=copy.deepcopy(part)
proposal.update(schema='p196-mirrored-inlet-r1-complete-controller-proposal-v1',status='READY_FOR_ROOT_FINAL_BINDING_NO_ACTIVATION',suggested_primary_parent=FAILED,suggested_additional_parents=[CUSTODY],candidate=None,branch_created=False,workflow_installed=False,activated=False,existing_failed_branch_and_workflow=True,new_r1_ref_mutations=0,roles=roles,files=files,workflow=entry(workflow),manifest=p3(files['payload_manifest.json']),expected_prepared_control=pin(control_raw),prepared_file_pins=prepared,payload_file_count=len(files),computed_payload_tree=tree,computed_trees=trees,baseline_proposal=pin(base_raw),root_partial_proposal=pin(part_raw),author_checks=pre_report,actual_native_executions=0,old_native_executions=0,provider_proof_archives_acquired=0,permission_or_ref_mutations=0,original_failed_run=failure,root_review=dict(status='PENDING_FINAL_R1_BINDING',historical_original_review=base['root_review'],historical_review_does_not_cover_R1=True),author_final_freeze_checks_scope='Full final payload/manifest/tree/workflow binding; data-only',integration_remaining=[],limitations=pre_report['limitations'])
pre_count=len(checks)
for n,v in files.items(): check('final raw member '+n,pin(v['content'])==p3(v))
check('exact final manifest membership',set(manifest['files'])|{'payload_manifest.json'}==set(files))
for n,v in manifest['files'].items(): check('final manifest pin '+n,v==p2(pin(files[n]['content'])))
check('entire exact old 23-file packet retained',json.loads(files['history/failed_initial/FINAL_PROPOSAL.json']['content'])['files']==old and len(old)==23)
check('Root executable delta unmodified by finalization',all(files[n]==current[n] for n in ['prepare_packet.py','mirrored_inlet_core_gate.py']))
check('exact reviewed source/audit unmodified by finalization',files[SOURCE]==current[SOURCE] and files[AUDIT]==current[AUDIT])
check('control independent of changed documentary metadata',files['CONTROL_PREVIEW.json']['content']==control_raw)
check('workflow only current manifest/control hash changes',workflow==base['workflow']['content'].replace(base['manifest']['sha256'],proposal['manifest']['sha256']).replace(base['expected_prepared_control']['sha256'],CONTROL))
check('final full binary tree reproducible',tree_of(files)[0]==proposal['computed_payload_tree'])
check('R1 native remains unexecuted and candidate inactive',proposal['candidate'] is None and not proposal['activated'] and proposal['actual_native_executions']==0)
proposal['author_final_freeze_checks']=dict(status='PASS',check_count=len(checks)-pre_count,checks=checks[pre_count:])
report={**pre_report,'check_count':len(checks),'checks':checks.copy(),'pre_manifest_check_count':pre_count,'final_check_count':len(checks)-pre_count,'payload_file_count':len(files),'payload_tree':tree,'manifest':proposal['manifest'],'workflow':pin(workflow)}
out=ROOT/'completed'; out.mkdir(exist_ok=False)
outputs={'FINAL_PROPOSAL.json':dump(proposal),'INDEPENDENT_DELTA_REVIEW.json':dump(report),'PREPARED_CONTROL_REPRODUCED.json':control_raw,'ROOT_DELTA_RECIPES.json':dump(recipes)}
for n,s in outputs.items(): (out/n).write_text(s)
print(dump(dict(status='PASS',checks=len(checks),pre_manifest_checks=pre_count,final_checks=len(checks)-pre_count,files={n:pin(s) for n,s in outputs.items()},payload_file_count=len(files),payload_tree=tree,manifest=proposal['manifest'],workflow=pin(workflow),native_executions=0,provider_requests=0)))
