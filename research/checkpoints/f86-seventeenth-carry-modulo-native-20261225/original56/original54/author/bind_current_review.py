"""DATA-only source-review binding and exact control-string adaptation."""
from pathlib import Path
import json,hashlib,copy,shutil
R=Path('/home/agent/uniform_three_zero_cut54_gate_0001');P=R/'packet'
V=Path('/home/agent/cap_three_zero_cut_pair_review_0001/final_packet')
def J(n):return json.loads((P/n).read_text())
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return {'mode':'100644','bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
retention=[]
def put(n,v):
 raw=(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode();p=P/n;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists() and p.read_bytes()!=raw:
  before=p.read_bytes();hist=P/'history/unfinalized54'/n;hist.parent.mkdir(parents=True,exist_ok=True)
  if hist.exists():assert hist.read_bytes()==before
  else:hist.write_bytes(before)
  retention.append({'original_path':n,'current_path':'history/unfinalized54/'+n,**fp(before)})
 tmp=p.with_name(p.name+'.author-tmp');tmp.write_bytes(raw);tmp.replace(p)
rows=json.loads((R/'CURRENT_REVIEW_ROWS.json').read_text())
for row in rows:
 raw=(V/row['path']).read_bytes();assert fp(raw)=={k:row[k] for k in ['mode','bytes','sha256','git_blob_sha1']}
 p=P/'source_review'/row['path'];p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
review_commit='51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2'
review_root='research/checkpoints/f86-fourteen-three-zero-cut-pair-independent-source-review-20261225'
review_tree='d650cd367c2cbbf13ab55456d2c0d9a0363677c6'
targets=J('SELECTED_TARGETS.json');contracts=J('ENDPOINTS.json')['endpoints']
common=J('source_review/INDEPENDENT_SOURCE_REVIEW.json');binding=J('source_review/INDEPENDENT_BINDINGS.json')
assert common['candidate']['commit']=='71e55aad60f3b8c26dd03ad7d1184a0469f1d754'
auth={}
for t,e,short in zip(targets,contracts,['generic','three_zero_cut']):
 file='source_review/reviews/'+short+'/INDEPENDENT_SOURCE_REVIEW.json';v=J(file)
 assert v['schema']==1 and v['status']=='PASS_UNCOMPILED' and v['module']==t['module'] and v['endpoint']==e['endpoint']
 assert v['candidate']==binding['candidate']==common['candidate']
 assert v['candidate']['selected_source_commit']=='82c2649cc94a021cc34a76c3a9a6e56c414fdda9'
 assert v['complete_source_type']==e['literal_type'] and v['complete_literal_audit_type']==e['audit_literal_type']
 assert v['public_telescope']['text']==e['public_telescope']+' '
 assert (v['original_binders'],v['original_premises'],v['original_conclusion_implications'])==(e['explicit_arguments'],e['proof_premises'],e['conclusion_implications'])
 auth[t['module']]={'review_commit':review_commit,'candidate_commit':v['candidate']['commit'],'selected_source_commit':v['candidate']['selected_source_commit'],
  'file':file,**fp((P/file).read_bytes()),'bindings_file':'source_review/INDEPENDENT_BINDINGS.json',
  'bindings_bytes':95459,'bindings_sha256':'59d224648505ef0779887f42e2f588ff5c5e7f96263886cb000a149472dcad90','bindings_git_blob_sha1':'1013bb2d71070da16023a9352249e8700af797b5',
  'exact_source_scope':{'new_modules':1,'endpoints':1},'source_file':t['source_file'],'audit_file':t['audit_file'],
  'complete_source_type_field':'complete_source_type','complete_literal_audit_type_field':'complete_literal_audit_type',
  'public_telescope_field':'public_telescope.text','public_telescope_delimiter_suffix':' ',
  'original_binders_field':'original_binders','original_premises_field':'original_premises','conclusion_implications_field':'original_conclusion_implications'}
before=(P/'run_gate.py').read_text();code=before;delta=[]
def change(label,a,b):
 global code
 assert a!=b and code.count(a)==1,(label,code.count(a))
 code=code.replace(a,b);delta.append({'label':label,'before':a,'after':b,'occurrences':1,'before_identity':fp(a),'after_identity':fp(b)})
change('source_reviewed_purpose',before.splitlines()[1],'"""Disabled full16/full17 cohort with genuine current source reviews; 54 admitted inputs restore-only and independent current controls still required."""')
change('genuine_current_source_flag','CURRENT_SOURCE_REVIEW_COMPLETE = False','CURRENT_SOURCE_REVIEW_COMPLETE = True')
change('actual_per_target_authorities','EXACT_SOURCE_AUTHORITIES = {}','EXACT_SOURCE_AUTHORITIES = '+repr(auth))
a=code.index('def validate_current_source_boundary(');b=code.index('def preflight(');old_boundary=code[a:b]
new_boundary=old_boundary.replace('Current source review is explicitly pending; this author draft cannot launch','Exact current source review binding required')
new_boundary += '''    review = read_json(packet/"source_review/INDEPENDENT_SOURCE_REVIEW.json")
    pair_bindings = read_json(packet/"source_review/INDEPENDENT_BINDINGS.json")
    data = read_json(packet/"source_review/INDEPENDENT_DATA_CHECKS.json")
    schemas = read_json(packet/"source_review/REVIEW_SCHEMA_CHECKS.json")
    need(bindings["current_source_review"]["commit"] == "51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2"
         and bindings["current_source_review"]["packet_tree"] == "d650cd367c2cbbf13ab55456d2c0d9a0363677c6"
         and bindings["complete_review_additions"] == 12
         and len(bindings["files"]) == 33
         and review["schema"] == pair_bindings["schema"] == data["schema"] == schemas["schema"] == 1
         and review["status"] == "PASS_UNCOMPILED"
         and review["exact_source_scope"] == {"new_modules":2,"endpoints":2}
         and review["candidate"] == pair_bindings["candidate"]
         and review["candidate"]["commit"] == "71e55aad60f3b8c26dd03ad7d1184a0469f1d754"
         and review["candidate"]["selected_source_commit"] == "82c2649cc94a021cc34a76c3a9a6e56c414fdda9"
         and pair_bindings["accepted_records"] == context["accepted_records"]
         and pair_bindings["selected_graph"] == context["graph"]
         and pair_bindings["topological_order"] == context["topological_order"]
         and data["status"] == "PASS_CURRENT54_TWO_SOURCE_DATA_REVIEW_UNCOMPILED"
         and data["check_count"] == 689 and data["failed"] == 0
         and len(data["checks"]) == 689
         and schemas["status"] == "PASS_REVIEW_SCHEMA" and schemas["check_count"] == 20 and schemas["failed"] == 0
         and review["native_acceptance"] is None,
         "Genuine current two-source review, accepted provider boundary or complete report differs")
    expected_context = {
        "accepted_inputs":54,"new_modules":2,"new_endpoints":2,"full_endpoints":2,
        "native_stages":6,"total_nodes":56,"project_edges":93,"standard_edges":5,
        "source_closure_file":"CURRENT_SOURCE_CLOSURE.json",
        "source_closure":{"bytes":109828,
            "sha256":"9b78ccff8f014ebe200d7466ae33f40bb5d95b7c52dfa4e31693e6b94d1e8281",
            "git_blob_sha1":"9661d1d7b03d6a0220fac148865704672ea6a941"}}
    need(review["current_pair_context"] == expected_context
         and {r["file"]:r["sha256"] for r in review["per_target_reviews"]} ==
              {a["file"].removeprefix("source_review/"):a["sha256"] for a in EXACT_SOURCE_AUTHORITIES.values()},
         "Current full16/full17 pair context or per-target genuine review map differs")
    for folder,key in (("source_current/","current_source_bodies"),("source_context/","current_context_bodies")):
        expected = {r["current_path"].removeprefix(folder):
            {"path":r["current_path"].removeprefix(folder),
             **{k:r[k] for k in ("mode","bytes","sha256","git_blob_sha1")}}
            for r in bindings["files"] if r["current_path"].startswith(folder)}
        need({r["path"]:r for r in pair_bindings[key]} == expected,
             "Genuine review complete source/context body bindings differ")


'''
change('complete_current_pair_boundary',old_boundary,new_boundary)
a=code.index('def preflight(');b=code.index('def bind_restored(');old_pre=code[a:b]
new_pre=old_pre.replace('Current source review is pending; draft cannot execute','Current genuine source review binding is required')
oldblock='''        # No generic approval is synthesized from an unrelated original18 consumer.
        # This block is completed against the actual current review schema before final freeze.
        need(False, "Pending actual current source-review binding; author work product remains disabled")
'''
newblock='''        authority = EXACT_SOURCE_AUTHORITIES[name]
        source_review = read_json(packet/relative(authority["file"]))
        pair_bindings = read_json(packet/relative(authority["bindings_file"]))
        for field in ("file","bindings_file"):
            path = packet/relative(authority[field])
            prefix = "" if field == "file" else "bindings_"
            raw = path.read_bytes()
            need(regular(path) and len(raw) == authority[prefix+"bytes"]
                 and digest(path) == authority[prefix+"sha256"]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\\0"+raw).hexdigest() == authority[prefix+"git_blob_sha1"],
                 "Whole genuine current source review or bindings differ")
        need(source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"] == pair_bindings["candidate"]
             and source_review["candidate"]["commit"] == authority["candidate_commit"]
             and source_review["candidate"]["selected_source_commit"] == authority["selected_source_commit"]
             and source_review["module"] == name and source_review["endpoint"] == EXACT_ENDPOINTS[name]
             and source_review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
             and source_review["complete_source_type"] == source_review["full_type"] == source_type
             and source_review["complete_literal_audit_type"] == source_review["full_literal_type"] == audit_type
             and source_review["public_telescope"] == {
                 "original_binders":signature["explicit_arguments"],
                 "original_premises":signature["proof_premises"],
                 "conclusion_implications":signature["conclusion_implications"],
                 "text":endpoint["public_telescope"]+" "}
             and source_review["original_binders"] == signature["explicit_arguments"]
             and source_review["original_premises"] == signature["proof_premises"]
             and source_review["original_conclusion_implications"] == signature["conclusion_implications"]
             and source_review["source_imports"] == target["source_imports"]
             and source_review["audit_imports"] == target["audit_imports"]
             and source_review["static_verification"]["check_count"] == 689
             and source_review["static_verification"]["failed"] == 0
             and source_review["static_verification"]["exact_native_scope_approved"] is False
             and source_review["native_acceptance"] is source_review["new_object"] is None,
             "Actual per-target full16/full17 source-review schema or complete public contract differs")
        for role in ("source","audit"):
            actual = source_review[role]
            raw = (packet/target[role+"_file"]).read_bytes()
            need(actual == {"file":Path(target[role+"_file"]).name,
                 "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
                 "git_blob_sha1":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\\0"+raw).hexdigest(),
                 "mode":"100644","selected_commit":authority["selected_source_commit"]},
                 "Genuine current source/audit identity does not match selected bytes")
        qualification = source_review["qualifications"]
        need(qualification["prior_combined_generic_review"]["blob"] == "27edb8612aa9e6896ab2b0ec86d7556f6573decf"
             and qualification["prior_combined_generic_review"]["status"] == "PASS_SOURCE_REVIEW_WITH_KNOWN_FAILED_IMPORTED_DEPENDENCY"
             and qualification["prior_combined_generic_review"]["not_relabelled"] is True
             and qualification["generic_execution_ownership"] == {
                 "historical_owner":179,"delegation_event":9935,"current_delegated_owner":64,
                 "new_execution_observed_by_review":False}
             and qualification["accepted_dependency_evidence"]["three_original_admission"] == ADMISSION_COMMIT
             and qualification["accepted_dependency_evidence"]["accepted_count"] == 54
             and qualification["compiler_not_run"] is True,
             "Genuine source review ownership or historical qualification differs")
'''
assert new_pre.count(oldblock)==1;new_pre=new_pre.replace(oldblock,newblock)
change('real_per_target_source_schema',old_pre,new_pre)
back=code
for g in reversed(delta):assert back.count(g['after'])==1;back=back.replace(g['after'],g['before'])
assert back==before and 'need(False, "Pending actual current source-review binding' not in code
unit=lambda s:s[s.index('        def stage('):s.index('        need(len(record["targets"])')]
assert unit(code)==unit(before) and fp(unit(code))['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4'
original=(P/'original51/run_gate.py').read_text();old_delta=J('CONTROLLER_DELTA.json');updated=copy.deepcopy(old_delta)
for g in updated['groups']:
 label=g['label']
 if label=='purpose':g['after']=code.splitlines()[1]
 elif label=='current_scope_targets_pending_review_constants':g['after']=code[code.index('SCHEMA = '):code.index('\n\ndef need')];g['label']='current_scope_targets_genuine_review_constants'
 elif label=='current_source_context_and_qualified_generic_boundary':g['after']=code[code.index('def validate_current_source_boundary('):code.index('def preflight(')]
 elif label=='two_target_full_types_strict_fence_and_pending_review_preflight':g['after']=code[code.index('def preflight('):code.index('def bind_restored(')];g['label']='two_target_full_types_strict_fence_and_genuine_review_preflight'
 g['after_identity']=fp(g['after'])
tmp=original
for g in updated['groups']:assert tmp.count(g['before'])==g['occurrences'];tmp=tmp.replace(g['before'],g['after'])
assert tmp==code
for g in reversed(updated['groups']):assert tmp.count(g['after'])==g['occurrences'];tmp=tmp.replace(g['after'],g['before'])
assert tmp==original
updated['after']=fp(code);updated['status']='CURRENT_GENUINE_SOURCE_BOUND_CONTROL_DISABLED_PENDING_INDEPENDENT_CONTROL_REVIEW'
put('run_gate.py',code);put('CONTROLLER_DELTA.json',updated)
put('CURRENT_SOURCE_REVIEW_BINDING_DELTA.json',{'schema':1,'before_commit':'cfc7f7b912fa93b53f3491ec7897a7e7712e807e','before_file':'history/unfinalized54/run_gate.py','after_file':'run_gate.py','before':fp(before),'after':fp(code),'groups':delta,'whole_forward_inverse_exact':True,'source_bytes_changed':False,'audit_bytes_changed':False,'native_unit_unchanged':True,'no_execution':True})
current_review={'commit':review_commit,'root':review_root,'packet_tree':review_tree,'per_target_files':{n:a['file'] for n,a in auth.items()}}
bindings=J('SOURCE_CURRENT_BINDINGS.json');bindings['current_source_review']=current_review;bindings['complete_review_additions']=12
bindings['files'] += [{'current_path':'source_review/'+r['path'],'commit':review_commit,'path':review_root+'/'+r['path'],**{k:r[k] for k in ['mode','bytes','sha256','git_blob_sha1']}} for r in rows]
assert len(bindings['files'])==33
put('SOURCE_CURRENT_BINDINGS.json',bindings)
put('SOURCE_REVIEW_AUTHORITIES.json',{'schema':1,'status':'GENUINE_CURRENT_PER_TARGET_SOURCE_REVIEWS_BOUND_UNCOMPILED','current_review':current_review,'authorities':auth,'current_context_commit':'71e55aad60f3b8c26dd03ad7d1184a0469f1d754','selected_source_commit':'82c2649cc94a021cc34a76c3a9a6e56c414fdda9','native_acceptance':None})
resolution=J('DEPENDENCY_ADMISSION_RESOLUTION.json');resolution['current_source_review']=current_review;resolution['all_source_native_status']='Both target sources have genuine current independent PASS_UNCOMPILED review; neither has native acceptance.';put('DEPENDENCY_ADMISSION_RESOLUTION.json',resolution)
contract=J('CURRENT_ENDPOINT_CONTRACT.json');contract['status']='EXACT_SOURCE_AND_LITERAL_AUDIT_CONTRACTS_WITH_GENUINE_CURRENT_REVIEW';contract['current_source_review']=current_review;put('CURRENT_ENDPOINT_CONTRACT.json',contract)
baseline=J('BASELINE_CONTRACT.json');baseline['current_source_review']=current_review;put('BASELINE_CONTRACT.json',baseline)
review=J('INDEPENDENT_CONTROL_REVIEW.json');review['current_source_review_pending']=False;review['source_review_commit']=review_commit;put('INDEPENDENT_CONTROL_REVIEW.json',review)
ready=J('READINESS.json');ready.update(status='DISABLED_GENUINE_SOURCE_REVIEW_BOUND_CURRENT_CONTROL_REVIEW_PENDING',current_genuine_source_review=True,current_genuine_control_review=False,final_native_ready_candidate=False);put('READINESS.json',ready)
final=J('FINALIZATION_CONTRACT.json');final.update(status='DISABLED_CURRENT_SOURCE_REVIEW_COMPLETE_CONTROL_REVIEW_PENDING',source_review_still_required=False,current_source_review=current_review,current_control_review=None)
final['necessary_unfinished_author_steps']=['Seal current complete immutable maps and disabled pins; execute only the pure DATA verifier.','Obtain a genuinely independent current controls review. Root alone authenticates the live lease, unused route, finalization and activation.']
put('FINALIZATION_CONTRACT.json',final)
put('README.md','# Disabled 54-input, two-target native gate\n\nThe exact original51 inputs plus all three genuinely admitted Fourth, Pruning and Fifth components restore only. The two new targets are the unchanged Foundation-only full16 generic and the full17/14/five ThreeZeroCut specialization, in that order. Each requires compilation, official replay of the same object and its complete literal audit. A first failure stops the cohort while preserving earlier successful objects and receipts for separate original admission.\n\nBoth current sources have genuine independent PASS_UNCOMPILED receipts at51bed. The generic has16 explicit arguments,11 proof premises and no conclusion implication; the actual-history specialization has17 arguments,14 proof premises and five conclusion implications. Their complete exact type text and separate print aliases are bound. The older combined generic/original18 review remains unchanged with its original qualification.\n\nThe gate remains disabled pending an independent current controls review and Root-only live authority/finalization. The frozen f1 claim is an issuance snapshot, not a live assertion. No controller, helper, AST, Lean, model, original provider or ref action was performed by this author.\n\nFiles beginning PREPARATION_ and DRAFT_CONTROL_INPUTS describe the immutable earlier cfc7 preparation. Changed earlier bodies are copied exactly under history/unfinalized54; UNFINALIZED54_RETENTION records their mapping. They do not override the current source reviews or operative gate pins.\n')
put('author/bind_current_review.py',Path(__file__).read_text())
put('UNFINALIZED54_RETENTION.json',{'schema':1,'baseline_commit':'cfc7f7b912fa93b53f3491ec7897a7e7712e807e','baseline_packet_tree':'72dc31a2d94676afae13619b25223682d0cd2e1b','baseline_complete_files':2482,'current_changed_original_copies':retention,'all_other_original_paths_remain_exact':True,'preparation_report_file':'PREPARATION_DATA_CHECKS.json','preparation_report_checks':2605,'preparation_readback':'53aead3fa397bf2a66408b6045f98833499bedf5','historical_pending_labels_preserved':True,'current_source_review':current_review})
(R/'CURRENT_SOURCE_AUTHORITIES.json').write_text(json.dumps(auth,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':'GENUINE_CURRENT_SOURCE_REVIEW_BOUND_DISABLED','review':review_commit,'whole_review_bodies':len(rows),'controller':fp(code),'binding_delta_groups':len(delta),'original_controller_inverse_groups':len(updated['groups']),'historical_overridden_copies':len(retention),'source_changes':0,'audit_changes':0,'native_execution':0}))
