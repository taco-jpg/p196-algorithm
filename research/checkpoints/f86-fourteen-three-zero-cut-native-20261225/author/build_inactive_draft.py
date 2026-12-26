"""String-only control construction. The resulting project controller is never executed."""
from pathlib import Path
import json,re,hashlib,copy
R=Path('/home/agent/uniform_three_zero_cut54_gate_0001');P=R/'packet'
T=Path('/home/agent/uniform_four_fifteenth53_gate_0001/packet')
def J(n):return json.loads((P/n).read_text())
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return {'mode':'100644','bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def compact(v):return json.dumps(v,ensure_ascii=False,separators=(',',':'))
scope={'accepted_inputs':54,'new_modules':2,'new_endpoints':2,'native_stages':6}
targets=J('SELECTED_TARGETS.json');contracts=J('ENDPOINTS.json')['endpoints'];rows=J('THREE_ACCEPTED_COMPONENTS.json')['rows']
acceptance=J('admitted_three/ROOT_NATIVE_ACCEPTANCE.json');oldpins=J('original51/gate_pins.json')
schema='p196-r64-fourteen-three-zero-cut-native-v1';task='p196-r64-fourteen-three-zero-cut-native-54-2-2'
branch='research/f86-fourteen-three-zero-cut-native-20261225';root='research/checkpoints/f86-fourteen-three-zero-cut-native-20261225'
workflow='.github/workflows/research-f86-fourteen-three-zero-cut-native-20261225.yml'
status='PASS_FOURTEEN_THREE_ZERO_CUT54_SOURCE_CONTROL_REVIEW_INACTIVE'
code=['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original51/run_gate.py','original51/original50/run_gate.py']
old=(P/'original51/run_gate.py').read_text();template=(T/'run_gate.py').read_text();current=old;groups=[]
def change(label,before,after,count=1):
 global current
 assert current.count(before)==count and before!=after,(label,current.count(before),count)
 current=current.replace(before,after);groups.append({'label':label,'before':before,'after':after,'occurrences':count,'before_identity':fp(before),'after_identity':fp(after)})
change('purpose',old.splitlines()[1],'"""Disabled two-target full16/full17 cohort: 54 admitted inputs restore-only; pending genuine current source review is fail-closed."""')
oldconst=old[old.index('SCHEMA = '):old.index('\n\ndef need')]
keep='\n'.join(next(x for x in oldconst.splitlines() if x.startswith(k)) for k in ['LIMITS = ','EXACT_HELPERS = ','RUNTIME_SHA = ','RUNTIME_RECORD_SHA = '])
exactaccepted={r['module']:{'source_bytes':r['source']['bytes'],'source_sha256':r['source']['sha256'],'audit_sha256':r['original_acceptance']['audit']['sha256'],'object_bytes':r['object']['bytes'],'object_sha256':r['object']['sha256']} for r in rows}
signatures={c['module']:{k:c[k] for k in ['explicit_arguments','proof_premises','conclusion_implications','explicit_argument_names','source_print_names','audit_print_names']} for c in contracts}
constants='\n'.join([f'SCHEMA = {schema!r}',f'TASK = {task!r}',f'BRANCH = {branch!r}','SCOPE = '+compact(scope),keep,'CODE = '+repr(tuple(code)),'EXACT_TARGETS = '+compact([[t['module'],t['source_sha256'],t['audit_sha256']] for t in targets]),'EXACT_ENDPOINTS = '+compact({t['module']:t['endpoints'][0] for t in targets}),'EXACT_TARGET_IMPORTS = '+compact({t['module']:t['source_imports'] for t in targets}),'EXACT_SIGNATURES = '+repr(signatures),'CURRENT_SOURCE_REVIEW_COMPLETE = False','EXACT_SOURCE_AUTHORITIES = {}',"ADMISSION_COMMIT = 'f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3'",'ADMITTED_SCOPE_TARGETS = '+compact([t['module'] for t in acceptance['targets']]),'EXACT_ACCEPTED_THREE = '+compact(exactaccepted)])+'\n'
change('current_scope_targets_pending_review_constants',oldconst,constants)
authority=template[template.index('def validate_reviewed_original51('):template.index('def validate_current_source_boundary(')]
substitutions=[('FOURTH_PRUNING_ACCEPTED_COMPONENTS.json','THREE_ACCEPTED_COMPONENTS.json'),('admitted_fourth_pruning','admitted_three'),('ACCEPTED53_HANDOFF.json','ACCEPTED54_HANDOFF.json'),('EXACT_ACCEPTED_PAIR','EXACT_ACCEPTED_THREE'),('GENUINE_ACCEPTED_FOURTH_PRUNING_RESTORE_ONLY','GENUINE_ACCEPTED_FOURTH_PRUNING_FIFTH_RESTORE_ONLY'),('ADMITTED_SCOPE_TARGETS[:2]','ADMITTED_SCOPE_TARGETS'),('len(component["rows"]) == 2 and component["Fifth_dependency"] is False','len(component["rows"]) == 3'),('ROOT_THREE_TARGET_ORIGINAL_SELECTED_PAIR','ROOT_THREE_TARGET_ORIGINAL_ALL_THREE'),('fourth_pruning_extension_authority','three_extension_authority'),('ADMITTED_SCOPE_TARGETS[1]','ADMITTED_SCOPE_TARGETS[2]'),('len(modules) == 53','len(modules) == 54'),('and ADMITTED_SCOPE_TARGETS[2] not in full_graph and target_graph == EXACT_TARGET_IMPORTS','and target_graph == EXACT_TARGET_IMPORTS'),('(53,0,0,1,1,3)','(54,0,0,2,2,6)'),('len(full_graph) == 54','len(full_graph) == 56'),('for d in ds) == 90','for d in ds) == 93'),('visit(EXACT_TARGETS[0][0])','visit(EXACT_TARGETS[-1][0])'),('GENUINE_ACCEPTED53_INPUT_BINDING','GENUINE_ACCEPTED54_INPUT_BINDING'),('accepted53_manifest_sha256','accepted54_manifest_sha256'),('root_pair_acceptance_commit','root_three_acceptance_commit'),('and handoff["Fifth_dependency"] is False and handoff["new_consumer_accepted"] is False','and handoff["new_consumers_accepted"] is False'),('EXPLICIT_FOURTH_PRUNING_NATIVE_ADMISSION_FIFTEENTH_SOURCE_ONLY','EXPLICIT_THREE_NATIVE_ADMISSION_TWO_NEW_SOURCE_ONLY'),('Exact selected original pair admission differs','Exact original three-component admission differs'),('Selected original pair full provenance','Selected original three-component full provenance'),('Exact53 resolver manifest','Exact54 resolver manifest'),('Minimal53-input/one-target source closure','Exact54-input/two-target source closure'),('Exact53 handoff','Exact54 handoff'),('Select only admitted Fourth/Pruning from the genuine three-target original receipt.','Restore all three admitted original targets without reexecuting them.')]
for a,b in substitutions:
 assert a in authority,a;authority=authority.replace(a,b)
a=old.index('def validate_reviewed_original50(');b=old.index('def validate_current_source_boundary(')
change('original51_and_full_three_component_admission',old[a:b],authority)
boundary='''def validate_current_source_boundary(packet, pins, files, targets, helper):
    need(CURRENT_SOURCE_REVIEW_COMPLETE is True,
         "Current source review is explicitly pending; this author draft cannot launch")
    bindings = read_json(packet/"SOURCE_CURRENT_BINDINGS.json")
    need(bindings["source_candidate"] == "82c2649cc94a021cc34a76c3a9a6e56c414fdda9"
         and bindings["source_context"] == "71e55aad60f3b8c26dd03ad7d1184a0469f1d754",
         "Exact current source context differs")
    for row in bindings["files"]:
        path = packet/relative(row["current_path"]);raw = path.read_bytes()
        need(regular(path) and len(raw) == row["bytes"] and digest(path) == row["sha256"]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Whole current source/context body changed")
    context = read_json(packet/"source_context/CURRENT_SOURCE_CLOSURE.json")
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    need(dict(context["accepted_graph"]) == closure["accepted_graph"]
         and dict(context["target_graph"]) == closure["target_graph"]
         and dict(context["graph"]) == closure["graph"]
         and (context["accepted_inputs"],context["new_modules"],context["endpoints"],context["native_stages"]) == (54,2,2,6)
         and (context["total_nodes"],context["project_edges"],context["standard_edges"]) == (56,93,5),
         "Full current accepted54/two-target context differs")
    external = read_json(packet/"authority/GENERIC_INDEPENDENT_REVIEW.json")
    index = read_json(packet/"authority/GENERIC_INDEPENDENT_INDEX.json")
    need(external["status"] == index["status"] == "PASS_SOURCE_REVIEW_WITH_KNOWN_FAILED_IMPORTED_DEPENDENCY"
         and external["selected_generic"] == index["selected_generic"] == "65c2c085d655f63545e42b883d2e317446b351ed"
         and external["selected_generic_audit"] == index["selected_generic_audit"] == "c9da75aa8798f39737708c65852a9930d4707720"
         and external["independent_checks"] == index["independent_checks"] == 618
         and external["scope"]["generic_arguments"] == index["scope"]["generic_arguments"] == 16
         and external["scope"]["actual_arguments"] == index["scope"]["actual_arguments"] == 18
         and external["known_inherited_native_failure"] == index["known_inherited_native_failure"]
         and external["known_inherited_native_failure"]["module"] not in closure["graph"]
         and targets[0]["source_imports"] == ["P196.Foundations.LychrelDigitSums"],
         "External qualified generic authority or current Foundation-only dependency differs")


'''
a=old.index('def validate_current_source_boundary(');b=old.index('def preflight(');change('current_source_context_and_qualified_generic_boundary',old[a:b],boundary)
pre=template[template.index('def preflight('):template.index('def bind_restored(')]
pre=pre.replace('research-f86-fourteen-four-fifteenth','research-f86-fourteen-three-zero-cut').replace('PASS_FOURTEEN_FOUR_FIFTEENTH53_SOURCE_CONTROL_REVIEW_INACTIVE',status).replace('FOURTH_PRUNING_ACCEPTED_COMPONENTS.json','THREE_ACCEPTED_COMPONENTS.json').replace('admitted_fourth_pruning','admitted_three').replace('ACCEPTED53_HANDOFF.json','ACCEPTED54_HANDOFF.json').replace('"expected_import_count":53','"expected_import_count":54').replace('len(targets) == 1','len(targets) == 2').replace('len(endpoints) == 1','len(endpoints) == 2').replace('Exact Fifteenth source or genuine review binding differs','Exact two-target sources or genuine review binding differs').replace('Exactly one complete original17/14 endpoint required','Exactly two complete full16/full17 endpoints required')
pre=pre.replace('    files = pins["files"]','    need(CURRENT_SOURCE_REVIEW_COMPLETE is True, "Current source review is pending; draft cannot execute")\n    files = pins["files"]',1)
pre=pre.replace('and target["audit_print_names"] == {EXACT_ENDPOINTS[name]:EXACT_ENDPOINTS[name]}','and target["audit_print_names"] == {EXACT_ENDPOINTS[name]:EXACT_SIGNATURES[name]["audit_print_names"][0]}')
start=pre.index('        authority = EXACT_SOURCE_AUTHORITIES[name]');end=pre.index('    validate_current_source_boundary',start)
pre=pre[:start]+'''        signature = EXACT_SIGNATURES[name]
        # No generic approval is synthesized from an unrelated original18 consumer.
        # This block is completed against the actual current review schema before final freeze.
        need(False, "Pending actual current source-review binding; author work product remains disabled")
        need(endpoint["source_sha256"] == target["source_sha256"] and endpoint["audit_sha256"] == target["audit_sha256"]
             and endpoint["literal_type"] == source_type
             and endpoint["full_declaration"] == marker+source_type
             and endpoint["literal_type_sha256"] == hashlib.sha256(source_type.encode()).hexdigest()
             and endpoint["audit_literal_type"] == audit_type
             and endpoint["audit_literal_type_sha256"] == hashlib.sha256(audit_type.encode()).hexdigest()
             and source_type.startswith(endpoint["public_telescope"])
             and audit_type.startswith(endpoint["public_telescope"])
             and endpoint["explicit_arguments"] == signature["explicit_arguments"]
             and endpoint["proof_premises"] == signature["proof_premises"]
             and endpoint["conclusion_implications"] == signature["conclusion_implications"]
             and [n for g in re.findall(r"\\(([^()\\n:]+)\\s*:",endpoint["public_telescope"]) for n in g.split()] == signature["explicit_argument_names"]
             and endpoint["native_acceptance"] is None
             and re.findall(r"(?m)^#print axioms\\s+(\\S+)\\s*$",source_text) == signature["source_print_names"]
             and re.findall(r"(?m)^#print axioms\\s+(\\S+)\\s*$",audit_text) == signature["audit_print_names"],
             "Exact per-target full telescope, literal audit or print mapping differs")
'''+pre[end:]
a=old.index('def preflight(');b=old.index('def bind_restored(');change('two_target_full_types_strict_fence_and_pending_review_preflight',old[a:b],pre)
change('restored54_count','and len(intake["modules"]) == 51, "Fifty-one original inputs were not restored")','and len(intake["modules"]) == 54, "Fifty-four original inputs were not restored")')
change('receipt_admitted_three_counts','accepted_fourteen_count=1, accepted_third_column_count=1,','accepted_fourteen_count=1, accepted_third_column_count=1,\n                      accepted_fourth_column_count=1, accepted_fourth_pruning_count=1, accepted_fifth_column_count=1,')
change('two_target_six_stage_final_scope','need(len(record["targets"]) == 3 and len(record["stages"]) == 9\n             and record["native_processes_started"] == 9 and record["native_launch_attempts"] == 9\n             and len(objects) == 3 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 3','need(len(record["targets"]) == 2 and len(record["stages"]) == 6\n             and record["native_processes_started"] == 6 and record["native_launch_attempts"] == 6\n             and len(objects) == 2 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 2')
line=next(x for x in old.splitlines() if 'record["acceptance_scope"] =' in x)
change('acceptance_scope_description',line,'        record["acceptance_scope"] = "Only the unchanged full16 generic and full17/14/five ThreeZeroCut specialization, in that dependency order. Exactly54 admitted inputs remain unchanged. Stop at first failure, preserving earlier successful objects/receipts for separate original admission. No accepted recompilation/replay, canonical key or main publication."')
back=current
for g in reversed(groups):assert back.count(g['after'])==g['occurrences'];back=back.replace(g['after'],g['before'])
assert back==old
unit=lambda s:s[s.index('        def stage('):s.index('        need(len(record["targets"])')]
assert unit(current)==unit(old) and fp(unit(current))['bytes']==3921
write('run_gate.py',current);write('CONTROLLER_DELTA.json',{'schema':1,'baseline':'cfda06fa3779c6067bacbcefa00816abbfbdb824','baseline_file':'original51/run_gate.py','before':fp(old),'after':fp(current),'groups':groups,'whole_forward_inverse_exact':True,'status':'AUTHOR_DRAFT_PENDING_CURRENT_SOURCE_REVIEW_BINDING'})
write('NATIVE_BODY_BINDING.json',{'schema':1,'status':'EXACT_UNCHANGED_NATIVE_UNIT','baseline_file':'original51/run_gate.py','current_file':'run_gate.py','start':'        def stage(','end':'        need(len(record["targets"])','identity':fp(unit(current)),'limits':oldpins['limits'],'execution':0})
oldwf=(P/'original51/WORKFLOW.yml').read_text();wf=oldwf;wg=[]
def wc(label,a,b,count=None):
 global wf
 n=wf.count(a);count=n if count is None else count;assert n==count and count>0
 wf=wf.replace(a,b);wg.append({'label':label,'before':a,'after':b,'occurrences':count,'before_identity':fp(a),'after_identity':fp(b)})
wc('route','f86-fourteen-fourth-pruning-fifth','f86-fourteen-three-zero-cut')
wc('work_cache_schema','r64-fourteen-fourth-pruning-fifth','r64-fourteen-three-zero-cut')
wc('bootstrap_description','exact fifty-one-input bootstrap','exact fifty-four-input bootstrap')
wc('disabled_description','Disabled or mismatched Fourth-Pruning-Fifth same-history gate','Disabled or mismatched GenericMirrorTail-ThreeZeroCut gate')
wc('current_code_AST_paths',"('run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original50/run_gate.py')",repr(tuple(code)),1)
wc('new_target_description','Verify Fourth then Pruning then Fifth: three new modules and three complete endpoints','Verify generic then ThreeZeroCut: two new modules and two complete full16/full17 endpoints',1)
allowed=next(x for x in wf.splitlines() if x.strip().startswith('allowed_objects='));objects=['r64-fourteen-three-zero-cut-native/objects/'+t['module'].replace('.','/')+'.olean' for t in targets]
wc('exact_two_new_objects',allowed,'          allowed_objects={'+','.join(json.dumps(x) for x in objects)+'}',1)
start=wf.index('          text_targets={\n');end=wf.index('          try:\n',start)
projection={'r64-fourteen-three-zero-cut-bootstrap.log':None}
for t,obj in zip(targets,objects):
 name=t['module'];short=name.split('.')[-1];native='r64-fourteen-three-zero-cut-native/'
 projection.update({obj:None,native+'lean/'+name.replace('.','/')+'.lean':{'bytes':t['source_bytes'],'sha256':t['source_sha256']},native+'lean/Audits/'+short+'.lean':{'bytes':t['audit_bytes'],'sha256':t['audit_sha256']},**{native+'evidence/'+short+'.'+s+'.log':None for s in ['compile','official_replay','imported_audit']}})
projection.update({'r64-fourteen-three-zero-cut-native/evidence/run.json':None,'r64-fourteen-three-zero-cut-native-export-manifest.json':None})
block='          text_targets={\n'+''.join('              '+json.dumps(k)+':'+('None' if v is None else compact(v))+',\n' for k,v in projection.items())+'          }\n'
wc('exact_two_source_audit_projections',wf[start:end],block,1)
back=wf
for g in reversed(wg):assert back.count(g['after'])==g['occurrences'];back=back.replace(g['after'],g['before'])
assert back==oldwf
write('WORKFLOW.yml',wf);write('WORKFLOW_DELTA.json',{'schema':1,'baseline_file':'original51/WORKFLOW.yml','before':fp(oldwf),'after':fp(wf),'groups':wg,'whole_forward_inverse_exact':True})
write('DRAFT_CONTROL_INPUTS.json',{'schema':1,'status':'INACTIVE_UNFINALIZED_SOURCE_REVIEW_PENDING','scope':scope,'required_control_status':status,'current_source_authorities':None,'current_control_review':None,'current_claim':J('ACTUAL_NATIVE_CLAIM.json')['task'],'branch':branch,'workflow':workflow,'root':root,'code_files':code,'targets':targets,'limits':oldpins['limits'],'runtime':oldpins['runtime'],'exact_output_projection':projection,'new_object_paths':objects,'native_unit':fp(unit(current)),'genuine_external_generic_status_preserved':True,'complete_controller_inverse_groups':len(groups),'complete_workflow_inverse_groups':len(wg),'source_reviewer_binding_remaining':True,'native_execution':0})
print(json.dumps({'status':'DISABLED_CODE_DRAFT_DATA_PASS','controller':fp(current),'workflow':fp(wf),'groups':[len(groups),len(wg)],'native':fp(unit(current)),'scope':scope,'current_review':'PENDING'}))
