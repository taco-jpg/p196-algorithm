#!/usr/bin/env python3
"""Pure source-text/control authoring, with exact whole forward/inverse deltas."""
import copy,hashlib,json,re
from pathlib import Path

ROOT=Path(__file__).resolve().parent
P=ROOT/'packet'
B=Path('/home/agent/cap_current56_original_review_0001/authority/active')
state=json.loads((ROOT/'BUILD_STATE.json').read_text());seed=json.loads((ROOT/'SEED_STATE.json').read_text())
target=state['target'];name=target['module'];authority=state['source_authorities'][name]
scope=state['scope'];code=state['code_files'];branch=seed['branch'];workflow=seed['workflow']
schema='p196-r64-seventeenth-normalization-native-v1'
required='PASS_SEVENTEENTH_NORMALIZATION57_SOURCE_CONTROL_REVIEW_INACTIVE'
old=(B/'run_gate.py').read_text();ctl=old;groups=[]

def fp(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def put(name,raw):
 if isinstance(raw,str):raw=raw.encode()
 path=P/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw)
def putj(name,o):put(name,json.dumps(o,indent=2,ensure_ascii=False)+'\n')
def patch(label,before,after):
 global ctl
 assert before!=after and ctl.count(before)==1,(label,ctl.count(before))
 ctl=ctl.replace(before,after);groups.append({'label':label,'count':1,'before':before,'after':after})
def between(s,a,b):return s[s.index(a):s.index(b)]
def replace_exact(s,a,b,count=1):
 assert s.count(a)==count,(a,s.count(a),count)
 return s.replace(a,b)

patch('scope_docstring',old.splitlines()[1],
 '"""Disabled original17/14/five Seventeenth repair; 57 admitted inputs restore-only, genuine current controls required."""')
constants=between(ctl,'SCHEMA = ','\n\ndef need(')
signature={'explicit_arguments':17,'proof_premises':14,'conclusion_implications':5,
 'explicit_argument_names':['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree'],
 'source_print_names':[target['endpoints'][0].rsplit('.',1)[1]],'audit_print_names':target['endpoints']}
keep={}
for k in ['LIMITS','EXACT_HELPERS','RUNTIME_SHA','RUNTIME_RECORD_SHA']:
 keep[k]=next(line for line in constants.splitlines() if line.startswith(k+' = '))
newconst='\n'.join([
 'SCHEMA = '+repr(schema),'TASK = '+repr(seed['task']['taskId']),'BRANCH = '+repr(branch),'SCOPE = '+repr(scope),
 keep['LIMITS'],keep['EXACT_HELPERS'],keep['RUNTIME_SHA'],keep['RUNTIME_RECORD_SHA'],'CODE = '+repr(tuple(code)),
 'EXACT_TARGETS = '+repr([[name,target['source_sha256'],target['audit_sha256']]]),
 'EXACT_ENDPOINTS = '+repr({name:target['endpoints'][0]}),'EXACT_TARGET_IMPORTS = '+repr({name:target['source_imports']}),
 'EXACT_SIGNATURES = '+repr({name:signature}),'CURRENT_SOURCE_REVIEW_COMPLETE = True',
 'EXACT_SOURCE_AUTHORITIES = '+repr(state['source_authorities']),
 'ADMISSION_COMMIT = '+repr(seed['accepted_prefix']),
 'ACCEPTED_PREFIX = '+repr(state['admitted_record']['module'])])+'\n'
patch('exact_one_target_current_authorities',constants,newconst)
oldvalidators=between(ctl,'def validate_reviewed_original54(', 'def validate_current_source_boundary(')
patch('accepted57_extension_and_original56_preservation',oldvalidators,(ROOT/'VALIDATOR_PREFIX.py.txt').read_text())
before=between(ctl,'def validate_current_source_boundary(', 'def preflight(')
after=before.replace('Bind both full source packets and genuine reviews;','Bind the full repaired source packet, genuine review and Root authentication;')
after=replace_exact(after,'TWO_GENUINE_SOURCE_REVIEWS_NATIVE_PENDING','ONE_GENUINE_SOURCE_REVIEW_NATIVE_PENDING')
after=replace_exact(after,'Exact complete source and independent-review coverage differs','Exact complete repaired source, review and Root authentication coverage differs')
after=replace_exact(after,'len(binding["graft_prefixes"]) == 4','len(binding["graft_prefixes"]) == 3')
after=replace_exact(after,'resolution["root_pair_acceptance_commit"]','resolution["root_prefix_acceptance_commit"]')
after=replace_exact(after,'resolution["current_accepted_input_count"] == 56','resolution["current_accepted_input_count"] == 57')
after=after.rstrip()+'''
    root = read_json(packet / "root_source_authentication/ROOT_SOURCE_AUTHENTICATION.json")
    review = read_json(packet / "source_review/INDEPENDENT_SOURCE_REVIEW.json")
    need(files["root_source_authentication/ROOT_SOURCE_AUTHENTICATION.json"] == "181fb709bdd1bcd1b9eeeb0eca57decaba2fc4df8e378ee5b11990a55a4a8c49"
         and root["schema"] == 1 and root["status"] == "PASS_ROOT_GENUINE_SEVENTEENTH_REPAIR_SOURCE_AUTHENTICATION"
         and root["root_owner"] == 64 and root["source"]["commit"] == review["candidate"]["commit"]
         and root["genuine_source_review"]["commit"] == "bb5b9bc9fb8805b9721b9e42b3ec82c36f0b7d21"
         and root["genuine_source_review"]["sha256"] == files["source_review/INDEPENDENT_SOURCE_REVIEW.json"]
         and root["source_binding"] == review["source"] and root["audit_binding"] == review["audit"]
         and root["complete_source_type"] == review["complete_source_type"]
         and root["complete_literal_audit_type"] == review["complete_literal_audit_type"]
         and root["root_actual_data_reproduction"]["checks"] == 926
         and root["root_actual_data_reproduction"]["all_ordered_records_byte_identical"] is True
         and root["root_complete_readback"]["whole_bodies"] == 31
         and root["native_acceptance"] is False and root["native_execution"] == 0
         and root["current_source_compiled"] is False and root["existing_prefix_admission"] == ADMISSION_COMMIT,
         "Current Root source authentication or source-only boundary differs")


'''
patch('one_complete_source_review_and_current_root_binding',before,after)
before=between(ctl,'def preflight(', 'def bind_restored(')
after=before
for a,b,n in [
 ('research-f86-fourteen-three-fifteenth-seventeenth-native-20261225.yml','research-f86-seventeenth-normalization-native-20261225.yml',1),
 ('BASELINE54_PRESERVATION.json','BASELINE56_PRESERVATION.json',1),
 ('accepted_pair/ROOT_NATIVE_ACCEPTANCE.json','accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json',1),
 ('TWO_ACCEPTED_COMPONENTS.json','ONE_ACCEPTED_COMPONENT.json',1),
 ('ACCEPTED56_HANDOFF.json','ACCEPTED57_HANDOFF.json',2),
 ('PASS_FOURTEEN_THREE_FIFTEENTH_SEVENTEENTH56_SOURCE_CONTROL_REVIEW_INACTIVE',required,1),
 ('"expected_import_count":56','"expected_import_count":57',1),
 ('claim["fence"] == 2','claim["fence"] == 1',1),
 ('pins["native_task_fence"] == 2','pins["native_task_fence"] == 1',1),
 ('len(targets) == 2','len(targets) == 1',1),
 ('Exact two-target sources','Exact single repaired target source',1),
 ('len(endpoints) == 2','len(endpoints) == 1',1),
 ('Exactly two complete original17/14/five endpoints required','Exactly one complete original17/14/five endpoint required',1)]:
 after=replace_exact(after,a,b,n)
patch('current_single_target_preflight_scope_route_fence',before,after)
before=between(ctl,'def bind_restored(', 'def main(')
after=replace_exact(before,'len(intake["modules"]) == 56','len(intake["modules"]) == 57')
after=replace_exact(after,'Fifty-six original inputs were not restored','Fifty-seven original inputs were not restored')
patch('fifty_seven_restored_input_count',before,after)
before='                      accepted_generic_mirror_tail_count=1, accepted_three_zero_cut_count=1,\n'
after=before+'                      accepted_three_fifteenth_count=1,\n'
patch('new_accepted_prefix_record_counter',before,after)
before=between(ctl,'        need(len(record["targets"])','        save()\n        return 0')
after=before
for a,b,n in [('len(record["targets"]) == 2','len(record["targets"]) == 1',1),
 ('len(record["stages"]) == 6','len(record["stages"]) == 3',1),
 ('record["native_processes_started"] == 6','record["native_processes_started"] == 3',1),
 ('record["native_launch_attempts"] == 6','record["native_launch_attempts"] == 3',1),
 ('len(objects) == 2','len(objects) == 1',1),
 ('sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 2','sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 1',1)]:
 after=replace_exact(after,a,b,n)
line=next(l for l in after.splitlines() if 'record["acceptance_scope"] =' in l)
after=after.replace(line,'        record["acceptance_scope"] = "Only the repaired Seventeenth original17/14/five full endpoint. Exactly57 admitted inputs remain unchanged and restore-only, including the successful ThreeFifteenth prefix. The prior aggregate and failed Seventeenth compile remain failed history. No accepted recompilation/replay, canonical key or main publication."')
patch('single_target_terminal_success_boundary',before,after)
inverse=ctl
for g in reversed(groups):
 assert inverse.count(g['after'])==1,g['label'];inverse=inverse.replace(g['after'],g['before'])
assert inverse==old
native=between(ctl,'        def stage(', '        need(len(record["targets"])')
assert native==between(old,'        def stage(', '        need(len(record["targets"])')
assert fp(native)['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4'
put('run_gate.py',ctl)
putj('CONTROLLER_DELTA.json',{'schema':1,'baseline_head':seed['baseline_active'],'before':fp(old),'after':fp(ctl),
 'groups':groups,'whole_forward_inverse_verified':True,'native_body':fp(native),'controller_executed':False})

oldw=(B/'WORKFLOW.yml').read_text();w=oldw;wg=[]
def wp(label,before,after,count=1):
 global w
 assert w.count(before)==count,(label,w.count(before));w=w.replace(before,after)
 wg.append({'label':label,'count':count,'before':before,'after':after})
route='fourteen-three-fifteenth-seventeenth';newroute='seventeenth-normalization'
wp('dedicated_route_and_evidence_names',route,newroute,oldw.count(route))
wp('bootstrap_count','exact fifty-six-input bootstrap','exact fifty-seven-input bootstrap')
wp('disabled_scope_diagnostic','Disabled or mismatched ThreeFifteenth-ThreeNineSeventeenth gate','Disabled or mismatched Seventeenth normalization gate')
oldcode=repr(tuple(state['baseline_review']['approved_code_sha256']))
actualcode=next(l for l in w.splitlines() if 'for name in (' in l and "'run_gate.py'" in l)
wp('retained_original56_validator_chain',actualcode,'          for name in '+repr(tuple(code))+':')
wp('one_new_native_step_title','Verify ThreeFifteenth then ThreeNineSeventeenth: two complete original17/14/five endpoints',
 'Verify repaired Seventeenth: one complete original17/14/five endpoint')
oldallowed=next(l for l in w.splitlines() if l.strip().startswith('allowed_objects='))
prefix='r64-seventeenth-normalization-native/'
objpath=prefix+'objects/'+name.replace('.','/')+'.olean'
wp('only_one_new_object_exported',oldallowed,'          allowed_objects='+repr({objpath}))
oldtext=next(l for l in w.splitlines() if l.strip().startswith('text_targets='))
text_targets={'r64-seventeenth-normalization-bootstrap.log':None,
 objpath:None,prefix+'lean/'+name.replace('.','/')+'.lean':{k:target['source_'+k] for k in ['bytes','sha256']},
 prefix+'lean/Audits/'+name.split('.')[-1]+'.lean':{k:target['audit_'+k] for k in ['bytes','sha256']},
 prefix+'evidence/run.json':None,'r64-seventeenth-normalization-native-export-manifest.json':None}
for s in ['compile','official_replay','imported_audit']:text_targets[prefix+'evidence/'+name.split('.')[-1]+'.'+s+'.log']=None
assert len(text_targets)==9
wp('current_sealed_projection_full_identities',oldtext,'          text_targets='+repr(text_targets))
inv=w
for g in reversed(wg):
 assert inv.count(g['after'])==g['count'],g['label'];inv=inv.replace(g['after'],g['before'])
assert inv==oldw
put('WORKFLOW.yml',w)
putj('WORKFLOW_DELTA.json',{'schema':1,'baseline_head':seed['baseline_active'],'before':fp(oldw),'after':fp(w),'groups':wg,
 'whole_forward_inverse_verified':True,'projection_targets':text_targets,'projection_total_limit':16777216,
 'actual_upload_label':'f86-seventeenth-normalization-${{ github.run_id }}-${{ github.run_attempt }}',
 'workflow_executed':False})
putj('EARLY_CONTROL_STATUS.json',{'schema':1,'status':'INACTIVE_EARLY_CODE_CURRENT_MAPS_PENDING','scope':scope,
 'source_review':seed['genuine_source_review'],'prefix_admission':seed['accepted_prefix'],'claim':seed['task'],
 'controller':fp(ctl),'workflow':fp(w),'native_span':fp(native),'controller_inverse_groups':len(groups),
 'workflow_inverse_groups':len(wg),'new_native_acceptance':None,'root_only_activation':True,
 'author_execution':{'controller':0,'helper':0,'native':0,'model':0,'original_intake':0,'refs':0}})
print(json.dumps({'controller':fp(ctl),'workflow':fp(w),'inverses':[len(groups),len(wg)],'native':fp(native)}))
