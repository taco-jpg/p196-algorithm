#!/usr/bin/env python3
"""Data-only authoring and byte checks. Does not import or invoke project code."""
import ast
import hashlib
import json
import os
import re
from pathlib import Path

HERE = Path('/home/agent/audit_eight18_explicit_carry_gate_0001')
BASE = Path('/home/agent/root_eight18_repair1_original_51884678468/original/r64-eight18-bootstrap')
SRC = Path('/home/agent/root_eight18_explicit_carry_source/packet')
REV = Path('/home/agent/cap_eight18_carry_review_0001/publication')
FAIL = Path('/home/agent/audit_eight18_repair1_custody_0001/publication')
BASE_COMMIT = '50ee43c49b01f792bf5ba383e0e1e799233c77e3'
BASE_ROOT = 'research/checkpoints/f86-eight18-proof-repair1-native-20261225'
BASE_TREE = 'fa8659122b2ce8852c47215890f52f54dcb79065'
SRC_COMMIT = 'fcea33c4c3911b697423bc64d6a274c2d9585223'
SRC_ROOT = 'research/checkpoints/f86-eight18-explicit-carry-source-20261225'
REV_COMMIT = '20b6a053285988b555e927b4fc8ea5e30f9eeea4'
PARENT_TREE = '006110c5aca887a945af388ed88e963f32f02392'
FAIL_COMMIT = '1e94e922aa8118fb80c57e0fe747c1cc0db2b11a'
FAIL_READBACK = '72adca5992db5ba39b1638e1b0c14fb828998ccd'
ROOT = 'research/checkpoints/f86-eight18-explicit-carry-native-20261225'
BRANCH = 'research/f86-eight18-explicit-carry-native-20261225'
WORKFLOW_PATH = '.github/workflows/research-f86-eight18-explicit-carry-native-20261225.yml'
HIST = 'prior/repair1_failed_f3/'
SP = 'explicit_carry_source/'
RP = 'explicit_carry_review/'
FP = 'actual_51884678468_1/'
MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen'
SOURCE_FILE = 'sources/OuterElevenTenEightFourNineEighteen.lean.txt'
AUDIT_FILE = 'audits/OuterElevenTenEightFourNineEighteen.lean.txt'
REVIEW_FILE = 'source_reviews/OuterElevenTenEightFourNineEighteen.json'
CODE = ['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']
SCOPE = {'accepted_inputs':43,'new_modules':1,'new_endpoints':1,'native_stages':3}
LIMITS = {'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
CLAIM = {'task':{'taskId':'p196-r64-eight18-native-43-1-1','agentNumber':64,'owner':'bowen','fence':4,'updatedAt':1798253264565,'expiresAt':1798254164565,'status':'active','resultEventId':None}}
BLOCKERS = ['PENDING_INDEPENDENT_CONTROL_REVIEW','PENDING_ROOT_FRESH_OWNERSHIP_ROUTE_AND_FINALIZATION_CHECKS']
checks = []
def ck(name, ok, evidence=None):
    row = {'name':name,'passed':bool(ok)}
    if evidence is not None: row['evidence']=evidence
    checks.append(row)
    if not ok: raise AssertionError(name)
def raw(path):
    path=Path(path)
    ck('regular:'+str(path),path.is_file() and not path.is_symlink())
    return path.read_bytes()
def pin(data):
    if isinstance(data,str): data=data.encode('utf-8')
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'mode':'100644'}
def J(x): return (json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
def readj(path): return json.loads(raw(path))
def equal_pin(data, p, name):
    q=pin(data)
    ck('bytes:'+name,q['bytes']==p['bytes'])
    ck('sha256:'+name,q['sha256']==p['sha256'])
    ck('Git_blob:'+name,q['git_blob_sha1']==p.get('git_blob_sha1',p.get('git_blob')))
    return q
def tree_hash(files):
    root={}
    for name,p in files.items():
        node=root
        parts=name.split('/')
        for part in parts[:-1]: node=node.setdefault(part,{})
        node[parts[-1]]=p['git_blob_sha1']
    def rec(node):
        rows=[]
        for name,v in node.items():
            if isinstance(v,dict): mode='40000'; sha=rec(v); sort=(name+'/').encode()
            else: mode='100644'; sha=v; sort=name.encode()
            rows.append((sort,mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(sha)))
        body=b''.join(v for _,v in sorted(rows))
        return hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
    return rec(root)

custody=readj(FAIL/'BOOTSTRAP_BINDINGS.json')
base_pins={r['path']:{k:r[k] for k in ('bytes','sha256','git_blob_sha1','mode')} for r in custody['rows']}
ck('actual_baseline_count',len(base_pins)==1034)
ck('actual_baseline_tree',tree_hash(base_pins)==BASE_TREE)
base={}
for name,p in base_pins.items():
    data=raw(BASE/name); equal_pin(data,p,'baseline/'+name); base[name]=data
oldpins=json.loads(base['gate_pins.json'])
oldreview=json.loads(base['INDEPENDENT_CONTROL_REVIEW.json'])
ck('old_actual_control_descriptor',oldpins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pin(base['INDEPENDENT_CONTROL_REVIEW.json'])['sha256']})
ck('genuine_prior_control_approval',oldreview['status']=='PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE')
ck('genuine_prior_immutable_map',oldreview['approved_immutable_input_sha256']=={k:v for k,v in oldpins['files'].items() if k!='INDEPENDENT_CONTROL_REVIEW.json'})
ck('genuine_prior_1032_map',len(oldreview['approved_immutable_input_sha256'])==1032)
ck('old_scope_limits',oldpins['new_scope']==SCOPE and oldpins['limits']==LIMITS)

files=dict(base_pins); bodies={}; origins={}; changed={}
def put(name,data,origin=None):
    if isinstance(data,str): data=data.encode()
    p=pin(data)
    if name in base_pins and p!=base_pins[name]:
        history=HIST+name
        files[history]=base_pins[name]
        origins[history]={'commit':BASE_COMMIT,'path':BASE_ROOT+'/'+name,'role':'EXACT_OVERWRITTEN_FAILED_REPAIR1_BODY'}
        changed[name]={'before':base_pins[name],'after':p,'historical_copy':history}
    files[name]=p; bodies[name]=data
    origins[name]=origin or {'role':'CURRENT_AUTHORED_CONTROL_DATA'}
def js(name,obj): put(name,J(obj))
def copy_packet(folder,prefix,origin_commit,origin_root):
    count=0
    for path in sorted(folder.rglob('*')):
        if path.is_file():
            ck('no_private_transfer_file',path.name!='TRANSFER_PRIVATE.json')
            rel=path.relative_to(folder).as_posix()
            put(prefix+rel,raw(path),{'commit':origin_commit,'path':origin_root+'/'+rel,'role':'UNCHANGED_COMPLETE_AUTHORITY_BODY'})
            count+=1
    return count
source_manifest=readj(SRC/'SOURCE_MANIFEST.json')
for name,p in source_manifest['files'].items(): equal_pin(raw(SRC/name),p,'source/'+name)
ck('19_source_files',copy_packet(SRC,SP,SRC_COMMIT,SRC_ROOT)==19)
ck('8_genuine_review_files',copy_packet(REV,RP,REV_COMMIT,SRC_ROOT)==8)
ck('46_failed_original_custody_files',copy_packet(FAIL,FP,FAIL_COMMIT,BASE_ROOT+'/actual_51884678468_1')==46)
peer_readback=raw(HERE/'PEER_SOURCE_READBACK.json')
ck('peer_readback_exact',pin(peer_readback)['sha256']=='dd1d1b8af93715fe65f07f163c9af927cbc24c595cb5ca5a7b0a0e057f3d4a05')
put(RP+'SOURCE_READBACK.json',peer_readback,{'commit':'999509717db5a5754bafc0bb03268914afc5e0ef','path':'research/checkpoints/f86-eight18-explicit-carry-independent-readback-20261225/SOURCE_READBACK.json','role':'GENUINE_SOURCE_REVIEW_READBACK'})
failure_readback=raw(SRC/'original_repair1_failure/SOURCE_READBACK.json')
ck('failure_readback_exact',pin(failure_readback)['sha256']=='3ff08502c04e69767c3f04ee1dbf9f0fb064dc702b262ba41c058ce1dbc10738')
put(FP+'SOURCE_READBACK.json',failure_readback,{'commit':FAIL_READBACK,'path':BASE_ROOT+'/actual_51884678468_1/SOURCE_READBACK.json','role':'FAILED_ORIGINAL_CUSTODY_READBACK'})
review=json.loads(bodies[RP+'INDEPENDENT_SOURCE_REVIEW.json'])
bindings=json.loads(bodies[RP+'INDEPENDENT_BINDINGS.json'])
rp=pin(bodies[RP+'INDEPENDENT_SOURCE_REVIEW.json']); bp=pin(bodies[RP+'INDEPENDENT_BINDINGS.json'])
ck('genuine_current_review_hash',rp['bytes']==23439 and rp['sha256']=='523c9ebf798ecfe957892d813bd9604bc6a956a1ae58dc857ab42d6d6652f1dc')
ck('genuine_current_companion_hash',bp['bytes']==371836 and bp['sha256']=='e39797cb0316cd43bec4a9c3b280a49c24df227f55e22b8556ca5902e0470e14')
for row in json.loads(peer_readback)['readbacks']: equal_pin(bodies[RP+row['path']],row,'peer_review/'+row['path'])
source=bodies[SP+'draft/OuterElevenTenEightFourNineEighteen.lean.txt']; audit=bodies[SP+'draft/ImportedAudit.lean.txt']
sp=pin(source); ap=pin(audit)
ck('current_source_exact',sp['bytes']==30052 and sp['sha256']=='20aab6b2f3c064eb0cd3c6c5a3cc799b6caa8c8131d64ea4b735d834820ae0df')
ck('unchanged_audit',audit==base[AUDIT_FILE])
literal=source.decode().split('theorem '+review['endpoint'].rsplit('.',1)[1],1)[1].split(' := by',1)[0]
audit_literal=audit.decode().split('\nexample',1)[1].split(' :=',1)[0]
ck('complete_literal_type_and_audit',literal==audit_literal==review['full_type']==review['full_literal_type']==review['literal_full_type'])
ck('literal_telescope',review['public_telescope']==literal.split(' :\n',1)[0]+' :\n')
ck('literal_audit_text',review['full_audit_text']==audit.decode())
ck('original_literal_endpoint',literal==json.loads(base['ENDPOINTS.json'])['endpoints'][0]['literal_type'])
ck('accepted43_manifest_exact',bodies[SP+'ACCEPTED_INPUTS43.json']==base['eight18_source/ACCEPTED_INPUTS43.json'])
ck('review_scope_schema',review['schema']==1 and review['status']=='PASS_UNCOMPILED' and review['candidate']['commit']==SRC_COMMIT and review['exact_source_scope']=={'new_modules':1,'endpoints':1})
ck('review_companion_schema',bindings['schema']==1 and bindings['status']=='PASS_DATA_ONLY' and bindings['candidate']==review['candidate'] and bindings['check_count']==278 and bindings['failed']==[])
for row in bindings['current_complete_body_bindings']: equal_pin(bodies[SP+row['path']],row,'reviewed_source19/'+row['path'])
ck('review_limitations',all(x is False for x in review['limitations'].values()))
authority={MODULE:{'file':REVIEW_FILE,'bytes':rp['bytes'],'sha256':rp['sha256'],'review_commit':REV_COMMIT,'candidate_commit':SRC_COMMIT}}
controller=base['run_gate.py'].decode(); controller_groups=[]
def crep(label,before,after,count=1):
    global controller
    ck('controller_edit_count:'+label,bool(before) and controller.count(before)==count)
    controller=controller.replace(before,after)
    controller_groups.append({'label':label,'old':before,'new':after,'count':count})
crep('CURRENT_SOURCE_SHA256',oldpins['targets'][0]['source_sha256'],sp['sha256'])
old_auth=next(x for x in controller.splitlines() if x.startswith('EXACT_SOURCE_AUTHORITIES = '))
crep('GENUINE_CURRENT_SOURCE_AUTHORITY',old_auth,'EXACT_SOURCE_AUTHORITIES = '+json.dumps(authority,separators=(',',':')))
crep('FRESH_OWNED_BRANCH',"BRANCH = '"+oldpins['proposed_branch']+"'","BRANCH = '"+BRANCH+"'")
old_required="        'eight18_source_review/INDEPENDENT_SOURCE_REVIEW.json',\n"
new_required=old_required+''.join("        '"+x+"',\n" for x in [SP+'ACCEPTED_INPUTS43.json',SP+'PROOF_DELTA.json',SP+'SOURCE_MANIFEST.json',SP+'draft/OuterElevenTenEightFourNineEighteen.lean.txt',SP+'draft/ImportedAudit.lean.txt',RP+'INDEPENDENT_SOURCE_REVIEW.json',RP+'INDEPENDENT_BINDINGS.json',FP+'OUTCOME.json',FP+'original/r64-eight18-native/evidence/OuterElevenTenEightFourNineEighteen.compile.log'])
crep('CURRENT_REVIEW_REQUIRED_BODY_SET',old_required,new_required)
start=controller.rfind('\n',0,controller.index('source_review["exact_source_scope"]'))+1
end=controller.index('        accepted_row = read_json(packet / "eight18_source/ACCEPTED_INPUTS43.json")',start)
new_guard='''             and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
             and source_review["original_binders"] == source_review["original_public_binders"] == 17
             and source_review["original_premises"] == source_review["original_telescope_premises"] == 14
             and source_review["accepted_input_scope"] ==
                 {"accepted_inputs": 43, "pending_dependencies": 0, "source_nodes": 44,
                  "project_edges": 80, "standard_edges": 5,
                  "sole_direct_import": "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"}
             and source_review["accepted_input_review"]["manifest"]["sha256"] ==
                 digest(packet / "explicit_carry_source/ACCEPTED_INPUTS43.json") ==
                 digest(packet / "eight18_source/ACCEPTED_INPUTS43.json")
             and all(source_review["accepted_input_review"][k] is True for k in
                     ("whole_manifest_equals_prior", "all43_source_object_trace_key_mode_records_exact",
                      "original_unknown_and_null_fields_preserved", "only_target_source_hash_changes_in_closure"))
             and source_review["accepted_input_review"]["pending_current_object"] is None
             and source_review["accepted_input_review"]["new_native_acceptance"] is False
             and source_review["accepted_input_review"]["fresh_runtime_restoration_performed"] is False
             and source_review["accepted_input_review"]["genuine_prior_source_review"] ==
                 "6e1925da747010992adc74dd9a0f6b8230b8b71f"
             and source_review["static_verification"]["check_count"] == 278
             and source_review["static_verification"]["failed"] == []
             and source_review["static_verification"]["complete_current_files"] == 19
             and source_review["static_verification"]["actual_current_git_file_bindings"] == 19
             and source_review["static_verification"]["source_delta_groups"] == 1
             and source_review["static_verification"]["theorem_headers"] == 36
             and source_review["proof_review"]["private_proof"] == "a9_cases"
             and source_review["proof_review"]["new_premises"] == 0
             and source_review["proof_review"]["new_declarations"] == 0
             and all(source_review["proof_review"][k] is True for k in
                     ("exact_forward", "exact_inverse", "all36_theorem_headers_exact",
                      "full8830_public_suffix_exact", "all_other_source_bytes_exact",
                      "imports_options_unchanged"))
             and source_review["blocking_findings"] == []
             and all(source_review["limitations"][k] is False for k in
                     ("Lean_execution", "checker_execution", "controller_or_project_helper_execution",
                      "model_or_census_execution", "original_provider_acquisition", "ref_action",
                      "current_source_acceptance", "resource_fit_observed", "native_control_approval")),
             "Genuine current explicit-carry repair review or source-only qualification differs")
        need(digest(packet / "explicit_carry_review/INDEPENDENT_SOURCE_REVIEW.json") == authority["sha256"]
             and (packet / "explicit_carry_source/draft/OuterElevenTenEightFourNineEighteen.lean.txt").read_bytes() ==
                 (packet / target["source_file"]).read_bytes()
             and (packet / "explicit_carry_source/draft/ImportedAudit.lean.txt").read_bytes() ==
                 (packet / target["audit_file"]).read_bytes(),
             "Selected source/audit or genuine review alias differs")
        binding_path = packet / "explicit_carry_review/INDEPENDENT_BINDINGS.json"
        binding = read_json(binding_path)
        need(source_review["bindings"]["sha256"] == digest(binding_path) ==
                 "e39797cb0316cd43bec4a9c3b280a49c24df227f55e22b8556ca5902e0470e14"
             and source_review["bindings"]["bytes"] == binding_path.stat().st_size == 371836
             and binding["schema"] == 1 and binding["status"] == "PASS_DATA_ONLY"
             and binding["candidate"] == source_review["candidate"]
             and binding["check_count"] == 278 and binding["failed"] == []
             and len(binding["current_complete_body_bindings"]) == 19
             and all(binding["actions"][k] == 0 for k in
                     ("proof_execution", "model_execution", "project_helper_execution",
                      "controller_execution", "provider_original_acquisitions", "ref_mutations")),
             "Genuine current source-review companion differs")
        for row in binding["current_complete_body_bindings"]:
            selected = packet / "explicit_carry_source" / relative(row["path"])
            need(regular(selected) and selected.stat().st_size == row["bytes"]
                 and digest(selected) == row["sha256"]
                 and files["explicit_carry_source/" + row["path"]] == row["sha256"],
                 "Current source packet body differs: " + row["path"])
        failed = source_review["actual_failed_original"]
        need(failed["commit"] == "1e94e922aa8118fb80c57e0fe747c1cc0db2b11a"
             and failed["head"] == "50ee43c49b01f792bf5ba383e0e1e799233c77e3"
             and failed["run"] == 51884678468 and failed["job"] == 160411962012
             and failed["attempt"] == 1 and failed["returncode"] == 1
             and failed["stages"] == 1 and failed["new_objects"] == failed["replays"] == failed["imported_audits"] == 0
             and failed["recovery_sorryAx_rejected"] is True
             and failed["compile_log"]["sha256"] == digest(packet /
                 "actual_51884678468_1/original/r64-eight18-native/evidence/OuterElevenTenEightFourNineEighteen.compile.log"),
             "Authentic failed repair1 source diagnostic differs")
'''
crep('ACTUAL_GENUINE_REPAIR2_REVIEW_SCHEMA_AND_PACKET_BINDINGS',controller[start:end],new_guard)
start=controller.rfind('\n',0,controller.index('and source_review["literal_full_type"]'))+1
end=controller.index('             and endpoint["original_binders"]',start)
new_literal='''             and source_review["literal_full_type"] == source_review["full_literal_type"] ==
                 source_review["full_type"] == literal
             and source_review["literal_type_sha256"] == type_hash
             and source_review["public_telescope"] == literal.split(" :\\n", 1)[0] + " :\\n"
             and source_review["full_audit_text"] == audit_text
'''
crep('CURRENT_LITERAL_TYPE_SCHEMA',controller[start:end],new_literal)
inv=controller
for e in reversed(controller_groups):
    ck('controller_inverse_count:'+e['label'],inv.count(e['new'])==e['count'])
    inv=inv.replace(e['new'],e['old'])
ck('whole_controller_inverse',inv.encode()==base['run_gate.py'])
ast.parse(controller)
ck('controller_AST_syntax_only',True)
oldcode=base['run_gate.py'].decode()
suffix=oldcode[oldcode.index('def bind_restored('):]; main=oldcode[oldcode.index('def main():'):]
ss=oldcode.index('        def stage('); se=oldcode.index('        need(len(record["targets"])',ss); stage=oldcode[ss:se]
boundaries={'bind_restored_and_main':pin(suffix),'main':pin(main),'native_stage':pin(stage)}
ck('full_native3921',pin(stage)['bytes']==3921 and pin(stage)['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
ck('full_bind_restored_and_main_exact',controller[controller.index('def bind_restored('):]==suffix)
ck('restored_failure_propagates','if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"' in suffix)
workflow=base['WORKFLOW.yml'].decode(); workflow_groups=[]
def wrep(label,before,after,count=1):
    global workflow
    ck('workflow_count:'+label,workflow.count(before)==count)
    workflow=workflow.replace(before,after); workflow_groups.append({'label':label,'old':before,'new':after,'count':count})
wrep('FRESH_ROUTE_NAME_GROUP_PACKET_PATH_AND_ACTIVE_WORKFLOW','f86-eight18-proof-repair1-native','f86-eight18-explicit-carry-native',7)
wrep('EXACT_NEW_SOURCE_BYTE_PROJECTION_SIZE','"bytes":29824','"bytes":30052')
wrep('EXACT_NEW_SOURCE_BYTE_PROJECTION_HASH',oldpins['targets'][0]['source_sha256'],sp['sha256'])
inv=workflow
for e in reversed(workflow_groups): inv=inv.replace(e['new'],e['old'])
ck('whole_workflow_inverse',inv.encode()==base['WORKFLOW.yml'])
put('run_gate.py',controller); put('WORKFLOW.yml',workflow); put(SOURCE_FILE,source); put(REVIEW_FILE,bodies[RP+'INDEPENDENT_SOURCE_REVIEW.json'])
js('ACTUAL_NATIVE_CLAIM.json',CLAIM)
js('INDEPENDENT_CONTROL_REVIEW.json',{'schema':1,'status':'PENDING_INDEPENDENT_CONTROL_REVIEW','candidate_scope':SCOPE,'author':'/root/audit_existing','approved':False,'source_review':REV_COMMIT,'source_review_is_not_control_approval':True,'root_only_finalization':True,'execution_performed':False})
previous_control={'commit':'a3ed5ca72a51b9222c073ded24441f161cdc9c12','file':HIST+'INDEPENDENT_CONTROL_REVIEW.json',**base_pins['INDEPENDENT_CONTROL_REVIEW.json'],'status':oldreview['status']}

# Current metadata. Historical admission data remains unchanged and explicitly qualified.
ep=json.loads(base['ENDPOINTS.json']); ep['endpoints'][0]['source_candidate_commit']=SRC_COMMIT; js('ENDPOINTS.json',ep)
closure=json.loads(base['EXACT_SOURCE_CLOSURE.json']); closure['source_candidate_commit']=SRC_COMMIT; closure['source_graph_sha256']=files[SP+'EXACT_SOURCE_CLOSURE.json']['sha256']; js('EXACT_SOURCE_CLOSURE.json',closure)
js('BASELINE_CONTRACT.json',{'schema':1,'baseline_commit':BASE_COMMIT,'baseline_packet_root':BASE_ROOT,'baseline_packet_tree':BASE_TREE,'baseline_operative_bodies':1034,'baseline_status':'ACTUAL_REPAIR1_COMPILE_FAILED','current_scope':SCOPE,'baseline_scope':oldpins['new_scope'],'complete_failed_original_commit':FAIL_COMMIT,'complete_failed_original_readback':FAIL_READBACK,'overwritten_body_root':HIST,'genuine_prior_control_review':previous_control,'original43_records_and_providers_unchanged':True,'accepted43_source_object_trace_key_modes_exact':True,'per_process_limits_unchanged':LIMITS,'outer_minutes':90,'current_runtime_admission':False})
js('CLAIM_QUALIFICATION.json',{'schema':1,'source':'Exact genuine root-supplied service issuance snapshot','frozen_issuance_snapshot':True,'not_a_claim_of_current_TTL':True,'root_will_refresh_and_check_before_activation':True,'task':CLAIM['task'],'historical_previous_fence3_claim':HIST+'ACTUAL_NATIVE_CLAIM.json','no_retroactive_claim_rewrite':True,'previous_failed_fence3_outcome_commit':FAIL_COMMIT})
js('SCOPE.json',{'schema':1,'status':'DISABLED_REPAIR_SOURCE_REVIEWED_CONTROLS_PENDING','task':CLAIM['task']['taskId'],'agent':64,'owner':'bowen','fence':4,'scope':SCOPE,'module':MODULE,'endpoint':review['endpoint'],'original_binders':17,'original_premises':14,'added_public_premises':0,'branch':BRANCH,'workflow':WORKFLOW_PATH,'native_stages':['compile','official_replay','imported_audit'],'old_input_compiles':0,'old_input_replays':0,'old_input_audits':0,'Eight31_imported':False,'Eight42_compatibility_imported':False,'Eight49_imported':True,'new_object_accepted':False,'source_candidate':SRC_COMMIT,'source_review':REV_COMMIT,'actual_original_failure':FAIL_COMMIT})
js('SOURCE_STATUS.json',{'schema':1,'status':'PASS_UNCOMPILED','source_candidate':SRC_COMMIT,'source_review_commit':REV_COMMIT,'source':sp,'audit':ap,'genuine_source_review':rp,'original_failure_commit':FAIL_COMMIT,'original_compile_returncode':1,'original_error_locations':[{'line':83,'column':4},{'line':86,'column':4}],'recovered_sorryAx_rejected':True,'new_native_object':None,'current_source_execution':0,'source_or_audit_changed_by_control_author':False,'source_review_does_not_approve_controls':True,'actual_failed_original_retained':FP})
js('SOURCE_AUTHORITY.json',{'schema':1,'current_authority':authority,'current_source':sp,'unchanged_audit':ap,'genuine_current_review':{'commit':REV_COMMIT,'file':REVIEW_FILE,**rp},'genuine_companion':{'file':RP+'INDEPENDENT_BINDINGS.json',**bp},'genuine_readback':{'commit':'999509717db5a5754bafc0bb03268914afc5e0ef','file':RP+'SOURCE_READBACK.json',**pin(peer_readback)},'current_source_packet':SP,'current_source_review_packet':RP,'old_source_review':{'commit':'6e1925da747010992adc74dd9a0f6b8230b8b71f','file':HIST+REVIEW_FILE,**base_pins[REVIEW_FILE]},'schema_adaptation':'The genuine current review has exact_source_scope 1/1, accepted_input_scope 43/44/80/5, plain full literal type strings, 278 checks and boolean execution limitations. Its actual fields replace the historical 415-check proof-span descriptors. No review body or field is synthesized.','full_type_audit_and_public_premises_unchanged':True,'native_acceptance':None})
js('CONTROLLER_DELTA.json',{'schema':1,'baseline':{'commit':BASE_COMMIT,'file':HIST+'run_gate.py',**base_pins['run_gate.py']},'current':{'file':'run_gate.py',**pin(controller)},'groups':controller_groups,'exact_forward':True,'exact_inverse':True,'unchanged_boundaries':boundaries,'source_schema_adapter_only':True,'no_import_restoration_native_command_or_resource_change':True})
js('WORKFLOW_DELTA.json',{'schema':1,'baseline':{'commit':BASE_COMMIT,'file':HIST+'WORKFLOW.yml',**base_pins['WORKFLOW.yml']},'current':{'file':'WORKFLOW.yml',**pin(workflow)},'groups':workflow_groups,'exact_forward':True,'exact_inverse':True,'outer_timeout_minutes':90,'per_process_limits':LIMITS,'projection_scope_unchanged':True,'projected_source_pin_only_changed':True,'active_workflow_installed':False})
reuse=json.loads(base['CODE_REUSE.json']); reuse['baseline_commit']=BASE_COMMIT; reuse['source_review_schema_changes']='Bind genuine20b6 explicit-carry review and companion with exact actual string/type/count/limitation fields; preserve all historical source/acceptance reviews.'; reuse['native_main']=boundaries['main']; reuse['bind_restored_and_native_suffix']=boundaries['bind_restored_and_main']; js('CODE_REUSE.json',reuse)
proj=json.loads(base['ORIGINAL_BYTE_PROJECTION.json']); proj['workflow']=pin(workflow); proj['source']=sp
for key,val in proj['selected_files'].items():
    if isinstance(val,dict) and val.get('sha256')==oldpins['targets'][0]['source_sha256']: proj['selected_files'][key]={'bytes':sp['bytes'],'sha256':sp['sha256']}
js('ORIGINAL_BYTE_PROJECTION.json',proj)
js('ORIGINAL_FAILURE_BINDINGS.json',{'schema':1,'current_failed_repair1':{'commit':FAIL_COMMIT,'readback':FAIL_READBACK,'root':BASE_ROOT+'/actual_51884678468_1','local_alias':FP,'files':46,'source_head':BASE_COMMIT,'run':51884678468,'job':160411962012,'attempt':1,'compile_returncode':1,'compile_seconds':4.627966810999993,'compile_log_sha256':'5c2402c2c3db5093f0016283742025d16fa29653ff46d5316265c3473c95fa8f','source':base_pins[SOURCE_FILE],'rejected_recovery_axiom':'sorryAx','new_objects':0,'replays':0,'imported_audits':0,'all43_and5151_postchecks_passed':True},'historical_first_failure':{'commit':'58d0cd75f06bf77ca096e9b595e33e278b7157c8','prefix':'actual_51878673235_1/','files':33,'all_complete_bodies_unchanged':True},'original_reacquisition_by_control_author':0,'private_transfer_metadata_read_or_published':False})
js('AUTHORING_HISTORY.json',{'schema':1,'status':'AUTHOR_DATA_BUILD_HISTORY','events':[{'status':'PREPUBLICATION_DATA_BUILDER_FAILED','operation':'Bound exact review schema replacement','reason':'The first string anchor assumed fourteen leading spaces; the exact existing continued condition has thirteen. The builder stopped before state save or publication.','fix':'Anchor to the exact authenticated line boundary.'},{'status':'PREPUBLICATION_INSPECTION_FAILED','operation':'Print abbreviated metadata summary','reason':'A diagnostic output expression referenced undefined H after the requested source-closure fields printed. No stored body or candidate was changed.'},{'status':'FUNCTIONS_RUNTIME_RESET','reason':'The functions runtime was replaced and discarded unpublished store values. All authenticated local baseline/source/review/custody bytes remained intact.','recovery':'Rebuild only the unpublished controls from those exact locally authenticated bodies using this durable data-only builder. No proof, model or provider acquisition was repeated.'}],'all_events_before_candidate_publication':True,'source_proof_mutations':0,'archived_code_invocations':0,'native_processes':0,'provider_original_acquisitions':0,'ref_actions':0})
js('CONTROL_REVIEW_REQUIREMENTS.json',{'schema':1,'status_required':'PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE','approved_scope':SCOPE,'approved_limits':LIMITS,'approved_code_sha256':{k:files[k]['sha256'] for k in CODE},'approved_immutable_input_sha256':'Exact gate_pins.files excluding only INDEPENDENT_CONTROL_REVIEW.json.','approved_workflow_sha256':pin(workflow)['sha256'],'approved_input_handoff_sha256':files['ACCEPTED43_HANDOFF.json']['sha256'],'control_review_descriptor_exact_fields':['file','sha256'],'source_authority':authority,'original43_admission_required':True,'all43_original_records_unchanged':True,'first42_records_unchanged':True,'historical_source_manifest_preserved':True,'original_object_hosted_raw':True,'operative_provider':'Existing immutable repository_file source/object providers for accepted Eight49; original35 archive provider unchanged.','frozen_current_fence':4,'current_task_snapshot':CLAIM['task'],'fresh_current_lease_check_root_owned':True,'finalization':'Only genuine control review substitution, exact two-field descriptor/file hash, enabled=true and cleared blockers after root checks. Exact workflow installed only at the proposed fresh route.','original_failure_commit':FAIL_COMMIT,'original_control_review_sha256':base_pins['INDEPENDENT_CONTROL_REVIEW.json']['sha256'],'source_review_schema':'Genuine20b6 current proof-repair schema with278 checks, plain literal type strings and accepted_input_scope. Historical6e/f88 remain unchanged data.','source_repair_inverse':SP+'PROOF_DELTA.json','reviewer_independence_required':True,'control_author':'/root/audit_existing','control_author_prior_source_role':'Authored the original Eight18 theorem; root authored both proof repairs. Cap genuine current source review is bound unchanged.','current_control_approval':None})
js('FINALIZATION_CONTRACT.json',{'schema':1,'author_status':'DISABLED_UNAPPROVED','root_only_activation':True,'sole_candidate_parent':REV_COMMIT,'required_status':'PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE','control_review_descriptor_exact_fields':['file','sha256'],'immutable_map':'All current file pins except independent control review','required_approved_code_count':4,'current_fence':4,'allowed_root_finalization':['Substitute the genuine independent control receipt measured from its exact serialized body.','Rebind only that review file hash and exact {file,sha256} descriptor; enable and clear blockers only after all root checks.','Install exact reviewed WORKFLOW.yml at the proposed fresh workflow path.','Verify fresh live ownership, route nonuse, main handlers and final commit/tree/readbacks.'],'unchanged':['All immutable payloads','43 exact accepted records and original null/unknown fields','Four code files','Literal source/audit','Runtime and per-process limits','Native stage implementation'],'active_workflow_creation_by_author':False,'controller_execution_by_author':False,'fresh_branch':BRANCH,'fresh_workflow':WORKFLOW_PATH,'actual_failed_parent':BASE_COMMIT,'complete_failed_custody':FAIL_COMMIT,'original_enabled_fence3_preserved':HIST,'historical_fences_unchanged':True})
js('READINESS_AND_FINALIZATION.json',{'schema':1,'enabled':False,'blockers':BLOCKERS,'source_review':'GENUINE_PASS_UNCOMPILED','input43_authority':'GENUINE_ACCEPTED_ORIGINALS_BOUND_AS_DATA','current_physical_restoration':'NOT_PERFORMED','current_runtime_verification':'NOT_PERFORMED','controller_check':'NOT_INVOKED','independent_controls':'PENDING','native_acceptance':None,'original_failure_preserved':FAIL_COMMIT,'root_only':True,'claim_snapshot_not_live_TTL':True,'source_proof_repair_only':True,'genuine_current_source_review':REV_COMMIT,'current_claim_fence':4,'fresh_route':BRANCH})
historical=[k for k in base if '/' not in k and re.match(r'^(FENCE3_|RETRY1_|REPAIR1_CHANGE|INPUT_MANIFEST_DELTA|SOURCE_ADMISSION_RESOLUTION)',k)]
js('HISTORICAL_METADATA.json',{'schema':1,'status':'PRESERVED_HISTORICAL_DATA_NOT_CURRENT_APPROVAL','files':[{'path':k,**base_pins[k]} for k in historical],'explanation':'These complete inherited records retain their original source/fence/control meanings and are not current route, proof review or control approval. SOURCE_ADMISSION_RESOLUTION remains the exact accepted49 admission resolver input required by unchanged validation.','current_source_authority':'SOURCE_AUTHORITY.json','current_scope':'SCOPE.json','current_controls_requirements':'CONTROL_REVIEW_REQUIREMENTS.json','current_claim':'ACTUAL_NATIVE_CLAIM.json','current_deltas':['CONTROLLER_DELTA.json','WORKFLOW_DELTA.json','CONFIG_DELTA.json'],'overwritten_actual_baseline':HIST,'older_failed_approvals_do_not_imply_acceptance':True})
js('PROVENANCE.json',{'schema':1,'source_candidate':SRC_COMMIT,'source_review':REV_COMMIT,'original_source_author':'/root/audit_existing','current_source_proof_repair_author':'/root','current_source_reviewer':'/root/cap_continuation','current_controller_author':'/root/audit_existing','independent_controller_reviewer':'PENDING_GENUINE_PEER_REVIEW','prior_roles':'Audit authored original Eight18 source and independently published current failed-original custody. Root authored mathematical repairs. Cap reviewed those repairs and authored prior repair1 controls; root independently reviewed and activated that prior gate. Current control authorship is not source or control self-approval.','baseline':{'commit':BASE_COMMIT,'root':BASE_ROOT,'tree':BASE_TREE,'bodies':1034},'genuine_baseline_control':previous_control,'original_failure':{'commit':FAIL_COMMIT,'readback':FAIL_READBACK,'bodies':46,'run':51884678468},'all43_records_providers_unchanged':True,'source_review_body_unchanged':True,'historical_metadata_index':'HISTORICAL_METADATA.json','current_source_alias':SP,'current_source_review_alias':RP,'original_archive_or_provider_acquisitions':0,'Library_rematerializations_by_current_author':0,'controller_or_helper_calls':0,'Lean_or_checker_calls':0,'finite_model_calls':0,'ref_actions':0,'claim_live_TTL_asserted':False})
put('README.md','''# Eight18 explicit-carry repair2 — disabled native packet

This inactive packet selects the exact 30,052-byte root-authored repair at fcea33c4 with Cap's genuine independent source review20b6a053. It retains the full original17 binders,14 premises, explicit branch arrows and literal3,070-byte audit. Source status is PASS_UNCOMPILED; current control approval and native acceptance remain pending.

The baseline is actual failed repair1 bootstrap50ee43c4. All1,034 baseline bodies remain exact either in place or under prior/repair1_failed_f3. The complete46-body original custody and its readback are included under actual_51884678468_1. Its only two printed errors were a9_cases omega goals at lines83 and86. Recovered sorryAx is rejected, and earlier failed attempts are not acceptance.

The43 accepted source/object records, nullable trace/key/mode provenance,5,151 runtime records, three helpers, full restoration/native main and3,921-byte native stage span remain exact. The workflow retains90 minutes overall and8GiB, oneCPU,1,200 CPU/wall seconds and64MiB stack per process. Only the owned route and selected source projection change. Sealed bootstrap/log/source/audit/object projection stays complete and bounded.

The operative review descriptor has exactly file and sha256. ACTUAL_NATIVE_CLAIM.json is the genuine historical fence4 issuance snapshot; root owns a fresh live lease check before activation. No active workflow or ref is created by this preparation.

The control author authored the original Eight18 source but did not author the current proof repair or its independent review. Current control approval requires a genuine peer review. Root alone finalizes, activates and collects the original native result. No controller/helper/Lean/checker/model/provider-original/ref operation was performed. HISTORICAL_METADATA.json distinguishes inherited records from current operative authority.
''')

# Reserve dependency maps before recording a complete original-body preservation plan.
for name in ['PACKAGE.json','AUTHOR_STATIC_CHECKS.json','BASELINE_PRESERVATION.json','CONFIG_DELTA.json','METADATA_DELTA.json','SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json']:
    js(name,{'schema':1,'status':'TEMPORARY_AUTHOR_MAP_RESERVATION_NOT_PUBLISHED'})
put('authoring/build_controls.py',Path(__file__).read_bytes())
currentpins={k:v for k,v in oldpins.items() if k!='files'}
currentpins.update(enabled=False,targets=[{**t,'source_sha256':sp['sha256'],'source_bytes':sp['bytes']} for t in oldpins['targets']],control_review={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':files['INDEPENDENT_CONTROL_REVIEW.json']['sha256']},native_task_fence=4,activation_blockers=BLOCKERS,proposed_branch=BRANCH,proposed_workflow=WORKFLOW_PATH,source_authorities=authority,new_source_commit=SRC_COMMIT,new_source_review_commit=REV_COMMIT)
nonfiles_before={k:v for k,v in oldpins.items() if k!='files'}
config_groups=[{'field':k,'before':nonfiles_before[k],'after':v} for k,v in currentpins.items() if nonfiles_before[k]!=v]
inv=dict(currentpins)
for e in reversed(config_groups): inv[e['field']]=e['before']
ck('10_config_groups',len(config_groups)==10)
ck('config_nonfiles_inverse',inv==nonfiles_before)
js('CONFIG_DELTA.json',{'schema':1,'baseline_commit':BASE_COMMIT,'baseline_file':HIST+'gate_pins.json','groups':config_groups,'group_count':len(config_groups),'exact_nonfiles_forward':True,'exact_nonfiles_inverse':True,'file_map_inverse':'For every one of the1,034 baseline paths, BASELINE_PRESERVATION.json identifies an identical current file or exact historical copy. Rebuild the old pins from the retained original bytes, not inferred new approvals. Current maps are independently verifiable from actual Git bodies.','current_file_map_excludes_only':'gate_pins.json','independent_immutable_map_excludes_only':['gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json']})
js('PACKAGE.json',{'schema':1,'status':'DISABLED_SOURCE_REVIEWED_CONTROL_PENDING','packet_root':ROOT,'sole_parent':REV_COMMIT,'baseline':BASE_COMMIT,'baseline_packet_tree':BASE_TREE,'original_failure':FAIL_COMMIT,'scope':SCOPE,'native_task_fence':4,'source':sp,'audit':ap,'source_review':rp,'source_candidate':SRC_COMMIT,'source_review_commit':REV_COMMIT,'current_body_count':len(files),'baseline_operative_bodies':1034,'overwritten_baseline_copies':len(changed),'original_failure_bodies':46,'current_source_bodies':19,'current_review_bodies':8,'controller_delta_groups':len(controller_groups),'workflow_delta_groups':len(workflow_groups),'config_delta_groups':len(config_groups),'native_stage':boundaries['native_stage'],'native_acceptance':None,'controller_invoked':False,'project_helper_invoked':False,'source_executed':False,'model_evaluated':False,'provider_original_acquisition':False,'ref_action':False,'full_remote_readback':'A separate immutable receipt authenticates the published tree, changed bodies and exact reused originals.'})
preserved=[]
for name,p in base_pins.items():
    loc=HIST+name if name in changed else name
    ck('preserved_original:'+name,files[loc]==p)
    preserved.append({'original_path':name,'preserved_path':loc,**p})
js('BASELINE_PRESERVATION.json',{'schema':1,'baseline_commit':BASE_COMMIT,'baseline_root':BASE_ROOT,'baseline_packet_tree':BASE_TREE,'baseline_body_count':1034,'current_body_count':len(files),'unchanged_in_place':1034-len(changed),'exact_overwritten_history_copies':len(changed),'all_baseline_bodies_preserved':True,'rows':preserved,'first_failure33_preserved':True,'second_failure46_preserved':True,'original43_records_and_providers_unchanged':True,'runtime5151_and_helpers_unchanged':True})
generated={'SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','METADATA_DELTA.json','AUTHOR_STATIC_CHECKS.json','BASELINE_PRESERVATION.json'}
metarows=[{'path':name,'before':old['before'],'after':files[name],'historical_copy':old['historical_copy']} for name,old in sorted(changed.items()) if name not in generated]
js('METADATA_DELTA.json',{'schema':1,'baseline_commit':BASE_COMMIT,'status':'EXACT_BODY_REPLACEMENTS_WITH_FULL_ORIGINAL_COPIES','rows':metarows,'generated_maps':sorted(generated),'generated_map_inverse':'All generated baseline bodies are retained byte-exact under prior/repair1_failed_f3. Current hashes are provided by gate_pins and the separately published complete readback; self-hashes are not invented.','forward':'Replace only listed complete bodies; add only explicitly bound source/review/failure/author metadata and historical copies.','inverse':'Restore all changed baseline paths from their byte-identical historical copies and remove current-only additions.','no_original_baseline_mutation':True})

# Strict data checks. AST parsing checks syntax only; project code is never imported or invoked.
for name in CODE:
    ast.parse((bodies.get(name) or base[name]).decode())
    ck('code_AST_only:'+name,True)
for name in CODE[1:]: ck('unchanged_helper:'+name,files[name]==base_pins[name])
for name in ['accepted_imports.json','ACCEPTED43_HANDOFF.json','runtime_manifest.json','SOURCE_ADMISSION_RESOLUTION.json',AUDIT_FILE]: ck('unchanged_authority:'+name,files[name]==base_pins[name])
ck('current_source_review_manifest_equality',json.loads(bodies[SP+'ACCEPTED_INPUTS43.json'])==json.loads(base['eight18_source/ACCEPTED_INPUTS43.json']))
accepted=json.loads(base['accepted_imports.json']); accepted_source=json.loads(bodies[SP+'ACCEPTED_INPUTS43.json'])
ck('43_complete_records',len(accepted['imports'])==43 and accepted['imports']==accepted_source['imports'])
ck('same_providers',accepted['providers']==accepted_source['providers'])
ck('source_scope17_14',review['original_binders']==17 and review['original_premises']==14)
ck('source_only_guard_false',all(v is False for v in review['limitations'].values()))
ck('failed_original_not_accepted',review['actual_failed_original']['new_objects']==0 and review['actual_failed_original']['recovery_sorryAx_rejected'] is True)
ck('fence4_issuance_window',CLAIM['task']['fence']==4 and CLAIM['task']['expiresAt']-CLAIM['task']['updatedAt']==900000)
ck('no_active_workflow_path',not any(n.startswith('.github/') for n in files))
ck('full_restore_main_exact',controller[controller.index('def bind_restored('):].encode()==suffix.encode())
for name in base:
    if name.startswith('actual_51878673235_1/'): ck('first_failure_exact:'+name,files[name]==base_pins[name])
ck('current_manifest_descriptor',currentpins['closure']=={'file':'accepted_imports.json','sha256':files['accepted_imports.json']['sha256'],'expected_import_count':43})
ck('review_descriptor_exact_fields',set(currentpins['control_review'])=={'file','sha256'})
ck('current_gate_disabled',currentpins['enabled'] is False and len(currentpins['activation_blockers'])==2)
ck('source_review_is_genuine',review['candidate']['commit']==SRC_COMMIT and review['blocking_findings']==[])
js('AUTHOR_STATIC_CHECKS.json',{'schema':1,'status':'PASS_AUTHOR_DATA_CHECKS_NOT_INDEPENDENT_APPROVAL','check_count':len(checks),'failed':[],'checks':checks,'source_status':'PASS_UNCOMPILED','control_approval':'PENDING','actions':{'controller_invocations':0,'helper_invocations':0,'Lean_or_checker_processes':0,'model_evaluations':0,'original_provider_acquisitions':0,'ref_actions':0},'limitations':'Data identities, exact inverse, AST syntax and literal fields only. No current restored runtime or target compilation is claimed.'})

exclude={'SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json'}
manifest_rows={k:files[k] for k in sorted(files) if k not in exclude}
js('SOURCE_MANIFEST.json',{'schema':1,'packet_root':ROOT,'sole_parent':REV_COMMIT,'status':'DISABLED_CURRENT_SOURCE_AND_CONTROL_DATA','row_count':len(manifest_rows),'excludes':sorted(exclude),'rows':manifest_rows})
exclude={'BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json'}
body_rows={k:files[k] for k in sorted(files) if k not in exclude}
js('BODY_BINDINGS.json',{'schema':1,'packet_root':ROOT,'row_count':len(body_rows),'excludes':sorted(exclude),'rows':body_rows})
currentpins['files']={k:files[k]['sha256'] for k in sorted(files) if k!='gate_pins.json'}
js('gate_pins.json',currentpins)
assert json.loads(bodies['PACKAGE.json'])['current_body_count']==len(files)
assert json.loads(bodies['PACKAGE.json'])['overwritten_baseline_copies']==len(changed)
assert len(currentpins['files'])==len(files)-1
assert len(manifest_rows)==len(files)-4
assert len(body_rows)==len(files)-3
assert set(currentpins['files'])==set(files)-{'gate_pins.json'}
for name,value in currentpins['files'].items(): assert value==files[name]['sha256'],name
assert pin(bodies['INDEPENDENT_CONTROL_REVIEW.json'])['sha256']==currentpins['control_review']['sha256']
for name in base_pins:
    where=HIST+name if name in changed else name
    assert files[where]==base_pins[name],name
for name in bodies: assert pin(bodies[name])==files[name],name

# Materialize a fresh packet using hardlinks only for immutable originals and atomic replacements.
attempt=1
while (HERE/('packet_attempt'+str(attempt))).exists(): attempt+=1
OUT=HERE/('packet_attempt'+str(attempt)); OUT.mkdir(parents=True)
for name,p in files.items():
    dest=OUT/name; dest.parent.mkdir(parents=True,exist_ok=True)
    if name in bodies:
        tmp=dest.with_name(dest.name+'.author-tmp')
        tmp.write_bytes(bodies[name]); os.chmod(tmp,0o644); os.replace(tmp,dest)
    else:
        source_name=name[len(HIST):] if name.startswith(HIST) else name
        old=BASE/source_name
        assert old.is_file() and not old.is_symlink(),name
        if old.stat().st_dev==dest.parent.stat().st_dev: os.link(old,dest)
        else: dest.write_bytes(old.read_bytes()); os.chmod(dest,0o644)
actual={}
for path in sorted(OUT.rglob('*')):
    if path.is_file():
        assert not path.is_symlink(),str(path)
        name=path.relative_to(OUT).as_posix(); data=path.read_bytes(); actual[name]=pin(data)
        assert actual[name]==files[name],name
        assert path.stat().st_mode&0o777==0o644,name
assert actual==files
for name,p in base_pins.items(): assert pin((BASE/name).read_bytes())==p,name
summary={'schema':1,'status':'PASS_AUTHOR_COMPLETE_LOCAL_DATA_BINDINGS','root':ROOT,'sole_parent':REV_COMMIT,'parent_tree':PARENT_TREE,'local_packet':str(OUT),'file_count':len(files),'total_bytes':sum(p['bytes'] for p in files.values()),'packet_tree':tree_hash(files),'controller':pin(controller),'workflow':pin(workflow),'gate_pins':pin(bodies['gate_pins.json']),'source':sp,'audit':ap,'scope':SCOPE,'fence':4,'controller_groups':len(controller_groups),'workflow_groups':len(workflow_groups),'config_groups':len(config_groups),'changed_baseline':len(changed),'added_relative_to1034':len(set(files)-set(base_pins)),'unchanged_baseline':len(set(base_pins)-set(changed)),'source_manifest_rows':len(manifest_rows),'body_binding_rows':len(body_rows),'pin_rows':len(currentpins['files']),'immutable_approval_rows':len(currentpins['files'])-1,'author_checks':len(checks),'full_native_boundaries':boundaries,'actions':{'controller_or_helper_invocations':0,'Lean_or_checker_invocations':0,'model_evaluations':0,'original_provider_acquisitions':0,'ref_actions':0},'files':files,'origins':origins,'changed':changed,'new_body_paths':sorted(bodies)}
(HERE/'BUILD_RESULT.json').write_bytes(J(summary))
(HERE/'LOCAL_PACKET_PATH.txt').write_text(str(OUT)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k not in ('files','origins','changed','new_body_paths')},indent=2))
