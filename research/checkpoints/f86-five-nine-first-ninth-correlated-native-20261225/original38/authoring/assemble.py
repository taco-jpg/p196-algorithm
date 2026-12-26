#!/usr/bin/env python3
"""Author disabled controls as data. Never import or invoke any archived helper."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import re
import shutil

ROOT = Path('/home/agent/uniform_first38_simp_gate_0001')
PACKET = ROOT / 'packet'
BASE = Path('/home/agent/root_five_nine38_recdepth_original_51881502003/original/r64-five-nine-eighth-first-bootstrap')
SOURCE_PACKET = Path('/home/agent/root_five_nine_first_simp_source/packet')
FAILURE = Path('/home/agent/uniform_five38_recdepth_custody_0001/packet')
NEW_ROOT = 'research/checkpoints/f86-five-nine-eighth-first-simp-repair-native-20261225'
NEW_BRANCH = 'research/f86-five-nine-eighth-first-simp-repair-native-20261225'
NEW_WORKFLOW = '.github/workflows/research-f86-five-nine-eighth-first-simp-repair-native-20261225.yml'
OLD_HEAD = '932bfeebcd8939dfa7973f74be897316a399f957'
SOURCE_COMMIT = '184a4cdbdb96d12c3e1b0526365ffed9d4c74ae3'
SOURCE_ROOT = 'research/checkpoints/f86-five-nine-eighth-first-simp-repair-source-20261225'
FAILURE_COMMIT = 'ddf0c127e6dfd11c359d2cd39da256d3858eaef5'
OLD_SOURCE = 'ba22590275646b7b035ba2a0661e25d95cdbbf54b67587fe07cc80968aebe536'
NEW_SOURCE = 'c0875e6205c92e08a24e75e7827240308461e07403b71deef7a95d0ef46db30b'
AUDIT_SHA = 'e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3'
MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport'
ENDPOINT = MODULE + '.actual196_0001000_eleven_five_nine_eighth_first_support'
PRIOR = 'prior/simp_repair_failed_recdepth/'
CLAIM = {'taskId':'p196-r64-five-nine-eighth-first-native-38-1-1','agentNumber':64,'owner':'bowen','fence':4,
         'expiresAt':1798253297245,'status':'active','resultEventId':None,'updatedAt':1798252397245}
ACTION_ZERO = {'controller_invocations':0,'helper_invocations':0,'Lean_processes':0,'checker_processes':0,
               'model_evaluations':0,'provider_or_artifact_acquisitions':0,'old_replays':0,'refs_changed':0}
CHECKS = []


def h(data): return hashlib.sha256(data).hexdigest()
def ident(data):
    return {'bytes':len(data),'sha256':h(data),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'mode':'100644'}
def js(value): return (json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode()
def readj(path): return json.loads(path.read_bytes())
def check(ok, label):
    CHECKS.append({'check':label,'passed':bool(ok)})
    if not ok: raise ValueError(label)
def put(name, data):
    if isinstance(data,str): data=data.encode()
    target=PACKET/name;target.parent.mkdir(parents=True,exist_ok=True)
    old=BASE/name
    if old.is_file() and old.read_bytes()!=data:
        prior=PACKET/PRIOR/name;prior.parent.mkdir(parents=True,exist_ok=True)
        prior.write_bytes(old.read_bytes());prior.chmod(0o644)
    target.write_bytes(data);target.chmod(0o644)
def json_put(name,value): put(name,js(value))
def files(): return {p.relative_to(PACKET).as_posix():p.read_bytes() for p in sorted(PACKET.rglob('*')) if p.is_file()}
def fixed_replace(text,before,after,label,changes,count=1):
    check(text.count(before)==count,'unique/exact replacement count:'+label)
    updated=text.replace(before,after,count)
    check(updated.count(after)==count,'exact inverse replacement count:'+label)
    check(updated.replace(after,before,count)==text,'inverse:'+label)
    changes.append({'label':label,'count':count,'before':before,'after':after})
    return updated
def full_inverse(original,current,changes,label):
    s=original
    for change in changes:
        check(s.count(change['before'])==change['count'],label+':forward exact occurrence:'+change['label'])
        s=s.replace(change['before'],change['after'],change['count'])
    check(s==current,label+':whole forward')
    for change in reversed(changes):
        check(s.count(change['after'])==change['count'],label+':reverse exact occurrence:'+change['label'])
        s=s.replace(change['after'],change['before'],change['count'])
    check(s==original,label+':whole inverse')
def delta_record(name,original,current,changes):
    full_inverse(original,current,changes,name)
    return {'schema':1,'baseline_commit':OLD_HEAD,'baseline_file':PRIOR+name,'current_file':name,
            'before':ident(original.encode()),'after':ident(current.encode()),'groups':len(changes),
            'changes':changes,'forward_exact':True,'inverse_exact':True,'archived_code_executed':False}


def main():
    authority=readj(ROOT/'review_authority.json')
    review_commit=authority['review_commit']
    review_root=Path(authority['local_review_directory'])
    review_bytes=(review_root/'INDEPENDENT_SOURCE_REVIEW.json').read_bytes()
    binding_bytes=(review_root/'INDEPENDENT_BINDINGS.json').read_bytes()
    review=readj(review_root/'INDEPENDENT_SOURCE_REVIEW.json')
    companion=readj(review_root/'INDEPENDENT_BINDINGS.json')
    check(ident(review_bytes)==authority['review_identity'],'actual independently published review bytes')
    check(ident(binding_bytes)==authority['binding_identity'],'actual independently published bindings bytes')
    check(review['schema']==1 and review['status']=='PASS_UNCOMPILED','genuine source approval schema/status')
    check(review['candidate']['commit']==SOURCE_COMMIT,'genuine exact source candidate')
    check(review['source']['sha256']==NEW_SOURCE and review['source']['bytes']==20353,'genuine current source identity')
    check(review['audit']['sha256']==AUDIT_SHA and review['audit']['bytes']==2197,'genuine audit identity')
    # Current review parser is supplied only after reading its genuine exact schema.
    schema_code=(ROOT/'review_checks.py.txt').read_text()
    check('SOURCE_REVIEW_SHA' in schema_code and 'SOURCE_BINDINGS_SHA' in schema_code,'explicit genuine authority hashes in source parser')
    check('184a4cdbdb96d12c3e1b0526365ffed9d4c74ae3' in schema_code,'source parser binds actual frozen candidate')
    base_files={p.relative_to(BASE).as_posix():p.read_bytes() for p in BASE.rglob('*') if p.is_file()}
    check(len(base_files)==936,'complete original936 bootstrap census')
    # Start from exact originals, then overwrite only explicitly recorded current paths.
    for name,data in base_files.items(): put(name,data)
    for p in sorted(FAILURE.rglob('*')):
        if p.is_file(): put('actual_51881502003_1/'+p.relative_to(FAILURE).as_posix(),p.read_bytes())
    for p in sorted(SOURCE_PACKET.rglob('*')):
        if p.is_file(): put('simp_source/'+p.relative_to(SOURCE_PACKET).as_posix(),p.read_bytes())
    for p in sorted(review_root.rglob('*')):
        if p.is_file(): put('simp_source/'+p.relative_to(review_root).as_posix(),p.read_bytes())
    check(sum(p.is_file() for p in review_root.rglob('*'))==6,'all six genuine review bodies preserved')
    put('source_reviews/SIMP_REPAIR_INDEPENDENT_SOURCE_REVIEW.json',review_bytes)
    put('source_reviews/SIMP_REPAIR_INDEPENDENT_BINDINGS.json',binding_bytes)
    source=(SOURCE_PACKET/'draft/OuterElevenFiveNineEighthFirstSupport.lean.txt').read_bytes()
    audit=(SOURCE_PACKET/'draft/ImportedAudit.lean.txt').read_bytes()
    check(ident(source)['sha256']==NEW_SOURCE and len(source)==20353,'exact repaired source bytes')
    check(ident(audit)['sha256']==AUDIT_SHA and len(audit)==2197,'exact unchanged full audit bytes')
    put('sources/OuterElevenFiveNineEighthFirstSupport.lean.txt',source)
    check(audit==base_files['audits/OuterElevenFiveNineEighthFirstSupport.lean.txt'],'full audit unchanged from failed original')
    review_spec={'source_commit':SOURCE_COMMIT,'review_commit':review_commit,
                 'review':{'file':'source_reviews/SIMP_REPAIR_INDEPENDENT_SOURCE_REVIEW.json',**ident(review_bytes)},
                 'bindings':{'file':'source_reviews/SIMP_REPAIR_INDEPENDENT_BINDINGS.json',**ident(binding_bytes)}}
    endpoints=copy.deepcopy(readj(BASE/'ENDPOINTS.json'))
    old_endpoint_review=copy.deepcopy(endpoints['endpoints'][0]['source_review'])
    endpoints['endpoints'][0]['source_review']=review_spec['review']
    endpoints['endpoints'][0]['source_review_commit']=review_commit
    endpoints['endpoints'][0]['prior_diagnostic_source_review']=old_endpoint_review
    json_put('ENDPOINTS.json',endpoints)
    endpoint_inverse=copy.deepcopy(endpoints)
    endpoint_inverse['endpoints'][0]['source_review']=endpoint_inverse['endpoints'][0].pop('prior_diagnostic_source_review')
    endpoint_inverse['endpoints'][0].pop('source_review_commit')
    check(endpoint_inverse==readj(BASE/'ENDPOINTS.json'),'endpoint authority metadata full inverse; literal type unchanged')
    json_put('ENDPOINT_AUTHORITY_DELTA.json',{'schema':1,'baseline_file':PRIOR+'ENDPOINTS.json','current_file':'ENDPOINTS.json',
        'before':ident(base_files['ENDPOINTS.json']),'after':ident(js(endpoints)),
        'old_review':old_endpoint_review,'new_review':review_spec['review'],'new_review_commit':review_commit,
        'unchanged_fields':['module','endpoint','public_binders','public_premises','source_type','literal_type','full_literal_audit'],
        'inverse':'Restore source_review from prior_diagnostic_source_review and remove prior_diagnostic_source_review/source_review_commit. Exact original serialized bytes remain in baseline_file.',
        'inverse_exact':True})
    old_ctl=base_files['run_gate.py'].decode();ctl=old_ctl;ctl_changes=[]
    replacements=[
      (f'EXACT_TARGETS = (("{MODULE}", "{OLD_SOURCE}",',f'EXACT_TARGETS = (("{MODULE}", "{NEW_SOURCE}",','only current target source hash'),
      ('BRANCH = "research/f86-five-nine-eighth-recdepth-native-20261225"',f'BRANCH = "{NEW_BRANCH}"','fresh exact route'),
      ('SOURCE_REVIEW_SHA = "55d71276305d954c6ac2d107b3428788ce43a285a50c7a1b76a08d8bccaa5d12"',f'SOURCE_REVIEW_SHA = "{h(review_bytes)}"','genuine current source review SHA'),
      ('SOURCE_BINDINGS_SHA = "39e97ec0af9bf8c004055ddd42bf40b187c5da208b89a6ff7ad60a6caca5bb96"',f'SOURCE_BINDINGS_SHA = "{h(binding_bytes)}"','genuine current bindings SHA'),
      ('and claim.get("owner") == "bowen" and claim.get("fence") == 2','and claim.get("owner") == "bowen" and claim.get("fence") == 4','actual fence4 strict claim guard'),
      ('and pins.get("native_task_fence") == 2','and pins.get("native_task_fence") == 4','actual fence4 strict operative pins guard'),
      ('"source_reviews/RECDEPTH_INDEPENDENT_SOURCE_REVIEW.json", "source_reviews/RECDEPTH_INDEPENDENT_BINDINGS.json",\n        "recdepth_source/SOURCE_DESIGN.json", "source_packet/ACCEPTED_INPUTS38.json",',
       '"source_reviews/SIMP_REPAIR_INDEPENDENT_SOURCE_REVIEW.json", "source_reviews/SIMP_REPAIR_INDEPENDENT_BINDINGS.json",\n        "simp_source/PUBLIC_TYPES.json", "simp_source/PROOF_DELTA.json", "source_packet/ACCEPTED_INPUTS38.json",','current required source authorities')]
    for before,after,label in replacements: ctl=fixed_replace(ctl,before,after,label,ctl_changes)
    begin=old_ctl.index('    source_review = read_json(packet / "source_reviews/RECDEPTH_INDEPENDENT_SOURCE_REVIEW.json")')
    end=old_ctl.index('    short = endpoint.split(".")[-1]',begin)
    ctl=fixed_replace(ctl,old_ctl[begin:end],schema_code,'actual source-review schema and five proof-span inverse',ctl_changes)
    # The exact literal type contract is unchanged, while its current metadata key names are explicit.
    old_contract='''    need(design["module"] == target["module"] and design["endpoint"] == endpoint
         and design["original_binders"] == 19 and design["original_premises"] == 16
         and design["binder_text_exact"] == prior_binders
         and literal[:literal.index(" :\\n")] == prior_binders
         and literal == design["public_type"] == source_review["literal_full_type"]
         and audit_literal == design["literal_audit_type"] == source_review["literal_expanded_audit_type"]'''
    new_contract=(ROOT/'literal_type_checks.py.txt').read_text().rstrip()
    ctl=fixed_replace(ctl,old_contract,new_contract,'current actual literal-type schema; unchanged complete19/16 guard',ctl_changes)
    check(ctl[ctl.index('def restore_and_bind38('):]==old_ctl[old_ctl.index('def restore_and_bind38('):],'entire restoration-through-main unchanged')
    put('run_gate.py',ctl)
    json_put('CONTROLLER_DELTA.json',delta_record('run_gate.py',old_ctl,ctl,ctl_changes))
    old_wf=base_files['WORKFLOW.yml'].decode();wf=old_wf;wf_changes=[]
    wf=fixed_replace(wf,'f86-five-nine-eighth-recdepth','f86-five-nine-eighth-first-simp-repair','exact route/name/group/packet/live workflow/artifact labels',wf_changes,8)
    wf=fixed_replace(wf,'{"bytes":20268,"sha256":"'+OLD_SOURCE+'"}','{"bytes":20353,"sha256":"'+NEW_SOURCE+'"}','exact projected repaired-source identity',wf_changes)
    put('WORKFLOW.yml',wf)
    json_put('WORKFLOW_DELTA.json',delta_record('WORKFLOW.yml',old_wf,wf,wf_changes))
    pins=copy.deepcopy(readj(BASE/'gate_pins.json'));old_pins=copy.deepcopy(pins)
    pins['enabled']=False;pins['activation_blockers']=['Genuine independent current controls review required.','Root live lease/route/main/workflow preflight and sole activation required.']
    pins['targets'][0]['source_sha256']=NEW_SOURCE
    pins['native_task_fence']=4;pins['proposed_branch']=NEW_BRANCH;pins['proposed_workflow']=NEW_WORKFLOW
    pins['source_authorities']['EighthFirstSupport']=review_spec
    pins.pop('diagnostic_generation',None);pins.pop('recursion_diagnostic',None)
    pins['original_failure']={'commit':FAILURE_COMMIT,'root':'actual_51881502003_1','run':51881502003,'job':160401660311,'attempt':1,'head':OLD_HEAD,
        'outcome':{'file':'actual_51881502003_1/OUTCOME.json',**ident((FAILURE/'OUTCOME.json').read_bytes())},'native_acceptance':False}
    pins['source_repair']={'candidate':SOURCE_COMMIT,'proof_delta_file':'simp_source/PROOF_DELTA.json','spans':5,'status':'PASS_UNCOMPILED','new_native_acceptance':False}
    placeholder={'schema':1,'status':'PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW','candidate_source':SOURCE_COMMIT,
        'source_review_commit':review_commit,'scope':pins['new_scope'],'author':'/root/uniform_gluing',
        'qualification':'The author cannot approve these controls. This placeholder has no approved hashes or immutable approval map.',
        'native_activation_authorized':False}
    json_put('INDEPENDENT_CONTROL_REVIEW.json',placeholder)
    pins['control_review']={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':h(js(placeholder))}
    json_put('ACTUAL_NATIVE_CLAIM.json',{'task':CLAIM})
    qualification='/root/uniform_gluing authored these controls and previously reviewed the old recursion diagnostic controls/custody. Root authored the five-site Lean repair; Cap independently reviewed the exact frozen source. Root will independently review current controls. No author approval enables this packet.'
    requirements=copy.deepcopy(readj(BASE/'CONTROL_REVIEW_REQUIREMENTS.json'))
    code_names=list(requirements['approved_code_sha256'])
    requirements['approved_code_sha256']={n:h((PACKET/n).read_bytes()) for n in code_names}
    requirements['approved_workflow_sha256']=h(wf.encode());requirements['native_source_audits']=pins['targets']
    requirements['genuine_source_review']=review_spec
    requirements['source_review_actual_schema']=authority['schema_description']
    requirements['current_task_snapshot']=CLAIM
    requirements['author_qualification']=qualification
    requirements['allowed_root_finalization']=[
        'Replace only INDEPENDENT_CONTROL_REVIEW.json with genuine complete independent current approval.',
        'Set gate_pins.enabled true, clear activation_blockers, and bind the actual review hash in files and the exact {file,sha256} descriptor.',
        'Install byte-identical WORKFLOW.yml at '+NEW_WORKFLOW+' after genuine fresh live fence4, unused route/run, main/workflow, and final binding checks.']
    requirements['review_required']=[
        'All936 original bootstrap bodies and all33 original failed custody bodies preserved exactly; all855 earlier originals remain retained.',
        'Genuine current source review and exact actual schema; all five proof delta spans invert to the actual failed20,268-byte source.',
        'All26 theorem headers, full19/16 type,2,991-byte public suffix, full2,197-byte audit and accepted38 graph unchanged.',
        'Every controller/workflow/config inverse; unchanged entire restoration-through-main, exact3,921-byte native loop and status propagation.',
        'Original38/37/36/35 identities/provider/authority/nulls/modes and5151 runtime guards; seven code hashes and complete immutable map.',
        'Frozen genuine fence4 issuance is historical evidence; root separately checks its current live lease before sole activation.',
        'Exact9-file original byte projection after sealing, unchanged bounds and absent/partial-result handling.']
    requirements['author_actions']=ACTION_ZERO
    json_put('CONTROL_REVIEW_REQUIREMENTS.json',requirements)
    # All following metadata is descriptive; actual proof authority is exclusively the genuine review above.
    projection=copy.deepcopy(readj(BASE/'BYTE_PROJECTION.json'));projection['new_source']={'bytes':len(source),'sha256':NEW_SOURCE};projection['workflow_sha256']=h(wf.encode());projection['actual_new_source_git_blob']=ident(source)['git_blob_sha1'];projection['actual_audit_git_blob']=ident(audit)['git_blob_sha1'];json_put('BYTE_PROJECTION.json',projection)
    native=copy.deepcopy(readj(BASE/'NATIVE_BODY_DELTA.json'));native['baseline']={'commit':OLD_HEAD,'root':'research/checkpoints/f86-five-nine-eighth-recdepth-native-20261225','file':PRIOR+'run_gate.py','files':936};native['restoration_through_main']=ident(ctl[ctl.index('def restore_and_bind38('):].encode());native['restoration_through_main_exact']=True;json_put('NATIVE_BODY_DELTA.json',native)
    scope=copy.deepcopy(readj(BASE/'SCOPE.json'));scope.update(native_task_fence=4,branch=NEW_BRANCH,workflow=NEW_WORKFLOW);json_put('SCOPE.json',scope)
    json_put('READINESS.json',{'schema':1,'source_review':'PASS_UNCOMPILED','source_review_commit':review_commit,'source_candidate':SOURCE_COMMIT,
        'failed_original':pins['original_failure'],'current38_restoration':'PENDING','independent_control_review':'PENDING','enabled':False,
        'selected_new_object':None,'native_acceptance':None,'root_only_finalizer':True})
    json_put('PREPARATION_STATUS.json',{'schema':1,'status':'COMPLETE_DISABLED_PENDING_GENUINE_INDEPENDENT_CONTROLS','scope':pins['new_scope'],
        'enabled':False,'native_task_fence':4,'source_review':review_spec,'baseline':{'head':OLD_HEAD,'files':936},
        'original_failure_commit':FAILURE_COMMIT,'source_compilation_performed':False,'authoring_qualification':qualification,**ACTION_ZERO})
    json_put('SOURCE_REVIEW_SCHEMA_BINDINGS.json',{'schema':1,'genuine_source_review':review_spec,'actual_schema':authority['schema_description'],
        'actual_review_field_bindings':authority['schema_fields'],'literal_current_type_metadata':'simp_source/PUBLIC_TYPES.json',
        'exact_source_inverse':'simp_source/PROOF_DELTA.json','historical_option_only_review':'source_reviews/RECDEPTH_INDEPENDENT_SOURCE_REVIEW.json',
        'historical_original_source_review':'source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json','qualification':qualification})
    inherited=copy.deepcopy(readj(BASE/'INHERITED_WORKFLOW_BINDINGS.json'));inherited['proposed_new_workflow']=NEW_WORKFLOW;inherited['proposed_route']=NEW_BRANCH;inherited['original_recdepth_inventory']=PRIOR+'INHERITED_WORKFLOW_BINDINGS.json';json_put('INHERITED_WORKFLOW_BINDINGS.json',inherited)
    json_put('CLAIM_HISTORY.json',{'schema':1,'original_failed_fence2':{'file':PRIOR+'ACTUAL_NATIVE_CLAIM.json','sha256':h(base_files['ACTUAL_NATIVE_CLAIM.json'])},
        'parent_reported_recovered_bookkeeping_fence3_failed_event':8735,'current_root_issued_snapshot':CLAIM,'snapshot_is_current_live_lease':False,
        'explanation':'The original run used fence2. Recovery fence3 bookkeeping did not create a native run. Root issued the new repair snapshot at fence4; live activation remains root-owned.'})
    json_put('ORIGINAL_FAILURE_BINDINGS.json',{'schema':1,'failure_commit':FAILURE_COMMIT,'failure_tree':'a81c1669352c8b8fe5e846ccbdaed7c3a5164496',
        'failure_root':'actual_51881502003_1','exact_files':[{ 'path':p.relative_to(FAILURE).as_posix(),**ident(p.read_bytes())} for p in sorted(FAILURE.rglob('*')) if p.is_file()],
        'failure_readback_commit':'b89fe037b5df423342e550937ea27d6a15cfc6fb','native_acceptance':False,'original_fence':2,'original_requests_by_author':0})
    json_put('PREPARATION_OBSERVATIONS.json',{'schema':1,'kind':'DATA_ONLY_AUTHORING','genuine_source_review':review_spec,'executed_actions':ACTION_ZERO,
        'metadata_check_invocations':0,'disabled_check_expected_result':{'status':'disabled','exit_code':2,'native_processes_started':0},
        'disabled_check_result_observed':None,'qualification':'No controller or helper was invoked. Expected disabled behavior follows unchanged main source; it is not an observed execution.'})
    for name in ['assemble.py','review_checks.py.txt','literal_type_checks.py.txt','review_authority.json']:
        put('authoring/'+name,(ROOT/name).read_bytes())
    put('README.md','# Disabled First38 private-proof repair\n\nOne repaired module, one complete original19/16 endpoint, three prospective stages. Accepted38 inputs and runtime remain exact.\n\nThe genuine source review is copied without alteration. Current independent controls review, live preflight, activation and original collection remain root-owned. No accepted proof is recompiled or replayed. All936 original bootstrap bodies and33 failed-custody bodies are retained.\n')
    # Current AST syntax and byte preservation, without evaluating any archived code.
    current_files=files()
    ast_rows=[]
    for name in code_names:
        parsed=ast.parse(current_files[name],filename=name)
        ast_rows.append({'file':name,**ident(current_files[name]),'ast_parse_only':'passed','module_or_function_execution':False})
    json_put('AST_RECEIPT.json',{'schema':1,'status':'PASS_STATIC_PARSE_ONLY','files':ast_rows,'invocations':ACTION_ZERO})
    # Preserve every original overwritten body, including self-describing metadata.
    overwrite_names=['gate_pins.json','BODY_BINDINGS.json','SOURCE_MANIFEST.json','AUTHOR_STATIC_CHECKS.json','CHANGE_INVENTORY.json','CONFIG_DELTA.json','HISTORICAL_RECORDS.json']
    for name in overwrite_names:
        put(PRIOR+name,base_files[name])
    current_files=files()
    preserved=[]
    for name,data in sorted(base_files.items()):
        current=name if current_files.get(name)==data else PRIOR+name
        if name in overwrite_names: current=PRIOR+name
        check(current_files[current]==data,'complete original936 preservation:'+name)
        preserved.append({'path':name,**ident(data),'current_preserved_path':current,
                          'preservation_kind':'unchanged_current_path' if current==name else 'exact_historical_copy'})
    json_put('ORIGINAL936_BASELINE_PRESERVATION.json',{'schema':1,'baseline_commit':OLD_HEAD,'baseline_subtree':'63e997f4f253fe3774ad45cba0241fae91a058b7',
        'files':preserved,'complete_original936_preservation':True,'prior855_preservation_record':'ORIGINAL38_BASELINE_PRESERVATION.json',
        'all_original936_bytes_retained':True,'source_or_object_execution':0})
    json_put('HISTORICAL_RECORDS.json',{'schema':1,'current_source':'simp_source/','current_source_review':review_spec,
        'current_source_and_authority_scope':'Repaired source c087 only; earlier source/control evidence is retained as historical, never relabeled as approval of current bytes.',
        'original936_inventory':'ORIGINAL936_BASELINE_PRESERVATION.json','original855_inventory':'ORIGINAL38_BASELINE_PRESERVATION.json',
        'unchanged_historical_source_roots':['source_packet/','recdepth_source/'], 'failed_original':'actual_51881502003_1/',
        'overwritten_original_root':PRIOR,'old_accepted_proof_execution':0})
    old_non={k:v for k,v in old_pins.items() if k!='files'};new_non={k:v for k,v in pins.items() if k!='files'}
    config_changes=[]
    for key in list(dict.fromkeys(list(old_non)+list(new_non))):
        if key not in old_non or key not in new_non or old_non.get(key)!=new_non.get(key):
            config_changes.append({'key':key,'before_present':key in old_non,'after_present':key in new_non,'before':old_non.get(key),'after':new_non.get(key)})
    fwd=copy.deepcopy(old_non)
    for c in config_changes:
        if c['after_present']:fwd[c['key']]=c['after']
        else:fwd.pop(c['key'])
    check(fwd==new_non,'complete non-files config forward')
    for c in reversed(config_changes):
        if c['before_present']:fwd[c['key']]=c['before']
        else:fwd.pop(c['key'])
    check(fwd==old_non,'complete non-files config inverse')
    json_put('CONFIG_DELTA.json',{'schema':1,'baseline_commit':OLD_HEAD,'baseline_file':PRIOR+'gate_pins.json','current_file':'gate_pins.json',
        'changes':config_changes,'non_file_changes':len(config_changes),'old_non_files':old_non,'new_non_files':new_non,
        'old_top_level_key_order':list(old_pins),'new_top_level_key_order':list(pins),'forward_exact':True,'inverse_exact':True,
        'files_forward_rule':'SHA256 of every current regular file except gate_pins.json.','files_inverse_rule':'Restore exact original files map and original key order from preserved original pins.',
        'self_binding_rule':'Final complete pins bytes are externally bound by actual Git and full readback.'})
    current_files=files();mutable_self={'gate_pins.json','BODY_BINDINGS.json','SOURCE_MANIFEST.json','AUTHOR_STATIC_CHECKS.json','CHANGE_INVENTORY.json'}
    change_rows=[]
    for name,data in sorted(current_files.items()):
        if name in mutable_self:continue
        if name not in base_files:kind='addition'
        elif data!=base_files[name]:kind='modification'
        else:continue
        change_rows.append({'path':name,'kind':kind,'after':ident(data),'before':ident(base_files[name]) if name in base_files else None})
    json_put('CHANGE_INVENTORY.json',{'schema':1,'baseline_commit':OLD_HEAD,'current_root':NEW_ROOT,'changes':change_rows,
        'self_describing_exclusions':sorted(mutable_self),'exclusion_rule':'Complete excluded bodies are bound by external actual Git/readback, with all original versions retained exactly.','deletions':[]})
    # Author checks are provenance and do not grant source/control/native acceptance.
    check(source[source.index(b'theorem actual196_'):]==base_files['sources/OuterElevenFiveNineEighthFirstSupport.lean.txt'][base_files['sources/OuterElevenFiveNineEighthFirstSupport.lean.txt'].index(b'theorem actual196_'):],'public2991 suffix byte-exact')
    check((PACKET/'accepted_imports.json').read_bytes()==base_files['accepted_imports.json'],'all38 manifest records/providers unchanged')
    check((PACKET/'runtime_manifest.json').read_bytes()==base_files['runtime_manifest.json'],'runtime5151 authority unchanged')
    check(all(endpoints['endpoints'][0][k]==readj(BASE/'ENDPOINTS.json')['endpoints'][0][k]
              for k in ['module','endpoint','public_binders','public_premises','source_type','literal_type','full_literal_audit']),
          'complete full19/16 endpoint/audit fields unchanged; only genuine review metadata rebound')
    check((PACKET/'EXACT_SOURCE_CLOSURE.json').read_bytes()==base_files['EXACT_SOURCE_CLOSURE.json'],'exact39-node68+5-edge closure unchanged')
    json_put('AUTHOR_STATIC_CHECKS.json',{'schema':1,'status':'PASS_DATA_ONLY_AUTHOR_CHECKS_NOT_INDEPENDENT_APPROVAL','checks':CHECKS,'check_count':len(CHECKS),'failed':[],
        'scope':pins['new_scope'],'source_review_commit':review_commit,'independent_controls':'PENDING','actions':ACTION_ZERO})
    exclusions={'BODY_BINDINGS.json','INDEPENDENT_CONTROL_REVIEW.json','SOURCE_MANIFEST.json','gate_pins.json'}
    rows=[{'path':name,**ident(data)} for name,data in sorted(files().items()) if name not in exclusions]
    json_put('SOURCE_MANIFEST.json',{'schema':1,'packet_root':NEW_ROOT,'parent':review_commit,'rows':rows,'excluded_self_describing_files':sorted(exclusions),
        'complete_original38_files':936,'complete_original_failure_files':33,'current_native_scope':pins['new_scope'],'source_only_review':review_spec,
        'status':'DISABLED_PENDING_GENUINE_INDEPENDENT_CONTROL_REVIEW'})
    exclusions.remove('SOURCE_MANIFEST.json')
    rows=[{'path':name,**ident(data)} for name,data in sorted(files().items()) if name not in exclusions]
    json_put('BODY_BINDINGS.json',{'schema':1,'packet_root':NEW_ROOT,'rows':rows,'excluded':sorted(exclusions),'qualification':'Exact current bytes; no independent controls or native approval.'})
    pins['files']={name:h(data) for name,data in sorted(files().items()) if name!='gate_pins.json'}
    put('gate_pins.json',js(pins))
    all_files=files();approval={n:v for n,v in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'}
    check(set(all_files)==set(pins['files'])|{'gate_pins.json'},'complete final pins inventory')
    check(all(h(all_files[n])==v for n,v in pins['files'].items()),'complete final pins byte bindings')
    check(pins['enabled'] is False,'current gate remains disabled')
    pub_rows=[{'path':n,**ident(b)} for n,b in sorted(all_files.items())]
    (ROOT/'PUBLISH_ROWS.json').write_bytes(js(pub_rows))
    (ROOT/'APPROVAL_REQUIREMENTS.json').write_bytes(js({'status':requirements['required_status'],'approved_immutable_input_sha256':approval,'approved_code_sha256':requirements['approved_code_sha256'],'scope':pins['new_scope']}))
    result={'schema':1,'status':'COMPLETE_DISABLED_DATA_ONLY_PREPARATION','parent':review_commit,'root':NEW_ROOT,'local_packet':str(PACKET),
        'files':len(pub_rows),'bytes':sum(r['bytes'] for r in pub_rows),'pins':len(pins['files']),'immutable_approval_rows':len(approval),
        'controller':ident(ctl.encode()),'workflow':ident(wf.encode()),'gate_pins':ident(js(pins)),'controller_groups':len(ctl_changes),'workflow_groups':len(wf_changes),
        'config_groups':len(config_changes),'original936_preserved':True,'original33_failure_preserved':True,'source_review':review_spec,
        'author_static_checks':readj(PACKET/'AUTHOR_STATIC_CHECKS.json')['check_count'],'final_metadata_closure_checks':3,
        'execution':ACTION_ZERO,'current_control_review':'PENDING'}
    (ROOT/'LOCAL_HANDOFF.json').write_bytes(js(result));print(json.dumps(result))


if __name__=='__main__':main()
