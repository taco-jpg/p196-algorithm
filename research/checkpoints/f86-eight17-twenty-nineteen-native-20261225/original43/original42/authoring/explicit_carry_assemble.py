#!/usr/bin/env python3
"""Construct disabled Eight17 controls as data; no gate/helper/proof execution."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import stat

ROOT=Path('/home/agent/uniform_eight17_explicit_gate_0001')
P=ROOT/'packet'
B=Path('/home/agent/root_eight17_simp_controls/packet')
S=Path('/home/agent/root_eight17_explicit_carry_source/packet')
R=Path('/home/agent/cap_eight17_carry_review_0001/publication')
BASE_COMMIT='15636ea579a6ebc97d65eb3c93e455f9346140e3'
BASE_ROOT='research/checkpoints/f86-eight17-simp-repair-native-20261225'
SOURCE_COMMIT='eb38b4d4a4a50863ce563904eb6011a57f6b4bb7'
REVIEW_COMMIT='99c3ab709f3f18bc4f643c3596e825ab94647845'
NEW_ROOT='research/checkpoints/f86-eight17-explicit-carry-native-20261225'
BRANCH='research/f86-eight17-explicit-carry-native-20261225'
WORKFLOW='.github/workflows/research-f86-eight17-explicit-carry-native-20261225.yml'
MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen'
PRIOR='prior/bypassed_simp_preparation/'
OLD_SOURCE='1cbe783b07c1f6a3d104896aa257cb76fa8c797d2ff1a70140535d7e8ccc5eee'
NEW_SOURCE='c300ec07ffad83465fe320d03a35bb9432dea464323010478e777de3947cd6fb'
AUDIT='31bc34c3559bbe8aeee1f8a925f86cb71db6855a279cec148b9c1652a831a236'
ZERO={'controller_imports':0,'controller_invocations':0,'helper_invocations':0,'Lean':0,'checker':0,'model':0,'provider_requests':0,'artifact_acquisitions':0,'ref_mutations':0}
checks=[]
def h(x):return hashlib.sha256(x).hexdigest()
def ident(x):return {'bytes':len(x),'sha256':h(x),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'mode':'100644'}
def js(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
def j(p):return json.loads(p.read_bytes())
def ck(ok,label):
    checks.append({'check':label,'passed':bool(ok)})
    if not ok:raise ValueError(label)
def file_map(p):return {q.relative_to(p).as_posix():q.read_bytes() for q in sorted(p.rglob('*')) if q.is_file()}
BASE=file_map(B)
def put(n,x):
    if isinstance(x,str):x=x.encode()
    if n in BASE and BASE[n]!=x:
        q=P/PRIOR/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(BASE[n]);q.chmod(0o644)
    q=P/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(x);q.chmod(0o644)
def pj(n,x):put(n,js(x))
def replace(text,before,after,label,changes,count=1):
    ck(text.count(before)==count,'forward occurrence:'+label);out=text.replace(before,after,count)
    ck(out.count(after)==count and out.replace(after,before,count)==text,'exact inverse:'+label)
    changes.append({'label':label,'count':count,'before':before,'after':after});return out
def delta(name,before,after,groups):
    x=before
    for z in groups:
        ck(x.count(z['before'])==z['count'],'whole forward occurrence:'+name+':'+z['label']);x=x.replace(z['before'],z['after'],z['count'])
    ck(x==after,'whole forward:'+name)
    for z in reversed(groups):
        ck(x.count(z['after'])==z['count'],'whole inverse occurrence:'+name+':'+z['label']);x=x.replace(z['after'],z['before'],z['count'])
    ck(x==before,'whole inverse:'+name)
    return {'schema':1,'baseline_commit':BASE_COMMIT,'baseline_file':PRIOR+name,'current_file':name,'before':ident(before.encode()),'after':ident(after.encode()),'groups':groups,'group_count':len(groups),'exact_forward':True,'exact_inverse':True,'controller_or_helper_invoked':False}

def main():
    ck(len(BASE)==968,'complete bypassed968 baseline')
    auth=j(ROOT/'AUTHENTICATED_BASELINE.json')
    for n,b in BASE.items():ck(ident(b)==auth['baseline_rows'][n],'actual baseline Git full body:'+n)
    for n,b in BASE.items():put(n,b)
    source_files=file_map(S);review_files=file_map(R)
    ck(len(source_files)==17 and len(review_files)==6,'exact17 source and6 review bodies')
    for n,b in source_files.items():put('explicit_carry_source/'+n,b)
    for n,b in review_files.items():put('explicit_carry_review/'+n,b)
    review=j(R/'INDEPENDENT_SOURCE_REVIEW.json');bindings=j(R/'INDEPENDENT_BINDINGS.json')
    ck(h(review_files['INDEPENDENT_SOURCE_REVIEW.json'])=='38a58b4627d03a89cad05f61384fb300fe4be1edaf605d4408892e3aedb485ea','actual genuine source report')
    ck(h(review_files['INDEPENDENT_BINDINGS.json'])=='ccc92cb36f8161073aa74b663164d36e00e6e2ab695ee82f699a183a5e79ee1a','actual genuine companion')
    ck(review['status']=='PASS_UNCOMPILED' and review['candidate']['commit']==SOURCE_COMMIT,'genuine candidate source approval')
    ck(review['source']['sha256']==NEW_SOURCE and review['source']['bytes']==30283 and review['audit']['sha256']==AUDIT and review['audit']['bytes']==1775,'current source/audit identity')
    source=source_files['draft/OuterElevenTenEightFourNineSeventeen.lean.txt'];audit=source_files['draft/ImportedAudit.lean.txt']
    ck(h(source)==NEW_SOURCE and h(audit)==AUDIT,'current full source and audit bytes')
    ck(audit==BASE['audits/OuterElevenTenEightFourNineSeventeen.lean.txt'],'full audit unchanged')
    ck(source_files['ACCEPTED_INPUTS42.json']==BASE['accepted_imports.json'],'all42 manifest identities unchanged')
    ck(source_files['EXACT_SOURCE_CLOSURE.json']==BASE['EXACT_SOURCE_CLOSURE.json'],'whole43-node79-edge graph unchanged')
    ck(source_files['ENDPOINTS.json']==BASE['ENDPOINTS.json'],'whole full17/14 endpoint record unchanged')
    put('sources/OuterElevenTenEightFourNineSeventeen.lean.txt',source)
    put('source_reviews/OuterElevenTenEightFourNineSeventeen.json',review_files['INDEPENDENT_SOURCE_REVIEW.json'])
    authority={MODULE:{'file':'source_reviews/OuterElevenTenEightFourNineSeventeen.json','bytes':len(review_files['INDEPENDENT_SOURCE_REVIEW.json']),'sha256':h(review_files['INDEPENDENT_SOURCE_REVIEW.json']),'review_commit':REVIEW_COMMIT,'candidate_commit':SOURCE_COMMIT}}
    old_ctl=BASE['run_gate.py'].decode();ctl=old_ctl;cg=[]
    ctl=replace(ctl,OLD_SOURCE,NEW_SOURCE,'only EXACT_TARGETS source hash',cg)
    old_authority=next(x for x in old_ctl.splitlines() if x.startswith('EXACT_SOURCE_AUTHORITIES = '))
    ctl=replace(ctl,old_authority,'EXACT_SOURCE_AUTHORITIES = '+json.dumps(authority,separators=(',',':')),'genuine actual current source authority',cg)
    ctl=replace(ctl,"BRANCH = 'research/f86-eight17-simp-repair-native-20261225'","BRANCH = '"+BRANCH+"'",'fresh exact owned route',cg)
    a=old_ctl.index('        need(authority["sha256"] == files[authority["file"]]');z=old_ctl.index('        marker = "theorem "',a)
    ctl=replace(ctl,old_ctl[a:z],(ROOT/'review_checks.py.txt').read_text(),'actual244 schema, companion and exact one-proof inverse',cg)
    ck(ctl[ctl.index('def bind_restored('):]==old_ctl[old_ctl.index('def bind_restored('):],'whole original restoration-through-main unchanged')
    put('run_gate.py',ctl);pj('CONTROLLER_DELTA.json',delta('run_gate.py',old_ctl,ctl,cg))
    old_wf=BASE['WORKFLOW.yml'].decode();wf=old_wf;wg=[]
    wf=replace(wf,'f86-eight17-simp-repair','f86-eight17-explicit-carry','route/name/group/packet/workflow/artifact labels',wg,7)
    wf=replace(wf,OLD_SOURCE,NEW_SOURCE,'exact post-seal source SHA',wg)
    wf=replace(wf,'30055','30283','exact post-seal source byte count',wg)
    put('WORKFLOW.yml',wf);pj('WORKFLOW_DELTA.json',delta('WORKFLOW.yml',old_wf,wf,wg))
    pins=copy.deepcopy(j(B/'gate_pins.json'));old_pins=copy.deepcopy(pins)
    ck(pins['enabled'] is False,'bypassed baseline was disabled')
    pins['enabled']=False;pins['activation_blockers']=['Genuine independent current explicit-carry controls review required.','Root fresh live fence4/route/main/workflow preflight and sole activation required.']
    pins['targets'][0]['source_sha256']=NEW_SOURCE;pins['targets'][0]['source_bytes']=30283
    pins['source_authorities']=authority;pins['current_source_commit']=SOURCE_COMMIT;pins['proposed_branch']=BRANCH;pins['proposed_workflow']=WORKFLOW
    claim=j(B/'ACTUAL_NATIVE_CLAIM.json')['task'];ck(claim['fence']==4 and claim['updatedAt']==1798251593380 and claim['expiresAt']==1798252493380,'unchanged genuine historical fence4 issuance')
    ck(pins['native_task_fence']==4,'same operative fence4')
    placeholder={'schema':1,'status':'PENDING_INDEPENDENT_EXPLICIT_CARRY_CONTROL_REVIEW','source_candidate':SOURCE_COMMIT,'genuine_source_review':REVIEW_COMMIT,'scope':pins['new_scope'],'author':'/root/uniform_gluing','approved':False,'qualification':'No independent current control approval or native acceptance is claimed by the author.'}
    pj('INDEPENDENT_CONTROL_REVIEW.json',placeholder);pins['control_review']={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':h(js(placeholder))}
    disclosure='Root authored the explicit-carry source; Cap independently reviewed it. /root/uniform_gluing authored these controls and previously authored related Eight17 source/controls and independently reviewed a staged repair. This preparation is not independent control approval. Root separately reviews and finalizes current controls.'
    requirements=copy.deepcopy(j(B/'CONTROL_REVIEW_REQUIREMENTS.json'));code_names=list(requirements['approved_code_sha256'])
    requirements['approved_code_sha256']={n:h((P/n).read_bytes()) for n in code_names};requirements['approved_workflow_sha256']=h(wf.encode());requirements['native_source_audits']=pins['targets'];requirements['genuine_source_authorities']=authority
    requirements['approved_immutable_input_sha256_rule']='Exactly gate_pins.files excluding only INDEPENDENT_CONTROL_REVIEW.json. All968 bypassed originals and all previously retained failures remain unchanged or in prior/bypassed_simp_preparation.'
    requirements['allowed_root_finalization']['install_exact_active_workflow']=WORKFLOW
    requirements['required_review_checks']=[
      'All968 immutable bypassed baseline bodies, earlier actual failures and accepted42 originals preserved. Bypassed15636 source/control generation had zero native attempts; it is not a newly failed native run.',
      'Four controller groups and three workflow groups invert exactly. All authority/restoration/bind_restored/main/native functions and all resource limits remain byte-identical.',
      'Consume genuine99c3 actual244-check schema, current17 bodies/prior46 identity checks, source30283/c300 and audit1775/31bc, candidateeb38; do not fabricate prior612-check aliases.',
      'Exact single private-proof inverse to30055/1cbe, whole17/14 type, five conclusion antecedents,20 theorem headers,4514-byte suffix and Q9=3 permission unchanged.',
      'All42 source/object/provider/trace/key/mode/null fields,43nodes79project5Std graph, original5151 runtime identities, and four code hashes unchanged except current controller.',
      'Every restored-input/source/object/link/mode/runtime failure propagates to overall failure. Entire15839-byte restoration-through-main and3921-byte stage loop unchanged.',
      'Exact two-field {file,sha256} current control descriptor; disabled pending separate genuine review. All immutable rows except only current review must be approved.',
      'Actual frozen fence4 issuance is retained without claiming live TTL. Root alone checks current same-owner/fence and unused route before finalization.',
      'Nine original post-seal projection members, CRC/mode/size/SHA,16MiB bound and24576-byte chunks unchanged; only source30283/c300 identity updated.'
    ];requirements['author_disclosure']=disclosure;requirements['author_actions']=ZERO;requirements['root_activation_pending']=True
    pj('CONTROL_REVIEW_REQUIREMENTS.json',requirements)
    src=copy.deepcopy(j(B/'CURRENT_SOURCE_BINDINGS.json'));src.update(source_candidate=review['candidate'],source_review={'commit':REVIEW_COMMIT,'file':'explicit_carry_review/INDEPENDENT_SOURCE_REVIEW.json',**ident(review_files['INDEPENDENT_SOURCE_REVIEW.json'])},source_review_bindings={'file':'explicit_carry_review/INDEPENDENT_BINDINGS.json',**ident(review_files['INDEPENDENT_BINDINGS.json'])},source=review['source'],audit=review['audit'],full_type=review['literal_full_type'],full_type_sha256=h(review['literal_full_type'].encode()),exact_private_delta=review['exact_repair'],native_acceptance=None);pj('CURRENT_SOURCE_BINDINGS.json',src)
    sa=copy.deepcopy(j(B/'SOURCE_AUTHORITIES.json'));sa.update(authorities=authority,source_packet='explicit_carry_source/',source_review_packet='explicit_carry_review/',current_source_reviewer='cap_continuation',current_controls_author='uniform_gluing',genuine_review_fields='Actual99c3 fields:244 checks,17 current complete bodies,46 prior body identities,one explicit carry-case proof inverse,original17/14 literal type; genuine companion is separately pinned.',current_control_approval=None,source_native_acceptance=None,authorship_disclosure=disclosure);sa['historical_source_packets']=list(dict.fromkeys(sa['historical_source_packets']+['targeted_source/']));sa['historical_source_review_packets']=['targeted_source_review/','recursion_source_review/'];pj('SOURCE_AUTHORITIES.json',sa)
    sc=copy.deepcopy(j(B/'SCOPE.json'));sc.update(source_review=REVIEW_COMMIT,source_candidate=SOURCE_COMMIT,current_repair='Only grand_ninth_from_nine gains an explicit derived0/1 nested-carry split before omega; all statements/options/limits/other proofs are exact.',bypassed_preparation={'commit':BASE_COMMIT,'source':'a0e55c4d0d3a4702abfe59e67b542e9ccc3d1dfc','native_attempts':0,'reason':'Replaced before native activation after an analogous actual Eight18 failure, not an observed failure of the bypassed17 source.'});pj('SCOPE.json',sc)
    ready=copy.deepcopy(j(B/'READINESS_AND_FINALIZATION.json'));ready.update(source_review=authority[MODULE],source_acceptance=False,root_only_finalization=requirements['allowed_root_finalization'],author_actions=ZERO,repair_execution_performed=False,bypassed_preparation_native_attempts=0);pj('READINESS_AND_FINALIZATION.json',ready)
    proj=copy.deepcopy(j(B/'ORIGINAL_BYTE_PROJECTION.json'));proj['source']={'bytes':30283,'sha256':NEW_SOURCE};proj['workflow_sha256']=h(wf.encode());pj('ORIGINAL_BYTE_PROJECTION.json',proj)
    reuse=copy.deepcopy(j(B/'CODE_REUSE.json'));reuse.update(baseline_commit=BASE_COMMIT,baseline_packet=BASE_ROOT,source_parent=SOURCE_COMMIT,current_source_review=REVIEW_COMMIT,controller_changes={'groups':len(cg),'description':'Current source hash, genuine source-authority constant, fresh route and actual source-review schema/inverse.'},workflow_changes={'groups':len(wg),'description':'Fresh route labels plus exact post-seal source hash/byte count.'},whole_baseline_controller=ident(BASE['run_gate.py']),current_controller=ident(ctl.encode()));reuse['genuine_baseline_control_review_semantics']='The bypassed15636 baseline has no current independent approval or native run. Earlier genuine diagnostic control review remains historical provenance only.';pj('CODE_REUSE.json',reuse)
    bypass={'schema':1,'commit':BASE_COMMIT,'tree':'0ed2849c1efc40d7463e78824156d78a878527ea','root':BASE_ROOT,'packet_tree':'dfa22591d839e90dc8452f3b0983e03850e7fd29','files':968,'enabled':False,'native_attempts':0,'native_outcome':None,'current_source':SOURCE_COMMIT,'genuine_current_review':REVIEW_COMMIT,'original_failed_runs_preserved':ready['historical_original_failures'],'no_new_acquisition':True}
    pj('BYPASSED_BASELINE.json',bypass)
    hist=copy.deepcopy(j(B/'HISTORICAL_REUSE.json'));hist.update(current_source_packet='explicit_carry_source/',current_source_review='explicit_carry_review/',bypassed_preparation=bypass,current_authority=authority,historical_originals='All968 original bodies are exact in place or under prior/bypassed_simp_preparation; old source/control reviews are not relabeled as approval of c300.',author_disclosure=disclosure);pj('HISTORICAL_REUSE.json',hist)
    histories=copy.deepcopy(j(B/'HISTORY_AND_FAILURE_BINDINGS.json'));histories['bypassed_preparation']=bypass;histories['current_source']=review['candidate'];histories['new_native_or_provider_action']=ZERO;pj('HISTORY_AND_FAILURE_BINDINGS.json',histories)
    prep=copy.deepcopy(j(B/'AUTHOR_PREPARATION_HISTORY.json'));prep['current_preparation']={'kind':'DATA_ONLY_EXPLICIT_CARRY_DISABLED_CONTROLS','parent':REVIEW_COMMIT,'baseline':BASE_COMMIT,'actions':ZERO,'qualification':disclosure};pj('AUTHOR_PREPARATION_HISTORY.json',prep)
    put('README.md','# Disabled Eight17 explicit-carry proof preparation\n\nOne module, one original17/14 endpoint and three prospective native stages. All42 accepted inputs, the full audit, the entire native/restoration implementation and resource limits remain unchanged. Q9=3 remains permitted by the conclusion.\n\nThe genuine current source review is99c3ab709f3f18bc4f643c3596e825ab94647845, PASS_UNCOMPILED. Root authored the carry split; Cap independently reviewed it. The bypassed15636 controls and source were never activated. All968 baseline bodies and all earlier actual failures remain preserved.\n\nCurrent independent controls approval and fresh root live-fence/route/main checks remain pending. The author executed no controller, helper, Lean, checker, model, provider or ref action.\n')
    for n in ['assemble.py','review_checks.py.txt']:put('authoring/explicit_carry_'+n,(ROOT/n).read_bytes())
    # Preserve all self-describing original metadata before its final current rewrite.
    for n in ['gate_pins.json','SOURCE_MANIFEST.json','BODY_BINDINGS.json','AUTHOR_STATIC_CHECKS.json','CHANGE_INVENTORY.json','CONFIG_DELTA.json','METADATA_DELTA.json','PACKAGE.json','CONTROL_REVIEW_REQUIREMENTS.json']:
        put(PRIOR+n,BASE[n])
    current=file_map(P);pres=[]
    for n,b in sorted(BASE.items()):
        path=n if current.get(n)==b else PRIOR+n
        if n in ['gate_pins.json','SOURCE_MANIFEST.json','BODY_BINDINGS.json','AUTHOR_STATIC_CHECKS.json','CHANGE_INVENTORY.json','CONFIG_DELTA.json','METADATA_DELTA.json','PACKAGE.json','CONTROL_REVIEW_REQUIREMENTS.json']:path=PRIOR+n
        ck(current[path]==b,'whole original968 preserved:'+n);pres.append({'path':n,**ident(b),'current_preserved_path':path})
    pj('ORIGINAL968_BASELINE_PRESERVATION.json',{'schema':1,'baseline':bypass,'files':pres,'forward_and_inverse_exact':True,'all_native_attempts_of_baseline':0,'no_archived_code_execution':True})
    old_non={k:v for k,v in old_pins.items() if k!='files'};new_non={k:v for k,v in pins.items() if k!='files'};changes=[]
    for key in list(dict.fromkeys(list(old_non)+list(new_non))):
        if key not in old_non or key not in new_non or old_non.get(key)!=new_non.get(key):changes.append({'key':key,'before_present':key in old_non,'after_present':key in new_non,'before':old_non.get(key),'after':new_non.get(key)})
    tmp=copy.deepcopy(old_non)
    for c in changes:
        if c['after_present']:tmp[c['key']]=c['after']
        else:tmp.pop(c['key'])
    ck(tmp==new_non,'whole config forward')
    for c in reversed(changes):
        if c['before_present']:tmp[c['key']]=c['before']
        else:tmp.pop(c['key'])
    ck(tmp==old_non,'whole config inverse')
    pj('CONFIG_DELTA.json',{'schema':1,'baseline_commit':BASE_COMMIT,'baseline_file':PRIOR+'gate_pins.json','current_file':'gate_pins.json','changes':changes,'group_count':len(changes),'old_non_files':old_non,'new_non_files':new_non,'whole_forward':True,'whole_inverse':True,'files_rule':'Complete current map binds every regular file except itself. Restore exact old map and serialized bytes from baseline_file for inverse.'})
    # Every changed metadata body has a complete immutable original, not a reconstructed substitute.
    excluded={'SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','AUTHOR_STATIC_CHECKS.json','CHANGE_INVENTORY.json','METADATA_DELTA.json','PACKAGE.json','CONTROL_REVIEW_REQUIREMENTS.json'}
    rows=[]
    for n,b in file_map(P).items():
        if n in BASE and b!=BASE[n] and n not in excluded:rows.append({'path':n,'before':ident(BASE[n]),'after':ident(b),'preserved_original':PRIOR+n})
    pj('METADATA_DELTA.json',{'schema':1,'baseline':BASE_COMMIT,'changed_rows':rows,'self_describing_exclusions':sorted(excluded),'inverse':'Restore every complete preserved original. Excluded metadata is externally bound by actual Git and complete readback; no old body is dropped.','all_original968_preserved':True})
    additions=[n for n in file_map(P) if n not in BASE]
    planned_modified=set(n for n,b in file_map(P).items() if n in BASE and b!=BASE[n])|excluded
    pj('CHANGE_INVENTORY.json',{'schema':1,'baseline':BASE_COMMIT,'added_paths':additions,'modified_paths':sorted(planned_modified),'deleted_paths':[],'all_paths_are_additions_at_new_repository_root':True,'self_describing_metadata_bound_by_final_Git_and_readback':sorted(excluded)})
    parsed=ast.parse(ctl);old_parsed=ast.parse(old_ctl);fn={n.name:n for n in parsed.body if isinstance(n,ast.FunctionDef)};ofn={n.name:n for n in old_parsed.body if isinstance(n,ast.FunctionDef)}
    ck(set(fn)==set(ofn),'no new executable functions')
    for name in fn:
        if name!='preflight':ck(ast.get_source_segment(ctl,fn[name])==ast.get_source_segment(old_ctl,ofn[name]),'full unchanged executable function:'+name)
    for n in code_names:
        ast.parse((P/n).read_bytes(),filename=n)
        if n!='run_gate.py':ck((P/n).read_bytes()==BASE[n],'helper bytes unchanged:'+n)
    ck((P/'accepted_imports.json').read_bytes()==BASE['accepted_imports.json'],'whole42 manifest unchanged')
    ck((P/'runtime_manifest.json').read_bytes()==BASE['runtime_manifest.json'],'whole5151 runtime unchanged')
    ck(pins['limits']==old_pins['limits'] and pins['new_scope']==old_pins['new_scope'],'all native scope/resources unchanged')
    pj('AUTHOR_STATIC_CHECKS.json',{'schema':1,'status':'PASS_DATA_ONLY_AUTHOR_CHECKS_NOT_INDEPENDENT_CONTROLS','checks':checks,'check_count':len(checks),'failed':[],'actions':ZERO})
    count=len(file_map(P));requirements['approved_immutable_input_count']=count-2;requirements['packet_file_count']=count;pj('CONTROL_REVIEW_REQUIREMENTS.json',requirements)
    package={'schema':1,'status':'COMPLETE_DISABLED_EXPLICIT_CARRY_CONTROL_PREPARATION','root':NEW_ROOT,'parent':REVIEW_COMMIT,'proposed_branch':BRANCH,'proposed_workflow':WORKFLOW,'scope':pins['new_scope'],'limits':pins['limits'],'outer_job_minutes':90,'packet_files':count,'pin_files':count-1,'immutable_approval_rows':count-2,'manifest_files':count-4,'body_binding_files':count-3,'source_candidate':SOURCE_COMMIT,'source_review':REVIEW_COMMIT,'source':review['source'],'audit':review['audit'],'baseline_commit':BASE_COMMIT,'baseline_files':968,'baseline_native_attempts':0,'current_source_packet_files':17,'current_source_review_files':6,'native_stage_bytes':3921,'native_stage_sha256':'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4','controller_groups':len(cg),'workflow_groups':len(wg),'config_groups':len(changes),'current_control_approval':None,'native_acceptance':None,'author_actions':ZERO,'author_disclosure':disclosure}
    pj('PACKAGE.json',package)
    ex={'BODY_BINDINGS.json','INDEPENDENT_CONTROL_REVIEW.json','SOURCE_MANIFEST.json','gate_pins.json'}
    f={n:ident(b) for n,b in file_map(P).items() if n not in ex};pj('SOURCE_MANIFEST.json',{'schema':1,'excluded_recursive_and_mutable_metadata':sorted(ex),'file_count':len(f),'files':f})
    ex.remove('SOURCE_MANIFEST.json');f={n:ident(b) for n,b in file_map(P).items() if n not in ex};pj('BODY_BINDINGS.json',{'schema':1,'excluded_recursive_and_mutable_metadata':sorted(ex),'file_count':len(f),'files':f})
    pins['files']={n:h(b) for n,b in file_map(P).items() if n!='gate_pins.json'};put('gate_pins.json',js(pins))
    final=file_map(P);ck(len(final)==count and len(pins['files'])==count-1,'final complete file count');ck(all(h(final[n])==v for n,v in pins['files'].items()),'final complete pins');ck(pins['enabled'] is False,'remains disabled')
    rows=[{'path':n,**ident(b)} for n,b in final.items()];(ROOT/'PUBLISH_ROWS.json').write_bytes(js(rows))
    handoff={**package,'local_packet':str(P),'controller':ident(ctl.encode()),'workflow':ident(wf.encode()),'pins':ident(js(pins)),'source_authority':authority,'author_static_checks':len(checks)-3,'final_metadata_checks':3,'required_status':requirements['required_status'],'review_descriptor_keys':['file','sha256']}
    (ROOT/'LOCAL_HANDOFF.json').write_bytes(js(handoff));print(json.dumps({k:v for k,v in handoff.items() if k not in ['author_disclosure','source_authority']}))

if __name__=='__main__':main()
