#!/usr/bin/env python3
"""Assemble reviewed archive data and original custody evidence; execute no archive code."""
from pathlib import Path
import hashlib, json, shutil

R=Path('/home/agent/audit_eight31_original_custody_0001')
O=Path('/home/agent/root_eight31_retry1_original_51868967017')
P=R/'publication'
P.mkdir(exist_ok=True)
G='research/checkpoints/f86-eight-thirty-one-native-20261225'
E=G+'/actual_51868967017_1'
BOOT=O/'original/r64-eight-thirty-one-bootstrap'
N='r64-eight-thirty-one-native/'
MOD='P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport'
STEM=MOD.rsplit('.',1)[1]
HEAD='cacd758dd44e51c1389ca096b538597430f66b7a'
PARENT='f6128434ee9c1a505668a860e6c23654904ef241'

def pin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def read(p):return json.loads(p.read_text())
def write(name,obj):
    p=P/name;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n')
def copy(src,name):
    p=P/name;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(src.read_bytes())

v=read(R/'VERIFICATION.json')
assert v['failed']==[] and v['check_count']==5385 and v['status']=='PASS_ORIGINAL_EIGHT31_CUSTODY'
metadata=read(O/'ORIGINAL_METADATA.json');library=read(O/'LIBRARY_RECEIPT.json')
hosting=read(O/'OBJECT_HOSTING.json');endpoint=read(BOOT/'ENDPOINTS.json')['endpoints'][0]
run=read(O/'original'/N/'evidence/run.json');pins=read(BOOT/'gate_pins.json')
assert run['status']=='passed' and len(run['stages'])==3
source_path=N+'lean/'+MOD.replace('.','/')+'.lean'
audit_path=N+'lean/Audits/'+STEM+'.lean'
object_path=N+'objects/'+MOD.replace('.','/')+'.olean'
source=pin((O/'original'/source_path).read_bytes())
audit=pin((O/'original'/audit_path).read_bytes())
new_object=pin((O/'original'/object_path).read_bytes())

originals=[
    N+'evidence/run.json',N+'evidence/imports/intake.json',N+'evidence/imports/accepted_imports.json',
    source_path,audit_path,
    N+'evidence/'+STEM+'.compile.log',N+'evidence/'+STEM+'.official_replay.log',N+'evidence/'+STEM+'.imported_audit.log',
    'r64-eight-thirty-one-native-export-manifest.json','r64-eight-thirty-one-bootstrap.log',
    'r64-eight-thirty-one-native-controller.log','r64-eight-thirty-one-runtime-bootstrap-status.json',
    'r64-eight-thirty-one-runtime-hydration.json','r64-eight-thirty-one-runtime-hydration.log',
    'r64-eight-thirty-one-runtime-download.log','r64-eight-thirty-one-runtime-parent.log',
    'runtime-evidence/export_receipt.json','runtime-evidence/job_outcomes.json'
]
for name in originals:copy(O/'original'/name,'original/'+name)
for name in ['ORIGINAL_METADATA.json','LIBRARY_RECEIPT.json','OBJECT_HOSTING.json']:copy(O/name,name)
for name in ['VERIFICATION.json','verify_original.py','HOSTING_PARENT_CHECK.json','ACTUAL_ACTIVATION_TREE.json']:copy(R/name,name)
for src,name in [(R/'GENUINE_CONTROL_REVIEW.json','authority/INDEPENDENT_CONTROL_REVIEW.json'),(R/'ACTUAL_WORKFLOW.yml','authority/ACTUAL_WORKFLOW.yml'),(BOOT/'ENDPOINTS.json','authority/ENDPOINTS.json'),(BOOT/'source_reviews/OuterElevenTenEighthThirtyOneSupport.json','authority/INDEPENDENT_SOURCE_REVIEW.json'),(BOOT/'gate_pins.json','authority/gate_pins.json')]:copy(src,name)

failure={'schema':1,'original_run':51868967017,'original_job':160361251231,'request_count':1,'available':False,'actual_error':'Transport closed','retry_performed':False,'projection_verified':False,'qualification':'The original sealed archive contains the native stage logs and all selected bytes. The original provider job log and its console projection were not obtained. No substitute log or synthetic projection is claimed.'}
write('ORIGINAL_JOB_LOG_FAILURE.json',failure)
write('OBSERVED_NATIVE_STAGES.json',{'schema':1,'source':'Exact original sealed run.json and same-archive stage logs.','original_run':51868967017,'stages':run['stages'],'target':run['targets'][0],'no_new_execution_by_verifier':True})

transport={'codec':'gzip','raw':{**new_object,'hosted_raw':False,'original_mode':v['object_original_mode']},'gzip':{**hosting['hosted_payload'],'git_blob_sha1':hosting['hosted_git_blob'],'hosted':True,'commit':PARENT,'path':hosting['path'],'original_readback_count':1},'parameters':hosting['deterministic_gzip_parameters'],'original_artifact_id':17881261653,'original_outer':v['outer'],'inner_member':'r64-eight-thirty-one-native-evidence.zip','inner':v['inner'],'original_object_member':object_path,'verifier_rehosted_payload':False,'verifier_refetched_hosted_binary':False}
write('OBJECT_TRANSPORT.json',transport)

observed={'run_id':51868967017,'job_id':160361251231,'attempt':1,'head_sha':HEAD,'head_branch':metadata['run']['head_branch'],'event':'push','artifact_id':17881261653,'provider_conclusion':'success','artifact_acquisition_requests':1,'job_log_acquisition_requests':1,'job_log_available':False,'job_log_bytes':None,'job_log_sha256':None,'job_log_failure':'Transport closed; no retry authorized or performed'}
qualification='This is data-only verification of the already acquired original. The reviewer authored the retry1 preparation and does not self-approve those controls: the genuine independent controls are Cap f5a07373. All original stage receipts, source, literal audit and new object bytes are authenticated. Old object roots and runtime binaries were intentionally not exported; their original complete preservation results are recorded and authenticated, with no fresh physical access claimed. The complete provider job log and console projection are unavailable after one Transport closed result. Raw object Git identity is computed, not hosted; the inherited deterministic gzip is hosted and exactly reconstructs the raw original. No P196/global result, canonical key, new proof execution or finite-table reevaluation is claimed.'
pairs={4:[9],6:[4,5,6,9,12,13],7:[6,7,8,9,10,11],8:[7,8,9,10,11,12,13,14],9:[7,9,14],10:[8,9,17],11:[10,11,12,13]}
assert sum(map(len,pairs.values()))==31
outcome={'schema':'p196-original-acceptance-v1','status':'ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT','p196_status':'UNDECIDED','original':observed,'scope':run['scope'],'endpoint':endpoint['endpoint'],'original_binders':17,'original_premises':14,'literal_type':endpoint['literal_type'],'literal_type_sha256':endpoint['literal_type_sha256'],'audit_literal_type':endpoint['audit_literal_type'],'audit_literal_type_sha256':endpoint['audit_literal_type_sha256'],'stages':run['stages'],'source':{**source,'original_member':source_path,'original_mode':v['source_original_mode']},'audit':{**audit,'original_member':audit_path,'original_mode':v['audit_original_mode']},'new_object':{**new_object,'hosted_raw':False,'original_mode':v['object_original_mode']},'object_transport':transport,'endpoint_axioms':run['targets'][0]['endpoint_axioms'],'trace_sha256':None,'canonical_replay_key':None,'old_source_compilations':0,'old_replays':0,'canonical_key_updates':0,'canonical_activation':False,'data_only_checks':5385,'verification_file':'VERIFICATION.json','archive':{'outer':v['outer'],'inner':v['inner'],'manifest_payloads':878,'members':879,'bootstrap_bodies':787,'omitted_regular_files':[]},'library':library,'mathematical_result':{'coordinate_convention':'Literal zero-based columnSum d L indices.','conditional_branch':{'U4':9,'U5':8},'derived_width_lower_bound':17,'U7_to_U8_support':pairs,'support_pair_count':31,'correlations':{'U7=4,U8=9':[[9,9,9],[10,0,0]],'U7=9,U8=7':[[10,15,9]],'U7=9,U8 in {9,14}':[[14,0,0]]},'correlation_coordinates':['Q6','Q7','Q8'],'same_history':True,'added_external_premises':False,'whole_word_existence_claim':False},'reviewer':{'agent':'root/audit_existing','prior_retry1_controls_author':True,'genuine_independent_controls_commit':'f5a073732cb5e2da2e92a687c80107ca29886fd3','current_scope':'Original data/custody verification only.'},'qualification':qualification}
write('OUTCOME.json',outcome)
write('ACTUAL_CUSTODY_REVIEW.json',{'schema':1,'status':'PASS_ORIGINAL_EIGHT31_CUSTODY','reviewer':outcome['reviewer'],'reviewed_original':observed,'source':outcome['source'],'audit':outcome['audit'],'new_object':outcome['new_object'],'endpoint':endpoint['endpoint'],'full_literal_type':endpoint['literal_type'],'scope':run['scope'],'checks':{'passed':5385,'failed':[],'complete_report':'VERIFICATION.json','archive_member_checks':879,'manifest_payload_hashes':878,'exact_activation_blobs':787,'complete_input_rows':43,'recorded_runtime_entries':5151,'actual_native_stages':3},'genuine_prior_authorities':{'control_review':{'commit':'f5a073732cb5e2da2e92a687c80107ca29886fd3','path':'research/checkpoints/f86-eight31-introduction-linter-retry1-control-review-20261225/INDEPENDENT_CONTROL_REVIEW.json',**pin((R/'GENUINE_CONTROL_REVIEW.json').read_bytes())},'source_review':{'commit':'aa7c865d47df83e5e449584d6cc022fa6bf34e88',**pin((BOOT/'source_reviews/OuterElevenTenEighthThirtyOneSupport.json').read_bytes())}},'preservation':{'all43_input_rows_and_providers_exact':True,'all43_source_bytes_verified':True,'original43_object_hashes_links_and_readonly_postchecks_exact':True,'full_runtime_postcheck_before_native_and_after_each_stage':True,'runtime_record_sha256':v['runtime_record_sha256'],'historically_unknown_symlink_modes':12,'original_compiler_binary_sha256':None,'original_full_std_inventory':None,'trace_sha256':None,'canonical_replay_key':None},'missing_evidence':failure,'reviewer_actions':{'provider_calls':0,'original_acquisitions':0,'native_processes':0,'controller_or_helper_invocations':0,'finite_table_reevaluations':0,'ref_changes':0,'raw_object_hosting':0},'qualification':qualification})
write('CUSTODY.json',{'schema':1,'status':'AUTHENTICATED_ORIGINAL','original':observed,'archive':outcome['archive'],'library':library,'bootstrap':{'head':HEAD,'packet_tree':v['bootstrap_tree'],'body_count':787,'omissions':0,'actual_tree_binding_file':'ACTUAL_ACTIVATION_TREE.json'},'source_and_audit':{'source':outcome['source'],'audit':outcome['audit']},'object_transport':transport,'full_original_job_log':failure,'acquisition_owner':'root','custody_verifier':'root/audit_existing','prior_controls_authorship_disclosed':True,'original_archive_code_executed':False,'qualification':qualification})
write('NEW_REUSE_RECORD.json',{'schema':1,'module':MOD,'imports':pins['targets'][0]['source_imports'],'endpoint':endpoint['endpoint'],'source':{**source,'original_mode':v['source_original_mode'],'immutable_commit':HEAD,'immutable_path':G+'/'+pins['targets'][0]['source_file'],'original_archive_member':source_path},'audit':{**audit,'original_mode':v['audit_original_mode'],'immutable_commit':HEAD,'immutable_path':G+'/'+pins['targets'][0]['audit_file'],'original_archive_member':audit_path},'object':{**new_object,'original_mode':v['object_original_mode'],'hosted_raw':False,'original_archive_member':object_path},'object_transport':transport,'original_acceptance':{'status':outcome['status'],'head':HEAD,'run_id':51868967017,'job_id':160361251231,'attempt':1,'artifact_id':17881261653,'source_sha256':source['sha256'],'object_sha256':new_object['sha256'],'audit_sha256':audit['sha256'],'endpoint_axioms':run['targets'][0]['endpoint_axioms'],'trace_sha256':None,'canonical_replay_key':None,'stages':[{'stage':s['stage'],'status':s['status'],'returncode':s['returncode'],'seconds':s['seconds'],'log_sha256':s['log_sha256']} for s in run['stages']],'runtime_manifest_sha256':run['runtime_inventory_before_native']['manifest_sha256'],'runtime_record_sha256':v['runtime_record_sha256'],'original_compiler_binary_sha256':None,'original_full_std_inventory':None},'future_restoration_mode':None,'future_current_normalization_performed':False,'qualification':'This is an original reuse identity record, not a new execution or automatic input-admission permission. Current readonly normalization, if later used, must be separately recorded and must not replace the original mode.'})

readme='''# Eight31 original acceptance and custody\n\nThe original first retry run 51868967017 / attempt 1 at cacd758dd44e51c1389ca096b538597430f66b7a completed compile, official replay, and the literal full-type audit for one Eight31 endpoint. The 5,385 data checks in VERIFICATION.json passed.\n\nThe exact original 17 binders and 14 premises are retained. In the existing U4 = 9 and U5 = 8 branch, the endpoint proves width at least 17 and the literal 31 (U7,U8) alternatives, including the stated Q6/Q7/Q8 correlations. No whole-word existence or global P196 conclusion follows.\n\nThe sealed archive has 879 members, 878 hashed payloads, all 787 original activated bootstrap bodies, and zero export omissions. All 43 source/provider/object identities and recorded whole-root/runtime postchecks are authenticated. The runner's old object roots and runtime binaries were intentionally not exported. No new physical access to those old roots is claimed. Historical unknown runtime fields and 12 unknown symlink modes remain unknown.\n\nThe provider job-log request failed once with Transport closed. It was not retried. No original provider job log or console projection is claimed; the exact stage logs are available inside the authenticated archive.\n\nThe raw new object remains exact in the original archive. Its computed raw Git identity is not hosted. The deterministic gzip was hosted once by root in parent f6128434ee9c1a505668a860e6c23654904ef241 and is inherited unchanged; OBJECT_TRANSPORT.json distinguishes these identities.\n\nThe custody reviewer previously authored the disabled retry1 controls. The operative independent controls review is Cap's f5a073732cb5e2da2e92a687c80107ca29886fd3. This packet verifies actual original data and does not self-approve those controls. No original provider acquisition, native execution, finite reevaluation, controller/helper invocation, or ref action occurred during custody verification.\n'''
(P/'README.md').write_text(readme)
for diagnostic in sorted((R/'assembly_diagnostics').iterdir()):copy(diagnostic,'assembly_diagnostics/'+diagnostic.name)
copy(R/'assemble_publication.py','assemble_publication.py')
rows=[]
for p in sorted(P.rglob('*')):
    if p.is_file():rows.append({'path':p.relative_to(P).as_posix(),**pin(p.read_bytes()),'git_mode':'100644'})
write('PUBLICATION_BINDINGS.json',{'schema':1,'root':E,'parent':PARENT,'new_text_body_count_excluding_this_map':len(rows),'new_text_bodies':rows,'inherited_hosted_object':{'path':hosting['path'],'git_blob_sha1':hosting['hosted_git_blob'],'bytes':hosting['hosted_payload']['bytes'],'sha256':hosting['hosted_payload']['sha256']},'all_original_archive_rows':'VERIFICATION.json','no_raw_object_rehosting':True})
rows=[]
for p in sorted(P.rglob('*')):
    if p.is_file():rows.append({'path':p.relative_to(P).as_posix(),**pin(p.read_bytes()),'git_mode':'100644'})
(R/'PUBLICATION_FILES.json').write_text(json.dumps({'parent':PARENT,'root':E,'files':rows,'count':len(rows),'bytes':sum(x['bytes'] for x in rows)},indent=2)+'\n')
print(json.dumps({'files':len(rows),'bytes':sum(x['bytes'] for x in rows),'outcome':pin((P/'OUTCOME.json').read_bytes()),'custody_review':pin((P/'ACTUAL_CUSTODY_REVIEW.json').read_bytes())},indent=2))
