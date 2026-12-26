#!/usr/bin/env python3
"""Assemble an admission from already verified original evidence."""
from pathlib import Path
import hashlib, json, stat, shutil

ROOT=Path(__file__).resolve().parent
OUT=ROOT.parent/'three-f3-acceptance'
OUT.mkdir(exist_ok=True)
def read(p): return json.loads(p.read_text())
def sha(b): return hashlib.sha256(b).hexdigest()
def binding(p):
    b=p.read_bytes()
    return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

review=read(ROOT/'ROOT_ORIGINAL_NATIVE_CHECKS.json')
custody=read(ROOT.parent/'three-f3-custody-packet/ROOT_WHOLE_READBACK.json')
assert review['status']=='PASS_ROOT_ORIGINAL_NATIVE_VERIFICATION' and review['check_count']==7595 and review['failed_checks']==[]
assert custody['status']=='PASS_COMPLETE_ORIGINAL_CUSTODY_READBACK' and len(custody['text_full_readbacks'])==41 and len(custody['binary_full_readbacks'])==3 and custody['exact44additions']
pub=custody['publication']; allrows=read(ROOT/'SELECTED_BODY_BINDINGS.json')['bindings']+[read(ROOT/'ADDITIONAL_ORIGINAL_INTAKE_BINDING.json')]; rows={r['path']:r for r in allrows}
work='r64-fourteen-fourth-pruning-fifth-native'
runpath=ROOT/'selected_originals'/work/'evidence/run.json'
run=read(runpath);pins=read(ROOT.parent/'three-f3-active-remote/gate_pins.json')
def provider(name):
    r=rows[name]
    return {'kind':'repository_file','repository':'taco-jpg/p196-algorithm','commit':pub['commit'],'path':pub['root']+'/selected_originals/'+name,'bytes':r['bytes'],'sha256':r['sha256'],'git_blob_sha1':r['git_blob_sha1'],'mode':'100644','crc32':r['CRC32'],'original_zip_mode':r['original_zip_mode'],'original_permission_mode':stat.S_IMODE(r['original_zip_mode'])}
targets=[]
for t,v,actual in zip(pins['targets'],review['targets'],run['targets']):
    targets.append({**t,'source':provider(v['source_member']),'audit':provider(v['audit_member']),'object':provider(v['object_member']),'trace_sha256':None,'canonical_replay_key':None,'endpoint_axioms':actual['endpoint_axioms'],'complete_source_type':v['literal_type'],'complete_literal_audit_type':v['expanded_literal_audit_type'],'public_telescope':v['public_telescope'],'original_binders':17,'original_premises':14,'conclusion_implications':5,'additional_public_premises':0,'genuine_source_review':v['genuine_source_review'],'stages':v['actual_stages'],'mathematical_delta':v['new_result']})
receipt={'schema':1,'status':'GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION','P196':'UNDECIDED','root_owner':64,
 'source_control_authorities':{'genuine_source_reviews':{t['module']:t['genuine_source_review']['review_commit'] for t in targets},'genuine_control_review':'c5a1edaa9073f523e9641d1d86bb25c5cff72d50','control_sha256':'0d2a917ac9a5de61481a90542d785d83babb6f7b362bba1fa9942e02487d5a43','native_candidate':'f487785ca322247a5619571dd81078dc2d433a60','root_control_authenticity_checks':4913,'root_launch_reservation':'62bc330f71a3199acb2dffcaa55a9f964b919585','active_source':'cfda06fa3779c6067bacbcefa00816abbfbdb824'},
 'original_run':{**review['original_run'],'workflow_id':469633120,'branch':'research/f86-fourteen-fourth-pruning-fifth-native-20261225','status':'success','scope':run['scope'],'native_processes_started':9,'native_launch_attempts':9,'old_source_compilations':0,'old_replays':0,'version_probes':0,'canonical_key_updates':0,'canonical_activation':False,'activation_fence':3,'log_attempts':1,'log_outcome':'Transport closed, no complete raw log string; no retry.','artifact_attempts':1,'artifact_id':17936834861,'artifact_closed':True,'artifact_bytes':37739550,'artifact_sha256':'6c376150f377c9bfc0b06f8a6afa1bd58f3e00e25862f7c3e4c7565a72400069','reusable_original_artifact_file_id':'file_00000000a5ec91f596bae1abb340b7f7'},
 'original_selected_custody':{'commit':pub['commit'],'root':pub['root'],'tree':pub['tree'],'packet_tree':custody['packet_tree'],'selected_members':22,'text_bodies_freshly_read':41,'complete_binary_objects_freshly_read':3,'exact44adds':True,'full_archive_custody':True,'whole_outer_and_inner_carriers_locally_preserved':True,'full_carriers_in_this_Git_commit':False,'next_Library_checkpoint_inclusion_pending':True,'original_inner_archive':review['original_carriers'],'absent_members':[]},
 'accepted_modules':3,'accepted_endpoints':3,'accepted_inputs_before':51,'branch_closure_count_after':54,'global_union_count_claimed':False,'admitted_scope':run['scope'],'targets':targets,
 'native_receipt':{'commit':pub['commit'],'path':pub['root']+'/selected_originals/'+work+'/evidence/run.json',**binding(runpath)},
 'exact_native_commands':[{'module':s['module'],'stage':s['stage'],'command':s['command'],'cwd':s['cwd'],'returncode':s['returncode'],'seconds':s['seconds'],'log_sha256':s['log_sha256']} for s in run['stages']],
 'runtime':run['runtime'],'original_compiler_binary_sha256':run['original_compiler_binary_sha256'],'original_full_std_inventory':run['original_full_std_inventory'],
 'root_data_review':{'checks':7595,'status':review['status'],'commit':pub['commit'],'path':pub['root']+'/ROOT_ORIGINAL_NATIVE_CHECKS.json',**binding(ROOT/'ROOT_ORIGINAL_NATIVE_CHECKS.json'),'native_execution_by_verifier':0},
 'mathematical_delta':{'branch_context':'Each conclusion is conditional on the unchanged full original17-binder/14-premise/five-implication statement.','fourth':'Under U10=14, U14 is3,4 or9, with SAME-history correlated Q9 alternatives and exact cuts.','pruning':'Under U10=14, Q14 is neither12 nor17.','fifth':'Under U10=14, Q14 is neither11 nor13. Under U14=3, Q14 belongs to14,15,16,18 and U15>=9; the stated zero reflected U carry forces the exact U15/T15/R15/Q14 specialization.','original196_entry_proved':False,'global_nonpalindrome_proved':False},
 'qualifications':['This admits exactly three complete branch endpoints, not P196.','All original51 input objects and runtime inventory were unchanged through all9 stages.','Only standard propext, Classical.choice, Quot.sound occur in the six actual full-endpoint axiom logs.','Named-support source signatures and expanded literal imported audit signatures are separately bound; the actual successful imported audits verify their definitional agreement.','No trace or canonical replay key was produced; their null fields remain null.','Historical unknown original compiler and full Std inventory fields remain null; the current controlled runtime is separately pinned.','The raw job-log transport failed once; complete original artifact bytes supply the original source, object, stage log, full audit and native receipt evidence.','Generic UTF-8 Git fetch rejected binary readback; all three complete newly published binary objects were subsequently read byte-exactly using dedicated fetch_file with base64 encoding.','No accepted source was recompiled or replayed during original execution or Root verification.','The next Fifteenth consumer needs a minimal53-input cone containing Fourth and Pruning; Fifth remains accepted but is not an unnecessary dependency.']}
(OUT/'ROOT_NATIVE_ACCEPTANCE.json').write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n')
shutil.copyfile(ROOT.parent/'three-f3-custody-packet/ROOT_WHOLE_READBACK.json',OUT/'ROOT_CUSTODY_READBACK.json')
shutil.copyfile(ROOT.parent/'three-f3-custody-packet/BINARY_READBACK_TRANSPORT_FAILURE.json',OUT/'BINARY_READBACK_TRANSPORT_FAILURE.json')
shutil.copyfile(__file__,OUT/'BUILD_ROOT_ADMISSION.py')
print(json.dumps({'status':receipt['status'],'modules':3,'full_endpoints':3,'original_stages':9,'files':len(list(OUT.iterdir())),'bytes':sum(p.stat().st_size for p in OUT.iterdir())}))
