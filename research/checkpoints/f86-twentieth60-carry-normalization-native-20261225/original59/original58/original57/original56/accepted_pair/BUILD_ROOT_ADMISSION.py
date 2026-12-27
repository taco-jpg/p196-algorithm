from pathlib import Path
import json,hashlib,stat,shutil
R=Path(__file__).resolve().parent;B=R.parent;O=B/'three-zero-f1-acceptance';O.mkdir(exist_ok=True)
def J(p):return json.loads(p.read_text())
def binding(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
v=J(B/'root-three-zero-original-reproduction/THREE_ZERO54_ORIGINAL_DATA_CHECKS.json');c=J(B/'three-zero-f1-custody-packet/ROOT_WHOLE_READBACK.json');pub=c['publication'];vr=J(B/'three-zero-original-verification-publication/ROOT_PUBLICATION_READBACK.json');vp=vr['publication']
assert v['status']=='PASS_HELD_ORIGINAL_THREE_ZERO54_DATA_VERIFICATION' and v['check_count']==13123 and v['failed_checks']==[]
assert len(c['text_full_readbacks'])==27 and len(c['binary_full_readbacks'])==2 and c['exact_additions']==29
assert vr['status']=='PASS_ROOT_WHOLE_PUBLICATION_READBACK' and len(vr['readbacks'])==14
rows={x['original_path']:x for x in J(R/'SELECTED_ORIGINAL_ROWS.json')};W='r64-fourteen-three-zero-cut-native';run=J(R/'selected_originals'/W/'evidence/run.json');pins=J(B/'root-three-zero-active-finalization/gate_pins.json')
assert run['status']=='passed' and run['native_processes_started']==6 and len(run['targets'])==2 and len(run['stages'])==6
assert all(s['returncode']==0 and s['status']=='passed' for s in run['stages'])
def provider(n):
 x=rows[n];f=R/'selected_originals'/n
 return {'kind':'repository_file','repository':'taco-jpg/p196-algorithm','commit':pub['commit'],'path':pub['root']+'/selected_originals/'+n,**binding(f),'crc32':f"{x['crc32']:08x}",'original_zip_mode':x['full_posix_mode'],'original_permission_mode':stat.S_IMODE(x['full_posix_mode'])}
targets=[]
for i,(x,t) in enumerate(zip(v['targets'],pins['targets'])):
 assert (x['original_binders'],x['original_premises'],x['conclusion_implications'])==[(16,11,0),(17,14,5)][i]
 target={**t,**{k:x[k] for k in ['trace_sha256','canonical_replay_key','endpoint_axioms','complete_source_type','complete_literal_audit_type','public_telescope','original_binders','original_premises','conclusion_implications','additional_public_premises','genuine_source_review']},'stages':x['actual_stage_records']}
 for name in ['source','audit','object']:target[name]=provider(x[name]['member'])
 targets.append(target)
r=J(B/'fifteenth-f1-acceptance/ROOT_NATIVE_ACCEPTANCE.json')
r.update(accepted_modules=2,accepted_endpoints=2,accepted_inputs_before=54,branch_closure_count_after=56,admitted_scope=run['scope'],targets=targets)
r['source_control_authorities']={'genuine_source_review':'51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2','genuine_control_review':'0cfaeaba335357d126ce502ca893867a3999cbbc','control_sha256':'af0b43bb76ce5001febf94e919c56d7a0761f601b5015d2abc6b211e2f76aad6','native_candidate':'99c06bca8c72283cadc982b73c02356ff4798689','root_control_authentication':'9682c280cbdba0bb4c7b04861e60963eb34909e4','root_control_checks':5222,'root_launch_event':9971,'active_source':'e544234ae062f8cd81dfd683bb16dd33e19eb1bd','generic_author':179,'first_generic_native_owner':64,'generic_first_native_delegation_event':9935}
r['original_run']={**v['original'],'aggregate':'success','workflow_id':469705660,'branch':'research/f86-fourteen-three-zero-cut-native-20261225','status':'success','scope':run['scope'],'native_processes_started':6,'native_launch_attempts':6,'old_source_compilations':0,'old_replays':0,'version_probes':0,'canonical_key_updates':0,'canonical_activation':False,'activation_fence':1,'log_attempts':0,'log_outcome':'Not requested. Complete original artifact acquired for both objects and all six stages; no raw-console acquisition is claimed.','artifact_attempts':1,'artifact_closed':True,'artifact_bytes':38385050,'artifact_sha256':'5bf72e87f76272d7add2f3e736b4df8d53a642b74ff3696a8b51fca8767f2f30','reusable_original_artifact_file_id':'file_00000000b0f891f5ac20fb93265dcfda'}
r['original_selected_custody']={'commit':pub['commit'],'root':pub['root'],'tree':pub['tree'],'packet_tree':c['packet_tree'],'selected_members':18,'text_bodies_freshly_read':27,'complete_binary_objects_freshly_read':2,'exact_additions':29,'whole_outer_and_inner_carriers_preserved':True,'full_carriers_in_this_Git_commit':False,'historical_pending_manifest_preserved':True,'completed_original_verification':vp,'Library':{'file_id':'libfile_8b22e77cc93c8191a384d642e0cc9a40','version':8,'archive_bytes':417140553,'archive_sha256':'f7bc8eb7aae54d8497f4640b7929f4c347af76afe5f9d18fc2e923b1808bb73f'}}
r['native_receipt']={'commit':pub['commit'],'path':pub['root']+'/selected_originals/'+W+'/evidence/run.json',**binding(R/'selected_originals'/W/'evidence/run.json')}
r['exact_native_commands']=[{k:s[k] for k in ['module','stage','command','cwd','returncode','seconds','log_sha256']} for s in run['stages']]
for k in ['runtime','original_compiler_binary_sha256','original_full_std_inventory']:r[k]=run[k]
r['root_data_review']={'checks':13123,'status':v['status'],'whole_report':binding(B/'root-three-zero-original-reproduction/THREE_ZERO54_ORIGINAL_DATA_CHECKS.json'),'commit':vp['commit'],'encoded_path':vp['root']+'/verifier/THREE_ZERO54_ORIGINAL_DATA_CHECKS.json.gz.base64','encoding_manifest':vp['root']+'/ENCODED_DATA_REPORTS.json','raw_report_git_upload_claimed':False,'root_actual_reproduction_exact':True,'native_execution_by_verifier':0}
r['original_verifier_role_disclosure']=v['role_disclosure'];r['original_evidence_qualifications']=v['qualifications']
r['targets'][0]['mathematical_delta']='Under the complete16/11/0 growing-step contract, a preceding9 with low input carry1 and reflected input carry0 forces reflected output carry1; the admissible input head is not9 and all width bounds remain explicit.'
r['targets'][1]['mathematical_delta']='Under the complete original17/14/five actual196 Seventeen branch and U10=14,U14=3, reflected U carry atL-15 equals1, Q14!=14 and Q14 is15,16 or18; every previous Fifth-column conclusion is retained.'
r['qualifications']=['Exactly two complete endpoints are admitted: original16/11/0 generic and original17/14/five actual196 consumer.','Compilation, same-object official replay and full imported audit all passed for each endpoint, in declared order.','The generic original object remains unchanged through every later consumer stage.','All original54 source/provider records and object snapshots/links remain unchanged through every stage. Old object roots were intentionally absent from the export.','The original5151-entry runtime inventory remains identical before and after every actual native stage.','The scoped54-to56 count concerns this exact dependency cone only; no global union count or merger with the separate Fifteenth54 cone is claimed.','Both full original carriers are saved in Library8; all selected texts and both compiled objects were freshly read in full from Git.','LOG0 and ART1 COMPLETE_CLOSED are preserved; no original endpoint was reacquired.','Trace and canonical replay key remain null. Historical original compiler and full Std inventory fields remain null.','The generic axiom set is propext/Quot.sound; the consumer uses the standard three axioms only.','No global original196 branch-entry theorem or global nonpalindromicity is claimed.']
assert r['accepted_modules']==r['accepted_endpoints']==len(r['targets'])==2
assert r['original_run']['head']==run['source_commit'] and r['admitted_scope']=={'accepted_inputs':54,'new_modules':2,'new_endpoints':2,'native_stages':6}
(O/'ROOT_NATIVE_ACCEPTANCE.json').write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n')
shutil.copyfile(B/'three-zero-f1-custody-packet/ROOT_WHOLE_READBACK.json',O/'ROOT_CUSTODY_READBACK.json')
shutil.copyfile(B/'three-zero-original-verification-publication/ROOT_PUBLICATION_READBACK.json',O/'ROOT_ORIGINAL_VERIFICATION_READBACK.json')
shutil.copyfile(__file__,O/'BUILD_ROOT_ADMISSION.py')
print(json.dumps({'status':r['status'],'accepted_modules':2,'accepted_endpoints':2,'before':54,'after':56,'files':4,'receipt':binding(O/'ROOT_NATIVE_ACCEPTANCE.json')}))
