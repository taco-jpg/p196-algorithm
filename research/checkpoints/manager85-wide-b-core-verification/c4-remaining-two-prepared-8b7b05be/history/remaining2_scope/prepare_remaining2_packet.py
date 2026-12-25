#!/usr/bin/env python3
"""Assemble inactive exact2/3+89 continuation; no native or remote execution."""
import ast,copy,difflib,hashlib,json,os,shutil,tempfile
from pathlib import Path
from render_remaining2_gate import render,VALUE,VALUE_HANDOFF,VALUE_REVIEW,SCOPE,QUEUE,ZERO
ROOT=Path(__file__).resolve().parent
MANAGER=ROOT.parent
BASE=MANAGER/'c4_three_consumer_continuation_preparation_628cab9c'
VALUE_ROOT=MANAGER/'c4_remaining3_terminal_review/accepted_value_handoff'
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return (json.dumps(x,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True);fd,t=tempfile.mkstemp(prefix='.'+p.name+'.',dir=p.parent)
 try:
  with os.fdopen(fd,'wb') as f:f.write(b);f.flush();os.fsync(f.fileno())
  os.replace(t,p)
 finally:
  if os.path.exists(t):os.unlink(t)
def copy_exact(src,dst,digest=None):
 b=src.read_bytes();assert not src.is_symlink();assert digest is None or sha(b)==digest;put(dst,b);return b
def main():
 old_gate=(BASE/'packet/gate.py').read_bytes();old_manifest=(BASE/'packet/input-manifest.json').read_bytes()
 assert sha(old_gate)=='9bd3474a9d4b830da8963e92d148071f4e982e73b3f779006f835a37973d301c'
 assert sha(old_manifest)=='a31b7fea65d8f2fac003dfdbdde7aa1225318c108b60c076ff1c67914b51b2f9'
 assert not (ROOT/'packet').exists(),'Existing packet requires explicit delta, not automatic overwrite'
 c=json.loads(old_manifest);old_c=copy.deepcopy(c)
 value_bytes=(VALUE_ROOT/'accepted_input_handoff.json').read_bytes();assert sha(value_bytes)==VALUE_HANDOFF
 value=json.loads(value_bytes);value_row=value['accepted_input'];assert value_row['module']==VALUE
 assert value['status']=='ACCEPTED_ONE_MODULE_THREE_ENDPOINTS_ORIGINAL_PAIR_REUSABLE'
 assert len(c['accepted_imports'])==88 and VALUE not in {x['module'] for x in c['accepted_imports']}
 c['accepted_imports']=sorted(c['accepted_imports']+[value_row],key=lambda x:x['module'])
 assert [x for x in c['accepted_imports'] if x['module']!=VALUE]==old_c['accepted_imports']
 c['targets']=[x for x in c['targets'] if x['module']!=VALUE]
 assert [x['module'] for x in c['targets']]==['P196Research57.BWideFourZero','P196Research70.BWideCFourHistory']
 c['targets'][0].update(source_bytes=5290,source_sha256=ZERO)
 c.update(schema='manager85-c4-remaining-two-consumer-local-v1',accepted_input_count=89,new_module_count=2,endpoint_count=3,current_scope_event=6466,current_scope_authority_sha256=SCOPE)
 c['historical_recovered_queue6385']=c.pop('recovered_queue_route')
 c['priority_route']={'schema':'manager85-c4-after-recovered-two-route-v1','priority_agent_number':85,'priority_native_task_id':'p196-r88-empty-marker-one-joint-and-actual-native-2-2','priority_native_fence':2,'priority_original_scope_event':6139,'priority_order_event':6462,'priority_order_sha256':QUEUE,'queue_order':['p196-r88-empty-marker-one-joint-and-actual-native-2-2',c['native_task_id']]}
 descriptor={'module':VALUE,'handoff_path':'accepted_value/accepted_input_handoff.json','handoff_sha256':VALUE_HANDOFF,'review_path':'accepted_value/independent_terminal_review.json','review_sha256':VALUE_REVIEW,'source_packet_path':'accepted_value/source/P196Research70/BWideCFourResidue.lean','object_packet_path':'accepted_value/object/P196Research70/BWideCFourResidue.olean'}
 c['accepted_value_input']=descriptor
 c['continuation_provenance'].update(preceding_control_publication='beb67ed6b1d2e6bd35f7b7d5886f00dd3b9d885b',terminal_event=6462,already_accepted_module_endpoint_count=[2,4],remaining_module_endpoint_count=[2,3],value_acceptance_event=6466,value_acceptance_handoff_sha256=VALUE_HANDOFF,preceding_grant_reusable=False)
 c['zero_private_repair_provenance']={'original_source_sha256':'831196271cddce48f608a3199e890a8551a802e37ff65e5c23d236e62b27749b','source_sha256':ZERO,'source_review_sha256':'c73346f0fcc16f47ad9feba69bb054d9c21fe35b33653a35e7638a85e38be0a7','source_publication':None,'native_status':'NOT_RUN','source_credit':'researcher57 / authenticated125 phase appendix','repair_credit':'manager85 root'}
 c['source_specification_review'].update(sha256='c73346f0fcc16f47ad9feba69bb054d9c21fe35b33653a35e7638a85e38be0a7',status='PASS_STATIC_PRIVATE_TACTIC_REPAIR_UNCOMPILED')
 staging=Path(tempfile.mkdtemp(prefix='.packet2.preparing.',dir=ROOT));shutil.copytree(BASE/'packet',staging,dirs_exist_ok=True)
 for name in ['sources/P196Research70.BWideCFourResidue.lean.txt','audits/P196Research70.BWideCFourResidue.lean.txt']:(staging/name).unlink()
 assemble_bytes(staging,c,value_row,old_gate,old_c)

def assemble_bytes(staging,c,value_row,old_gate,old_c):
 d=c['accepted_value_input']
 copy_exact(VALUE_ROOT/'accepted_input_handoff.json',staging/d['handoff_path'],VALUE_HANDOFF)
 copy_exact(VALUE_ROOT/'review/independent_terminal_review.json',staging/d['review_path'],VALUE_REVIEW)
 for kind in ['source','object']:
  b=copy_exact(Path(value_row['donor_'+kind+'_path']),staging/d[kind+'_packet_path'],value_row[kind+'_sha256']);assert len(b)==value_row[kind+'_bytes']
 copy_exact(VALUE_ROOT/'original/evidence/P196Research70.BWideCFourResidue/ImportedAudit.lean',staging/'accepted_value/ImportedAudit.lean','bf973b65dddbec6e8d9d70d091d2c9ebc210e8d0dbb9575090006dd2c727b7bc')
 copy_exact(staging/'evidence/source_review.json',staging/'accepted_value/prior_source_review4c97.json','4c97a3d8fdf73d3605ca1d79f1bd601f6e3647816f31404e7067fd3f1fbee412')
 copy_exact(ROOT/'zero_source_review.json',staging/'evidence/source_review.json','c73346f0fcc16f47ad9feba69bb054d9c21fe35b33653a35e7638a85e38be0a7')
 copy_exact(ROOT/'sources/P196Research57.BWideFourZero.lean.txt',staging/'sources/P196Research57.BWideFourZero.lean.txt',ZERO)
 copy_exact(ROOT/'actual_scope6466.json',staging/'evidence/actual_remaining_allocation6466.json',SCOPE)
 copy_exact(ROOT/'actual_queue6462.json',staging/'evidence/actual_queue6462.json',QUEUE)
 handoff=json.loads((staging/'evidence/consumer_handoff.json').read_bytes());zero=handoff['consumers']['zero_phase_proposal']
 zero.update(bytes=5290,sha256=ZERO,path=str(ROOT/'sources/P196Research57.BWideFourZero.lean.txt'))
 handoff['remaining2_scope']={'current_scope_event':6466,'new_modules':[x['module'] for x in c['targets']],'new_endpoint_count':3,'accepted_input_count':89,'accepted_value_handoff_sha256':VALUE_HANDOFF,'zero_private_repair_review_sha256':'c73346f0fcc16f47ad9feba69bb054d9c21fe35b33653a35e7638a85e38be0a7','native_status':'NOT_RUN'}
 hb=enc(handoff);put(staging/'evidence/consumer_handoff.json',hb);c['consumer_handoff_sha256']=sha(hb)
 c['native_scope_sha256']=sha(enc({'targets':c['targets'],'accepted_imports':c['accepted_imports']}))
 new=render(old_gate.decode(),sha(hb));ast.parse(new);put(staging/'gate.py',new.encode())
 old_tree=ast.parse(old_gate.decode());new_tree=ast.parse(new)
 old_run=next(x for x in old_tree.body if isinstance(x,ast.FunctionDef) and x.name=='run');new_run=next(x for x in new_tree.body if isinstance(x,ast.FunctionDef) and x.name=='run')
 run_text=ast.get_source_segment(old_gate.decode(),old_run).replace('accepted_new_module_count=3','accepted_new_module_count=2').replace('audited_endpoint_count=6','audited_endpoint_count=3').replace('project_dependency_input_count=88','project_dependency_input_count=89')
 assert ast.dump(ast.parse(run_text).body[0],include_attributes=False)==ast.dump(new_run,include_attributes=False),'Unexpected native run delta'
 c['files']=[{'path':p.relative_to(staging).as_posix(),'bytes':len(p.read_bytes()),'sha256':sha(p.read_bytes())} for p in sorted(staging.rglob('*')) if p.is_file() and p.name!='input-manifest.json']
 mb=enc(c);put(staging/'input-manifest.json',mb);os.rename(staging,ROOT/'packet')
 write_templates(c,sha(new.encode()),sha(mb))
 patch=''.join(difflib.unified_diff(old_gate.decode().splitlines(True),new.splitlines(True),fromfile='beb67-remaining3/gate.py',tofile='remaining2-8b7b/gate.py'));put(ROOT/'controller_delta.patch',patch.encode())
 report={'schema':'manager85-c4-remaining2-preparation-v1','status':'FROZEN_INACTIVE_AWAITING_CONTROL_REVIEW_AND_ACTUAL_PRIORITY_HANDOFF','controller_sha256':sha(new.encode()),'manifest_sha256':sha(mb),'baseline_controller_sha256':sha(old_gate),'baseline_manifest_sha256':sha(enc(old_c)),
  'current_scope_event':6466,'current_scope_sha256':SCOPE,'priority_order_event':6462,'priority_order_sha256':QUEUE,'closed_packet_files':len(c['files'])+1,'selected_module_count':2,'endpoint_count':3,'accepted_input_count':89,'original88_rows_byte_equal':True,'accepted_value_handoff_sha256':VALUE_HANDOFF,'unchanged_native_stage_runtime_cleanup':True,'native_run_only_count_delta':True,'activation_enabled':False,'native_calls':0,'actual_priority_start':None,'actual_priority_terminal':None,'final_grant':None,'p196_decided':False,'source_review_sha256':'c73346f0fcc16f47ad9feba69bb054d9c21fe35b33653a35e7638a85e38be0a7'}
 put(ROOT/'PREPARATION_STATUS.json',enc(report));print(json.dumps(report,sort_keys=True))

def write_templates(c,controller_sha,manifest_sha):
 a=json.loads((BASE/'authorization.template.json').read_bytes())
 assert a['activation_enabled'] is False
 a.update(schema='manager85-c4-two-consumer-authorization-template-v1',current_scope_event=6466,controller_sha256=controller_sha,reviewed_inactive_manifest_sha256=manifest_sha,native_scope_sha256=c['native_scope_sha256'])
 a.pop('recovered_claim_path',None);a.pop('recovered_claim_sha256',None)
 for name in ['attempt_id','claim_path','claim_sha256','manifest_sha256','independent_review_path','independent_review_sha256','fresh_census_path','fresh_census_sha256','serialized_handoff_path','serialized_handoff_sha256','final_grant_event','final_grant_path','final_grant_sha256']:a[name]=None
 put(ROOT/'authorization.template.json',enc(a))
 claim={'task':{'taskId':c['native_task_id'],'agentNumber':85,'fence':2,'status':None,'updatedAt':None,'expiresAt':None},'status':'TEMPLATE_REPLACE_WITH_CURRENT_PROVIDER_CLAIM'}
 put(ROOT/'native_claim.template.json',enc(claim))
 census={'status':'TEMPLATE_ONLY_NO_LIVE_OBSERVATION','task_id':c['native_task_id'],'fence':2,'native_owner_agent_number':85,'executor_agent_number':85,'native_allocation_event':6027,'current_scope_event':6466,'priority_order_event':6462,'priority_native_task_id':c['priority_route']['priority_native_task_id'],'priority_native_fence':2,'serialized_handoff_sha256':None,'observed_at_unix_seconds':None,'conflicting_native_processes':None,'conflicting_service_allocations':None,'global_process_census_available':False,'owner_status_evidence':None}
 put(ROOT/'fresh_census.template.json',enc(census))
 handoff={'schema':'manager85-c4-priority-recovered2-actual-handoff-v1','status':'AWAITING_ACTUAL_PRIORITY_TERMINAL_AND_ROOT_GRANT','priority_route':c['priority_route'],'current_scope_event':6466,'recipient_native_task_id':c['native_task_id'],'recipient_fence':2,'recipient_agent_number':85,'recipient_allocation_event':6027,'attempt_label':None,'start_event':None,'terminal_event':None,'release_event':None,'cleanup_complete':None,'native_processes_remaining':None,'terminal_state':None}
 put(ROOT/'serialized_handoff.template.json',enc(handoff))
 put(ROOT/'final_grant.template.json',enc({'schema':'manager85-c4-remaining-two-final-grant-v1','status':'TEMPLATE_ONLY_NO_FINAL_GRANT','binding':None,'binding_sha256':None,'event':None}))
 text=f'''# Inactive C4 remaining2/3 with89 accepted inputs

Controller `{controller_sha}`; inactive manifest `{manifest_sha}`. Scope6466 retains the same C4 task, executor85/fence2/original6027. Only repaired zero/phase8b7b (2 endpoints) 和 unchanged historyb6e2 (1 endpoint) are new targets. Original87 inputs, accepted physical155a/a321, 和 accepted value628cab/a192 form exactly89 inputs. No accepted component is a new target.

The source-only zero repair passed24 checks in reviewc73346f0. It changes only the private contradiction tactic; complete public declarations, proof bodies, imports, 和 audit6bb remain unchanged. Native acceptance of the repaired source is pending. Value acceptance comes from the original725-check reviewc6b3fe58 和 handoffa37d, inside an overall failed prior attempt. Original source credit remains57 和70/current125; root85 authored the bounded private proof repairs.

The reviewed9bd/a31/5613 baseline remains unchanged under its original publicationbeb67ed6. Native stage commands, runtime, process cleanup, oneCPU/8GiB per-process limits,1190seconds per-module proof budget, 和5seconds cleanup bound are preserved. Only final counts, exact source/admission pins, 和 the actual6466/6462 authority boundary change. Canonical key/trace remain null.

Queue6462 places the recovered finite R88 2/2 task first 和 this C4 remainder second. Its actual start/terminal/cleanup/release must be supplied in serialized_handoff.template.json before a later exact grant. The original6490 run was reported interrupted by host transport loss with terminal/cleanup UNKNOWN; this packet does not infer success or cleanup. Root owns the recovery outcome 和 exact current handoff. No historical6385 C4-first route or previous grant is reusable.

Activation stays false. In a separate execution copy, only manifest activation_enabled may change totrue; all live claim/census/review/handoff/grant evidence belongs in authorization sidecars. The same original CLI computes ROOT from executing gate.py's grandparent 和 requires a fresh attempts/ATTEMPT_ID/inputs 和 evidence directory. The two native modules receive at most six stages total; old inputs receive no compile or replay. No native action or remote publication occurs in this preparation. P196 remains unresolved.
'''
 put(ROOT/'README.md',text.encode())
if __name__=='__main__':main()
