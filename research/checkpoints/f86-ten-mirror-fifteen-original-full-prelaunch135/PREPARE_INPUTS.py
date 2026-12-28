from pathlib import Path
import json,hashlib,shutil,os,re
B=Path(__file__).resolve().parent;O=Path('/workspace/scratch/root64-ten-mirror-zero-normalization-full133');P=Path('/workspace/scratch/cap-middle-scalar-r98-gate-0001/packet')
def read(p):return json.loads(Path(p).read_text())
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,x):(B/n).write_text(json.dumps(x,indent=2)+'\n')
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
mirror=read(O/'target_02/RUN.json');ck('mirror_threepass',mirror['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(mirror['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in mirror['stages']))
for n in ['EXACT_FIVE_TARGETS.json','FIVE_SOURCE_ADMISSION.json','FORWARD_REPAIR_ADMISSION.json','REFINED_REPAIR_ADMISSION.json','CHECKED_SCALAR_INPUTS.json','ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json','AUTHOR_SOURCE_BINDINGS.json','PUBLIC_PEER_BINDINGS.json','MIRROR_REPAIR_ADMISSION.json','ROOT_MIRROR_SOURCE_INPUT_REVIEW.json','MIRROR_PEER_REMOTE_BINDINGS.json']:
 shutil.copyfile(O/n,B/n)
for n in ['source','peer','mirror_source','mirror_peer']:shutil.copytree(O/n,B/n)
shutil.copyfile(O/'ROOT_CURRENT_TARGET_REVIEW.json',B/'ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json')
shutil.copyfile(O/'SAME_THEOREM_COST_LEDGER.json',B/'CHECKED_MIRROR_COST_LEDGER.json')
for i in [0,1,2]:
 (B/f'target_{i:02d}').mkdir(exist_ok=False);shutil.copyfile(O/f'target_{i:02d}/RUN.json',B/f'target_{i:02d}/RUN.json')
 r=read(B/f'target_{i:02d}/RUN.json');ck(f'predecessor{i}_threepass',r['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT')
inputs=dict(mirror['input_objects']);inputs[mirror['module'].replace('.','/')+'.olean']=mirror['object'];ck('70_inputs',len(inputs)==70)
(B/'objects').mkdir(exist_ok=False)
for rel,pin in inputs.items():
 src=O/'objects'/rel;actual=fp(src);ck('input.'+rel,all(actual[k]==v for k,v in pin.items()))
 dst=B/'objects'/rel;dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst)
 ck('hardlink.'+rel,os.stat(src).st_ino==os.stat(dst).st_ino and os.stat(src).st_dev==os.stat(dst).st_dev)
item=read(B/'EXACT_FIVE_TARGETS.json')['targets'][3];t=item['target'];o=item['origin'];review=read(P/o['genuine_review']['file'])
ck('original_candidate',o['candidate']['commit']=='822a0f972651c8160dda7b38548804953caaa597')
for kind,path in [('source',t['source_file']),('audit',t['audit_file'])]:ck('original_'+kind,fp(P/path)=={k:v for k,v in o[kind].items() if k!='file'})
ck('original_genuine',all(fp(P/o['genuine_review']['file'])[k]==o['genuine_review'][k] for k in ['bytes','sha256','git_blob_sha1']))
ck('original17_14_five',review['candidate']==o['candidate'] and review['original_binders']==17 and review['original_premises']==14 and review['conclusion_implications']==5 and review['additional_public_premises']==0)
src=(P/t['source_file']).read_text();aud=(P/t['audit_file']).read_text()
ck('source_import',re.findall(r'^import (.+)$',src,re.M)==[mirror['module']]);ck('audit_import',re.findall(r'^import (.+)$',aud,re.M)==[t['module']])
ck('no_unproved_code',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',src));ck('13_declarations',len(re.findall(r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+\w+',src,re.M))==13)
shutil.copyfile(P/t['source_file'],B/'CURRENT_TARGET_SOURCE.lean.txt');shutil.copyfile(P/t['audit_file'],B/'CURRENT_TARGET_AUDIT.lean.txt');shutil.copyfile(P/o['genuine_review']['file'],B/'CURRENT_TARGET_GENUINE_REVIEW.json')
put('ROOT_CURRENT_TARGET_REVIEW.json',{'schema':1,'status':'PASS_UNMODIFIED_FIFTEEN_AND70_INPUTS','candidate':o['candidate'],'source_file':t['source_file'],'source':fp(P/t['source_file']),'audit_file':t['audit_file'],'audit':fp(P/t['audit_file']),'original_genuine_review':o['genuine_review'],'original17_14_five_retained':True,'source_changed':False,'source_declarations':13,'new_checked_dependency':mirror['object'],'dependency_public_type_unchanged':True,'checks':checks,'count':len(checks),'failed':0,'native_processes':0,'P196':'UNDECIDED'})
put('SAME_THEOREM_COST_LEDGER.json',{'schema':1,'status':'FIRST_OWNED_FULL_FIFTEEN_ATTEMPT','theorem_module':t['module'],'candidate':o['candidate']['commit'],'prior_attempts':0,'prior_recorded_wall_seconds':'0','total_wall_ceiling_seconds':'1200','remaining_recorded_wall_seconds':'1200','stage_shutdown_reserve_seconds':'2','all_new_compile_replay_audit_stages_share_remaining':True,'owned_pipeline_evidence':'Original index3 was unstarted while Refined and TenMirror were blocked; original source/genuine review remain source-only. Current owned target directory does not exist.','predecessor_costs_reused_not_erased':{'Refined_ledger':'811042980e9bbe682fa00179eb82b94060d754bd','Mirror_result':'c408b3559ff20c84d199e9bb036a19c82b383ed7','Mirror_same_theorem_wall_seconds':mirror['same_theorem_cumulative_recorded_wall_seconds']},'new_same_theorem_budget_reset':False,'distinct_public_theorem_from_predecessors':True,'accepted_predecessor_reruns':0})
put('PREDECESSOR_REUSE.json',{'status':'EXACT70_CHECKED_OBJECTS_HARDLINKED','input_count':70,'input_bindings':inputs,'checked_mirror_result':'c408b3559ff20c84d199e9bb036a19c82b383ed7','checked_mirror_report':fp(B/'target_02/RUN.json'),'checked_refined_report':fp(B/'target_01/RUN.json'),'checked_forward_report':fp(B/'target_00/RUN.json'),'accepted_dependency_rebuilds':0,'prior_native_stages_rerun':0})
put('PREPARATION_STATUS.json',{'status':'INPUTS_READY_WRAPPER_AND_AUTHORITY_PENDING','index':3,'checks':len(checks),'inputs':70,'new_native_processes':0})
print(json.dumps({'status':'INPUTS_READY_WRAPPER_AND_AUTHORITY_PENDING','checks':len(checks),'inputs':70,'source':fp(B/'CURRENT_TARGET_SOURCE.lean.txt'),'audit':fp(B/'CURRENT_TARGET_AUDIT.lean.txt'),'new_native_processes':0}))
