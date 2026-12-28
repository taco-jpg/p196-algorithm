from pathlib import Path
import json, hashlib, shutil, os, re, time, difflib
B=Path(__file__).resolve().parent
O=Path('/workspace/scratch/root64-ten-mirror-fifteen-full135')
P=Path('/workspace/scratch/cap-middle-scalar-r98-gate-0001/packet')
def read(p): return json.loads(Path(p).read_text())
def fp_bytes(b): return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def fp(p): return fp_bytes(Path(p).read_bytes())
def put(n,x): (B/n).write_text(json.dumps(x,indent=2)+'\n')
checks=[]
def ck(n,v):
    checks.append({'check':n,'pass':bool(v)}); assert v,n

claim=read(B/'CURRENT_CLAIM.json')
ck('live_own_claim',claim['taskId']=='p196-r64-ten-seventeen-column24-after-checked-fifteen-full137' and claim['agentNumber']==64 and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000))
previous=read(O/'target_03/RUN.json')
ck('fifteen_threepass',previous['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(previous['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in previous['stages']))
ck('checked_fifteen_wrapper',fp(O/'RUN_TARGET_LOCAL.py')==previous['wrapper'])
ck('checked_fifteen_authority',fp(O/'FIVE_LOCAL_AUTHORITY.json')==previous['authority'])
for n in ['EXACT_FIVE_TARGETS.json','FIVE_SOURCE_ADMISSION.json','FORWARD_REPAIR_ADMISSION.json','REFINED_REPAIR_ADMISSION.json','CHECKED_SCALAR_INPUTS.json','ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json','AUTHOR_SOURCE_BINDINGS.json','PUBLIC_PEER_BINDINGS.json','MIRROR_REPAIR_ADMISSION.json','ROOT_MIRROR_SOURCE_INPUT_REVIEW.json','MIRROR_PEER_REMOTE_BINDINGS.json','ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json','CHECKED_MIRROR_COST_LEDGER.json']:
    shutil.copyfile(O/n,B/n)
for n in ['source','peer','mirror_source','mirror_peer']: shutil.copytree(O/n,B/n,dirs_exist_ok=True)
shutil.copyfile(O/'ROOT_CURRENT_TARGET_REVIEW.json',B/'ROOT_CHECKED_FIFTEEN_SOURCE_REVIEW.json')
shutil.copyfile(O/'SAME_THEOREM_COST_LEDGER.json',B/'CHECKED_FIFTEEN_COST_LEDGER.json')
for i in range(4):
    (B/f'target_{i:02d}').mkdir(exist_ok=True)
    shutil.copyfile(O/f'target_{i:02d}/RUN.json',B/f'target_{i:02d}/RUN.json')
    ck(f'predecessor{i}_threepass',read(B/f'target_{i:02d}/RUN.json')['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT')
inputs=dict(previous['input_objects']); inputs[previous['module'].replace('.','/')+'.olean']=previous['object']
ck('71_inputs',len(inputs)==71); (B/'objects').mkdir(exist_ok=True)
for rel,pin in inputs.items():
    src=O/'objects'/rel; actual=fp(src); ck('input.'+rel,all(actual[k]==v for k,v in pin.items()))
    dst=B/'objects'/rel; dst.parent.mkdir(parents=True,exist_ok=True)
    if not dst.exists(): os.link(src,dst)
    ck('hardlink.'+rel,os.stat(src).st_ino==os.stat(dst).st_ino and os.stat(src).st_dev==os.stat(dst).st_dev)
item=read(B/'EXACT_FIVE_TARGETS.json')['targets'][4]; t=item['target']; origin=item['origin']; review=read(P/origin['genuine_review']['file'])
ck('original_candidate',origin['candidate']['commit']=='158ed1f08e025f55e781acc779c0fa05ab2b0dea')
for kind,path in [('source',t['source_file']),('audit',t['audit_file'])]:
    ck('original_'+kind,fp(P/path)=={k:v for k,v in origin[kind].items() if k!='file'})
ck('original_genuine',all(fp(P/origin['genuine_review']['file'])[k]==origin['genuine_review'][k] for k in ['bytes','sha256','git_blob_sha1']))
ck('original17_14_five',review['candidate']==origin['candidate'] and review['original_binders']==17 and review['original_premises']==14 and review['conclusion_implications']==5 and review['additional_public_premises']==0)
src=(P/t['source_file']).read_text(); aud=(P/t['audit_file']).read_text()
ck('source_import',re.findall(r'^import (.+)$',src,re.M)==[previous['module']])
ck('audit_import',re.findall(r'^import (.+)$',aud,re.M)==[t['module']])
header_start=src.index('/-!\n'); header_end=src.index('-/',header_start)+2
ck('closed_single_documentation_header',src[header_start:header_end].count('/-')==1 and src[header_start:header_end].count('-/')==1)
code_for_scan=src[:header_start]+src[header_end:]
ck('no_unproved_code',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',code_for_scan))
ck('32_declarations',len(re.findall(r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+\w+',src,re.M))==32)
for source,dest in [(P/t['source_file'],'CURRENT_TARGET_SOURCE.lean.txt'),(P/t['audit_file'],'CURRENT_TARGET_AUDIT.lean.txt'),(P/origin['genuine_review']['file'],'CURRENT_TARGET_GENUINE_REVIEW.json')]: shutil.copyfile(source,B/dest)
put('ROOT_CURRENT_TARGET_REVIEW.json',{'schema':1,'status':'PASS_UNMODIFIED_COLUMN24_AND71_INPUTS','candidate':origin['candidate'],'source_file':t['source_file'],'source':fp(P/t['source_file']),'audit_file':t['audit_file'],'audit':fp(P/t['audit_file']),'original_genuine_review':origin['genuine_review'],'original17_14_five_retained':True,'source_changed':False,'source_declarations':32,'new_checked_dependency':previous['object'],'dependency_public_type_unchanged':True,'checks':checks,'count':len(checks),'failed':0,'native_processes':0,'P196':'UNDECIDED'})
put('SAME_THEOREM_COST_LEDGER.json',{'schema':1,'status':'FIRST_OWNED_FULL_COLUMN24_ATTEMPT','theorem_module':t['module'],'candidate':origin['candidate']['commit'],'prior_attempts':0,'prior_recorded_wall_seconds':'0','total_wall_ceiling_seconds':'1200','remaining_recorded_wall_seconds':'1200','stage_shutdown_reserve_seconds':'2','all_new_compile_replay_audit_stages_share_remaining':True,'owned_pipeline_evidence':'Original index4 remained unstarted behind original Fifteen; the target source and genuine review were source-only. No target04 directory exists.','predecessor_costs_reused_not_erased':{'Refined_ledger':'811042980e9bbe682fa00179eb82b94060d754bd','Mirror_result':'c408b3559ff20c84d199e9bb036a19c82b383ed7','Fifteen_result':'ceeef6e21239a9fd664a5c2d5c1931948390d799','Fifteen_same_theorem_wall_seconds':previous['same_theorem_cumulative_recorded_wall_seconds']},'new_same_theorem_budget_reset':False,'distinct_public_theorem_from_predecessors':True,'accepted_predecessor_reruns':0})
put('PREDECESSOR_REUSE.json',{'status':'EXACT71_CHECKED_OBJECTS_HARDLINKED','input_count':71,'input_bindings':inputs,'checked_fifteen_result':'ceeef6e21239a9fd664a5c2d5c1931948390d799','checked_fifteen_report':fp(B/'target_03/RUN.json'),'checked_mirror_report':fp(B/'target_02/RUN.json'),'checked_refined_report':fp(B/'target_01/RUN.json'),'checked_forward_report':fp(B/'target_00/RUN.json'),'accepted_dependency_rebuilds':0,'prior_native_stages_rerun':0})

original=(O/'RUN_TARGET_LOCAL.py').read_text(); wrapper=original; changes=[]
def change(label,old,new):
    global wrapper
    assert wrapper.count(old)==1,(label,wrapper.count(old))
    wrapper=wrapper.replace(old,new); changes.append({'label':label,'old':old,'new':new})
change('original_next_index','assert index==3\n','assert index==4\n')
change('current_target_binding','PASS_UNMODIFIED_FIFTEEN_AND70_INPUTS','PASS_UNMODIFIED_COLUMN24_AND71_INPUTS')
change('checked_fifteen_join',"checked_mirror=read(B/'ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json')", "checked_fifteen=read(B/'ROOT_CHECKED_FIFTEEN_SOURCE_REVIEW.json')\nassert authority['checked_fifteen_source_review']==fp(B/'ROOT_CHECKED_FIFTEEN_SOURCE_REVIEW.json')\nassert authority['checked_fifteen_report']==fp(B/'target_03/RUN.json')\nassert checked_fifteen['status']=='PASS_UNMODIFIED_FIFTEEN_AND70_INPUTS' and checked_fifteen['failed']==0\nchecked_mirror=read(B/'ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json')")
change('disjoint_allowed_single_cpu',";cpu=min(os.sched_getaffinity(0))", ";allowed_cpus=sorted(os.sched_getaffinity(0));cpu=1 if 1 in allowed_cpus else min(allowed_cpus)")
change('record_actual_cpu_selection',"report['timing_definitions']=", "report['cpu_selection']={'allowed_before_pin':allowed_cpus,'preferred':1,'selected':cpu,'exactly_one':True}\nreport['timing_definitions']=")
inverse=wrapper
for c in reversed(changes):
    assert inverse.count(c['new'])==1,c['label']; inverse=inverse.replace(c['new'],c['old'])
assert inverse==original
compile(wrapper,'RUN_TARGET_LOCAL.py','exec'); (B/'RUN_TARGET_LOCAL.py').write_text(wrapper)
(B/'WRAPPER_EXACT_DIFF.patch').write_text(''.join(difflib.unified_diff(original.splitlines(True),wrapper.splitlines(True),fromfile='checked135/RUN_TARGET_LOCAL.py',tofile='original137/RUN_TARGET_LOCAL.py')))
put('WRAPPER_CHANGE_REVIEW.json',{'status':'PASS_EXACT_INVERSE_AND_SYNTAX_ONLY','old':fp_bytes(original.encode()),'new':fp(B/'RUN_TARGET_LOCAL.py'),'changes':changes,'exact_inverse':True,'native_processes':0,'Lean_flags_and_binaries_unchanged':True,'shared_cumulative_wall_ceiling_preserved':True,'separate_new_lifecycle_and_child_cpu_measurements':True,'historical_unknowns_unchanged':True,'future_cpu_preference':1,'preference_only_if_allowed':True,'accepted_or_running_executions_changed':False})
authority=read(O/'FIVE_LOCAL_AUTHORITY.json')
authority.update({'task_id':claim['taskId'],'fence':claim['fence'],'authorized_indices':[4],'selected_candidate':origin['candidate']['commit'],'selected_genuine_review':origin['genuine_review'],'checked_fifteen_source_review':fp(B/'ROOT_CHECKED_FIFTEEN_SOURCE_REVIEW.json'),'checked_fifteen_report':fp(B/'target_03/RUN.json'),'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'predecessor_reuse':fp(B/'PREDECESSOR_REUSE.json'),'current_target_review':fp(B/'ROOT_CURRENT_TARGET_REVIEW.json'),'same_theorem_cost_ledger':fp(B/'SAME_THEOREM_COST_LEDGER.json'),'prior_same_theorem_attempts':0,'new_lifecycle_cpu_metrics':True,'scope':'First owned full original Column24 index4. Original17/14/five and full source/audit/genuine review unchanged;71 exact checked dependencies. Shared1200s total for all three stages, CPU1 if allowed, exactly one CPU.','authorization_basis':'Existing user-authorized research, actual precise own claim, original genuine source review and exact already checked Fifteen predecessor. Distinct original theorem with measured shared cumulative ceiling.','native_processes_so_far':0})
assert not (B/'target_04').exists() and not (B/'FIVE_LOCAL_AUTHORITY.json').exists()
assert read(B/'CHECKED_FIFTEEN_COST_LEDGER.json')==previous['same_theorem_cost_ledger']
put('FIVE_LOCAL_AUTHORITY.json',authority)
put('PREPARATION_STATUS.json',{'status':'PASS_COMPLETE_PRELAUNCH','index':4,'source_input_checks':len(checks),'inputs':71,'wrapper_exact_changes':len(changes),'new_native_processes':0,'P196':'UNDECIDED'})
manifest={str(p.relative_to(B)):fp(p) for p in sorted(B.rglob('*')) if p.is_file() and B/'objects' not in p.parents and p.name!='PRELAUNCH_MANIFEST.json'}
put('PRELAUNCH_MANIFEST.json',manifest)
print(json.dumps({'status':'PASS_COMPLETE_PRELAUNCH','files':len(manifest),'inputs':71,'checks':len(checks),'source':fp(B/'CURRENT_TARGET_SOURCE.lean.txt'),'audit':fp(B/'CURRENT_TARGET_AUDIT.lean.txt'),'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'authority':fp(B/'FIVE_LOCAL_AUTHORITY.json'),'new_native_processes':0}))
