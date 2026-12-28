from pathlib import Path
import json, hashlib, shutil, os, re, time, difflib, errno
B=Path(__file__).resolve().parent
def read(p): return json.loads(Path(p).read_text())
def fp_bytes(b): return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def fp(p): return fp_bytes(Path(p).read_bytes())
def put(n,x): (B/n).write_text(json.dumps(x,indent=2)+'\n')
S=read(B/'CURRENT_SPEC.json'); O=Path(S['previous_directory']); index=S['index']; P=B/'current_target'
checks=[]
def ck(n,v):
    checks.append({'check':n,'pass':bool(v)}); assert v,n
def copy_exact(src,dst):
    dst=Path(dst);dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists(): assert dst.read_bytes()==Path(src).read_bytes(),str(dst)
    else: shutil.copyfile(src,dst)
def without_comments(s):
    out=[];i=0;depth=0;quoted=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i): depth+=1;i+=2
            elif s.startswith('-/',i): depth-=1;i+=2
            else: out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif quoted:
            out.append(s[i])
            if s[i]=='\\' and i+1<len(s): out.append(s[i+1]);i+=2;continue
            if s[i]=='"':quoted=False
            i+=1
        elif s.startswith('/-',i):depth=1;out.append(' ');i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:
            quoted=s[i]=='"';out.append(s[i]);i+=1
    assert depth==0 and not quoted
    return ''.join(out)

claim=read(B/'CURRENT_CLAIM.json')
ck('live_own_claim',claim['taskId']==S['task_id'] and claim['agentNumber']==S['agent_number'] and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000))
previous=read(O/f'target_{index-1:02d}/RUN.json')
ck('immediate_predecessor_threepass',previous['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(previous['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in previous['stages']))
ck('previous_wrapper_exact',fp(O/'RUN_TARGET_LOCAL.py')==previous['wrapper'])
ck('previous_authority_exact',fp(O/'FIVE_LOCAL_AUTHORITY.json')==previous['authority'])
remote={x['key']:x for x in read(B/'REMOTE_INPUT_BINDINGS.json')}
for key in [S['source_key'],S['audit_key'],S['genuine_key'],S['readback_key']]:
    ck('whole_remote_to_local.'+key,fp(remote[key]['local'])==remote[key]['binding'])
review=read(remote[S['genuine_key']]['local'])
ck('exact_candidate',review['candidate']['commit']==S['candidate'])
ck('original17_14_five',review['original_binders']==17 and review['original_premises']==14 and review['conclusion_implications']==5 and review['additional_public_premises']==0)
ck('review_pass',review['status']=='PASS_UNCOMPILED' and review['entire_parent_source_conclusion_retained'] and review['entire_expanded_parent_literal_conclusion_retained'])
module=review['module']; endpoint=review['endpoint']; source_file=review['source']['file']; audit_file=review['audit']['file']
for role,rel in [('source',source_file),('audit',audit_file)]:
    pin=remote[S[role+'_key']]
    ck('genuine_'+role+'_binding',pin['binding']=={k:v for k,v in review[role].items() if k not in ['file','path']})
    copy_exact(pin['local'],P/rel)
copy_exact(remote[S['genuine_key']]['local'],P/'genuine/INDEPENDENT_SOURCE_REVIEW.json')
copy_exact(remote[S['readback_key']]['local'],P/'genuine/SOURCE_READBACK.json')
source=(P/source_file).read_text();audit=(P/audit_file).read_text()
expected_imports=[previous['module']]+S['extra_imports']
ck('exact_previous_and_checked_suppliers_imports',re.findall(r'^import (.+)$',source,re.M)==expected_imports)
ck('sole_audit_import',re.findall(r'^import (.+)$',audit,re.M)==[module])
ck('no_unproved_code',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',without_comments(source)))
ck('declaration_count',len(re.findall(r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+\w+',source,re.M))==S['expected_declarations'])
ck('public_endpoint',source.count('theorem '+endpoint.split('.')[-1]+'\n')==1)

inherited=['FIVE_SOURCE_ADMISSION.json','FORWARD_REPAIR_ADMISSION.json','REFINED_REPAIR_ADMISSION.json','CHECKED_SCALAR_INPUTS.json','ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json','AUTHOR_SOURCE_BINDINGS.json','PUBLIC_PEER_BINDINGS.json','MIRROR_REPAIR_ADMISSION.json','ROOT_MIRROR_SOURCE_INPUT_REVIEW.json','MIRROR_PEER_REMOTE_BINDINGS.json','ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json','CHECKED_MIRROR_COST_LEDGER.json','ROOT_CHECKED_FIFTEEN_SOURCE_REVIEW.json','CHECKED_FIFTEEN_COST_LEDGER.json']
for n in inherited:copy_exact(O/n,B/n)
for n in ['source','peer','mirror_source','mirror_peer','supplier_evidence']:
    for p in (O/n).rglob('*'):
        if p.is_file():copy_exact(p,B/n/p.relative_to(O/n))
copy_exact(O/'ROOT_CURRENT_TARGET_REVIEW.json',B/'ROOT_PREVIOUS_TARGET_SOURCE_REVIEW.json')
copy_exact(O/'SAME_THEOREM_COST_LEDGER.json',B/'PREVIOUS_TARGET_COST_LEDGER.json')
old_targets=read(O/'EXACT_FIVE_TARGETS.json');targets=json.loads(json.dumps(old_targets));ck('contiguous_original_targets',len(targets['targets'])==index)
genuine={'commit':remote[S['genuine_key']]['ref'],'file':'genuine/INDEPENDENT_SOURCE_REVIEW.json',**remote[S['genuine_key']]['binding']}
target={'label':S['label'],'module':module,'source_file':source_file,'source_bytes':fp(P/source_file)['bytes'],'source_sha256':fp(P/source_file)['sha256'],'audit_file':audit_file,'audit_bytes':fp(P/audit_file)['bytes'],'audit_sha256':fp(P/audit_file)['sha256'],'source_imports':expected_imports,'audit_imports':[module],'endpoints':[endpoint],'audit_print_names':{endpoint:endpoint},'source_print_names':[endpoint.split('.')[-1]]}
origin={'candidate':review['candidate'],'source':fp(P/source_file),'audit':fp(P/audit_file),'genuine_review':genuine}
targets['targets'].append({'target':target,'origin':origin,'whole_saved_original_and_control_equal':True,'current_source_modified':False,'compiled':False})
ck('all_old_target_records_unchanged',targets['targets'][:-1]==old_targets['targets'])
put('EXACT_FIVE_TARGETS.json',targets)
for i in range(index):
    copy_exact(O/f'target_{i:02d}/RUN.json',B/f'target_{i:02d}/RUN.json')
    ck(f'checked_predecessor{i}',read(B/f'target_{i:02d}/RUN.json')['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT')
inputs=dict(previous['input_objects']);inputs[previous['module'].replace('.','/')+'.olean']=previous['object']
extras=read(B/S['extra_objects_file']);ck('checked_extra_registry',extras['status']=='PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE' and extras['failed']==0 and extras['native_reruns']==0)
for rel,record in extras['objects'].items():
    ck('extra_object.'+rel,fp(record['path'])==record['binding'])
    if rel in inputs:ck('same_inherited_extra.'+rel,all(record['binding'][k]==v for k,v in inputs[rel].items()))
    else:inputs[rel]=record['binding']
ck('exact_input_count',len(inputs)==S['expected_inputs']);(B/'objects').mkdir(exist_ok=True)
materializations=[]
for rel,pin in inputs.items():
    old=O/'objects'/rel
    if not old.exists():old=Path(extras['objects'][rel]['path'])
    actual=fp(old);ck('input.'+rel,all(actual[k]==v for k,v in pin.items()))
    new=B/'objects'/rel;new.parent.mkdir(parents=True,exist_ok=True)
    if not new.exists():
        try:os.link(old,new)
        except OSError as error:
            if error.errno!=errno.EXDEV:raise
            shutil.copyfile(old,new)
    linked=os.stat(old).st_ino==os.stat(new).st_ino and os.stat(old).st_dev==os.stat(new).st_dev
    ck('exact_materialization.'+rel,fp(new)==actual)
    materializations.append({'relative':rel,'source':str(old),'destination':str(new),'method':'HARDLINK' if linked else 'EXACT_COPY','source_device':os.stat(old).st_dev,'destination_device':os.stat(new).st_dev,'binding':actual})
copy_exact(P/source_file,B/'CURRENT_TARGET_SOURCE.lean.txt');copy_exact(P/audit_file,B/'CURRENT_TARGET_AUDIT.lean.txt');copy_exact(P/genuine['file'],B/'CURRENT_TARGET_GENUINE_REVIEW.json')
put('ROOT_CURRENT_TARGET_REVIEW.json',{'schema':1,'status':S['current_status'],'candidate':origin['candidate'],'source_file':source_file,'source':origin['source'],'audit_file':audit_file,'audit':origin['audit'],'original_genuine_review':genuine,'genuine_readback':remote[S['readback_key']],'original17_14_five_retained':True,'source_changed':False,'source_declarations':S['expected_declarations'],'new_checked_dependency':previous['object'],'checked_extra_inputs':fp(B/S['extra_objects_file']),'dependency_public_type_unchanged':True,'checks':checks,'count':len(checks),'failed':0,'native_processes':0,'P196':'UNDECIDED'})
put('SAME_THEOREM_COST_LEDGER.json',{'schema':1,'status':'FIRST_OWNED_FULL_ORIGINAL_SUCCESSOR_ATTEMPT','theorem_module':module,'candidate':S['candidate'],'prior_attempts':0,'prior_recorded_wall_seconds':'0','total_wall_ceiling_seconds':'1200','remaining_recorded_wall_seconds':'1200','stage_shutdown_reserve_seconds':'2','all_new_compile_replay_audit_stages_share_remaining':True,'owned_pipeline_evidence':'The existing exact original source and genuine review were source-only; original consumer has not run in this owned chain. Accepted isolated components are not treated as a full consumer acceptance.','predecessor_costs_reused_not_erased':{'Refined_ledger':'811042980e9bbe682fa00179eb82b94060d754bd','Mirror_result':'c408b3559ff20c84d199e9bb036a19c82b383ed7','Fifteen_result':'ceeef6e21239a9fd664a5c2d5c1931948390d799','immediate_result':S['previous_publication'],'immediate_same_theorem_wall_seconds':previous['same_theorem_cumulative_recorded_wall_seconds']},'new_same_theorem_budget_reset':False,'distinct_public_theorem_from_predecessors':True,'accepted_predecessor_reruns':0})
put('PREDECESSOR_REUSE.json',{'status':'EXACT_CHECKED_OBJECTS_MATERIALIZED','materializations':materializations,'hardlinks':sum(x['method']=='HARDLINK' for x in materializations),'exact_copies':sum(x['method']=='EXACT_COPY' for x in materializations),'input_count':len(inputs),'input_bindings':inputs,'immediate_result':S['previous_publication'],'immediate_report':fp(B/f'target_{index-1:02d}/RUN.json'),'accepted_dependency_rebuilds':0,'prior_native_stages_rerun':0})

original=(O/'RUN_TARGET_LOCAL.py').read_text();wrapper=original;changes=[]
def change(label,old,new):
    global wrapper
    assert wrapper.count(old)==1,(label,wrapper.count(old));wrapper=wrapper.replace(old,new);changes.append({'label':label,'old':old,'new':new})
old_p=re.search(r'^P=.+$',wrapper,re.M).group()
if old_p != "P=B/'current_target'":change('current_immutable_source_custody',old_p,"P=B/'current_target'")
if 'assert 0<=index<5' in wrapper:change('manifest_bound_target_range','assert 0<=index<5','assert 0<=index<len(targets)')
else:assert 'assert 0<=index<len(targets)' in wrapper
change('next_original_index',f'assert index=={index-1}\n',f'assert index=={index}\n')
prior_status=read(O/'ROOT_CURRENT_TARGET_REVIEW.json')['status'];change('current_target_binding',prior_status,S['current_status'])
anchor="checked_fifteen=read(B/'ROOT_CHECKED_FIFTEEN_SOURCE_REVIEW.json')"
immediate="assert authority['checked_immediate_report']==fp(B/f'target_{index-1:02d}/RUN.json')\nassert authority['checked_immediate_source_review']==fp(B/'ROOT_PREVIOUS_TARGET_SOURCE_REVIEW.json')\n"
if immediate not in wrapper:change('exact_immediate_predecessor',anchor,immediate+anchor)
else:assert wrapper.count(immediate)==1
old_agent=read(O/'FIVE_LOCAL_AUTHORITY.json')['agent']
if old_agent != claim['agentNumber']:change('future_successor_identity',f"claim['agentNumber']=={old_agent}",f"claim['agentNumber']=={claim['agentNumber']}")
extra_anchor="if index==0:\n objects.mkdir(exist_ok=False)"
extra_block="extras=read(B/'EXTRA_CHECKED_OBJECTS.json')\nassert authority['extra_checked_objects']==fp(B/'EXTRA_CHECKED_OBJECTS.json')\nassert extras['status']=='PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE' and extras['failed']==0 and extras['native_reruns']==0\nfor relative,checked in extras['objects'].items():\n assert relative==checked['module'].replace('.','/')+'.olean' and relative not in accepted\n assert fp(checked['path'])==checked['binding']\n accepted[relative]=checked['binding']\n"
if extra_block not in wrapper:change('checked_standalone_supplier_inputs',extra_anchor,extra_block+extra_anchor)
else:assert wrapper.count(extra_block)==1
if "'checked_standalone_supplier_objects':" not in wrapper:change('checked_standalone_supplier_count',"'checked_scalar_dependencies':3,'total_input_objects'","'checked_scalar_dependencies':3,'checked_standalone_supplier_objects':len(extras['objects']),'total_input_objects'")
inverse=wrapper
for c in reversed(changes):
    assert inverse.count(c['new'])==1,c['label'];inverse=inverse.replace(c['new'],c['old'])
assert inverse==original;compile(wrapper,'RUN_TARGET_LOCAL.py','exec');(B/'RUN_TARGET_LOCAL.py').write_text(wrapper)
(B/'WRAPPER_EXACT_DIFF.patch').write_text(''.join(difflib.unified_diff(original.splitlines(True),wrapper.splitlines(True),fromfile='checked_previous/RUN_TARGET_LOCAL.py',tofile='original_successor/RUN_TARGET_LOCAL.py')))
put('WRAPPER_CHANGE_REVIEW.json',{'status':'PASS_EXACT_INVERSE_AND_SYNTAX_ONLY','old':fp_bytes(original.encode()),'new':fp(B/'RUN_TARGET_LOCAL.py'),'changes':changes,'exact_inverse':True,'native_processes':0,'Lean_flags_and_binaries_unchanged':True,'shared_cumulative_wall_ceiling_preserved':True,'separate_new_lifecycle_and_child_cpu_measurements':True,'historical_unknowns_unchanged':True,'future_cpu_preference':1,'preference_only_if_allowed':True,'accepted_or_running_executions_changed':False})
authority=read(O/'FIVE_LOCAL_AUTHORITY.json')
authority.update({'agent':claim['agentNumber'],'task_id':claim['taskId'],'fence':claim['fence'],'authorized_indices':[index],'selected_candidate':S['candidate'],'selected_genuine_review':genuine,'targets':fp(B/'EXACT_FIVE_TARGETS.json'),'checked_immediate_source_review':fp(B/'ROOT_PREVIOUS_TARGET_SOURCE_REVIEW.json'),'checked_immediate_report':fp(B/f'target_{index-1:02d}/RUN.json'),'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'predecessor_reuse':fp(B/'PREDECESSOR_REUSE.json'),'current_target_review':fp(B/'ROOT_CURRENT_TARGET_REVIEW.json'),'same_theorem_cost_ledger':fp(B/'SAME_THEOREM_COST_LEDGER.json'),'prior_same_theorem_attempts':0,'extra_checked_objects':fp(B/S['extra_objects_file']),'checked_standalone_supplier_count':len(extras['objects']),'new_lifecycle_cpu_metrics':True,'scope':f'First owned original {S["label"]} index{index}; full17/14/five and exact source/expanded audit/genuine review retained;{len(inputs)} checked inputs. Shared1200s all-stage ceiling, CPU1 if allowed, exactly one CPU.','authorization_basis':'Existing user-authorized research, current precise own claim, original completed genuine source review reused, and exact accepted predecessor. Distinct original theorem; no accepted predecessor stage rerun.','native_processes_so_far':0})
assert not (B/f'target_{index:02d}').exists() and not (B/'FIVE_LOCAL_AUTHORITY.json').exists()
assert read(B/'PREVIOUS_TARGET_COST_LEDGER.json')==previous['same_theorem_cost_ledger']
put('FIVE_LOCAL_AUTHORITY.json',authority)
put('PREPARATION_STATUS.json',{'status':'PASS_COMPLETE_PRELAUNCH','index':index,'source_input_checks':len(checks),'inputs':len(inputs),'wrapper_exact_changes':len(changes),'new_native_processes':0,'P196':'UNDECIDED'})
manifest={str(p.relative_to(B)):fp(p) for p in sorted(B.rglob('*')) if p.is_file() and B/'objects' not in p.parents and p.name!='PRELAUNCH_MANIFEST.json'}
put('PRELAUNCH_MANIFEST.json',manifest)
print(json.dumps({'status':'PASS_COMPLETE_PRELAUNCH','files':len(manifest),'inputs':len(inputs),'checks':len(checks),'source':fp(B/'CURRENT_TARGET_SOURCE.lean.txt'),'audit':fp(B/'CURRENT_TARGET_AUDIT.lean.txt'),'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'authority':fp(B/'FIVE_LOCAL_AUTHORITY.json'),'new_native_processes':0}))
