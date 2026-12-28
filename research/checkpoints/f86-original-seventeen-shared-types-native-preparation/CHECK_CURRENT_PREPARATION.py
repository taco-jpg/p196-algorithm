from pathlib import Path
import ast,copy,difflib,hashlib,json
root=Path(__file__).resolve().parent
def text(p):return (root/p).read_text()
def js(p):return json.loads(text(p))
def pin_bytes(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin_text(t):return pin_bytes(t.encode())
def save(name,obj):(root/name).write_text(json.dumps(obj,indent=2)+'\n')
records=[]
def check(name,passed,detail=None):records.append({'name':name,'passed':bool(passed),'detail':detail})
baseline=text('reference/BASELINE_VERIFY_SIX_STAGES.py');current=text('verify_six_stages.py')
oldlines=baseline.splitlines(keepends=True);newlines=current.splitlines(keepends=True);hunks=[]
for tag,i,j,a,b in difflib.SequenceMatcher(None,oldlines,newlines,autojunk=False).get_opcodes():
    if tag!='equal':hunks.append({'tag':tag,'old_start':i,'old_end':j,'new_start':a,'new_end':b,'before':oldlines[i:j],'after':newlines[a:b]})
forward=oldlines[:]
for h in reversed(hunks):
    assert forward[h['old_start']:h['old_end']]==h['before']
    forward[h['old_start']:h['old_end']]=h['after']
inverse=newlines[:]
for h in reversed(hunks):
    assert inverse[h['new_start']:h['new_end']]==h['after']
    inverse[h['new_start']:h['new_end']]=h['before']
check('runner_full_forward_inverse',''.join(forward)==current and ''.join(inverse)==baseline,{'hunks':len(hunks),'baseline':pin_text(baseline),'current':pin_text(current)})
tree=ast.parse(current);oldtree=ast.parse(baseline)
def fn(t,tr,name):
    n=next(n for n in ast.walk(tr) if isinstance(n,ast.FunctionDef) and n.name==name)
    return ast.get_source_segment(t,n)
for name in ['axiom_reports','setup']:
    check('unchanged_accepted_function:'+name,fn(current,tree,name)==fn(baseline,oldtree,name),pin_text(fn(current,tree,name)))
start=baseline.index('core_names=');end=baseline.index('\ncurrent_charge=Decimal(0)',start);stage_body=baseline[start:end]
check('same_six_commands_and_queries',stage_body in current,pin_text(stage_body))
calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call)]
popen=[n for n in calls if isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='subprocess' and n.func.attr=='Popen']
check('one_native_creation_callsite',len(popen)==1,{'count':len(popen)})
check('no_dynamic_controller_eval',not any(isinstance(n.func,ast.Name) and n.func.id in ['exec','eval'] for n in calls),{'AST_only':True})
save('RUNNER_DELTA.json',{'schema':1,'baseline':pin_text(baseline),'current':pin_text(current),'hunks':hunks,'forward_exact':True,'inverse_exact':True,'native_execution':False})

guards={
'current_fence2':"authority['fence']==2",
'task_fence2':"authority['task']['fence']==2",
'disabled_first_gate':"assert authority['native_enabled'] is True",
'current_source_root_join':"inputs['source_root']==authority['source_root']==publication['source_root']==SOURCE_ROOT",
'current_readback_root_join':"inputs['source_readback_root']==authority['source_readback_root']==publication['source_readback_root']==SOURCE_READBACK_ROOT",
'row_candidate_path_join':"x['candidate_path']==expected['candidate_path']",
'whole_saved_source_readback_join':"source_readback['candidate']['root']==SOURCE_ROOT",
'current_review_gate':"authority['review']['complete_current_source_and_controls'] is True",
'actual_audit_selection_gate':"authority['audit_selection']['selected'] is True",
'audit_selected_pins':"authority['audit_selection']['files']=={k:inputs['sources'][k]['binding'] for k in ['witness_literal_bridge','audit']}",
'prior_exact_cost':"prior==Decimal('792.242640543997596')",
'remaining_exact_cost':"Decimal('407.757359456002404')",
'streamed_shared_budget_guard':'if enforce_budget:budget_guard()',
'first_failure_stop':"if code!=0 or timed_out:",
'bounded_group_cleanup':'process.wait(timeout=2)',
'whole_replay_log':"assert log.read_bytes()==b''",
'durable_inflight':"report['inflight']=active;save()",
'signal_cleanup':"signal.signal(signal.SIGTERM,terminate_signal)",
'partial_exception_charge':"partial['wrapper_exception']=True",
'actual_cpu_deltas':"'child_cpu_delta'",
'preflight_and_between_stage_charge':"current_charge=elapsed()",
'launch_in_wall_cap':"deadline=launch_start['monotonic_ns']+int(wall*Decimal(1000000000))",
'no_target_reexecution':"assert not (objects/(name.replace('.','/')+'.olean')).exists()",
'acyclic_preparation_binding':"authority['approved_preparation_commit']==publication['approved_preparation_commit']",
'prior_review_identity':"authority['review']['commit']!=publication['commit']",
'actual_consumed_commit':"'prelaunch_commit':publication['commit']"
}
for label,needle in guards.items():check('control_guard:'+label,needle in current,needle)
check('no_current_fence1_or_e252_selector',"authority['fence']==1" not in current and "'e252c346652c4aba23de979da54ba6b0e04a3c6e'" not in current)
amend=js('RUNNER_PRELAUNCH_REFERENCE_DELTA.json');r=current
for op in reversed(amend['operations']):
    assert r.count(op['now'])==1;r=r.replace(op['now'],op['old'])
check('three_group_self_reference_inverse',r==text('history/REJECTED_PRELAUNCH_SELF_REFERENCE.py.txt') and len(amend['operations'])==3,amend['prior'])
constants={}
for n in tree.body:
    if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
        try:constants[n.targets[0].id]=ast.literal_eval(n.value)
        except (ValueError,TypeError):pass
check('limits_exact',constants['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':1},constants['limits'])
check('flags_exact',constants['flags']==['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'],constants['flags'])

old_inputs=js('reference/BASELINE_INPUT_BINDINGS.json');inp=js('INPUT_BINDINGS.json');mat=js('INPUT_MATERIALIZATION.json')
spec=js('SOURCE_PUBLICATION_BINDINGS.json');rb=js('SOURCE_READBACK.json');auth=js('PRELAUNCH_AUTHORITY.json');pub=js('PRELAUNCH_PUBLICATION.json');hist=js('PRIOR_ATTEMPT_HISTORY.json')
expected_source='d10027d6c106be2646a6a5934303f95b494e38ad';expected_root='research/checkpoints/f86-original-seventeen-compact-shared-types-source';expected_rb='12ac977d768c0ad2f34b9f0020ff9ea6a96534c3'
for name,obj in [('inputs',inp),('authority',auth),('publication',pub),('history',hist)]:
    actual_commit=obj['source_candidate'] if name=='history' else obj['source_commit']
    check('current_source_root:'+name,actual_commit==expected_source and obj['source_root']==expected_root and obj['source_readback']==expected_rb,{'commit':actual_commit,'root':obj['source_root'],'readback':obj['source_readback']})
check('current_readback_roots',all(x['source_readback_root']==expected_root+'-readback' for x in [inp,auth,pub]))
check('source_and_readback_actual_identity',spec['source']['commit']==rb['candidate']['commit']==expected_source and spec['source']['root']==rb['candidate']['root']==expected_root and spec['readback']['commit']==expected_rb and spec['source']['tree']==rb['candidate']['tree'] and spec['source']['packet_tree']==rb['candidate']['packet_tree'])
check('full_source_readback_body',pin_text(text('SOURCE_READBACK.json'))=={k:spec['readback']['binding'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
check('exact228_scope',len(inp['objects'])==len(old_inputs['objects'])==mat['object_count']==228)
check('runtime_map_unchanged',inp['runtime_and_standard']==old_inputs['runtime_and_standard'] and len(inp['runtime_and_standard'])==1476 and mat['standard_objects']==1471 and mat['runtime_components']==5)
check('no_false_full_runtime_claim',inp['whole5145_runtime_equivalence_claimed'] is False and mat['whole5145_runtime_equivalence_claimed'] is False)
byrel={x['relative_path']:x for x in mat['objects']}
for old,row in zip(old_inputs['objects'],inp['objects']):
    m=byrel[row['relative_path']]
    ok=row['relative_path']==old['relative_path'] and row['binding']==old['binding']==m['binding'] and row['permissions']==old['permissions']==m['permissions'] and row['path']==str(root/'objects'/row['relative_path']) and row['source_path']==old['path']==m['source_path'] and m['source_unchanged'] is True and m['destination_path']==row['path'] and m['method']==row['method']=='hardlink'
    check('current_exact_object_transfer:'+row['relative_path'],ok,{'binding':row['binding'],'method':m['method']})
actual={str(p.relative_to(root/'objects')) for p in (root/'objects').rglob('*.olean')}
check('actual_overlay_paths_exact',actual==set(byrel),{'paths':len(actual)})
for role,x in inp['sources'].items():
    row=spec['files'][role];actualrow=next(r for r in rb['rows'] if r['path']==row['candidate_path'])
    check('current_source_body:'+role,pin_bytes(Path(x['path']).read_bytes())==x['binding']==row['binding']=={k:actualrow[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and Path(x['path'])==root/'source'/row['native_path'] and x['relative_path']==row['native_path'] and x['candidate_path']==row['candidate_path'])
for field,file in [('runner','verify_six_stages.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json'),('source_publication','SOURCE_PUBLICATION_BINDINGS.json'),('source_readback_body','SOURCE_READBACK.json'),('genuine_review','CURRENT_GENUINE_REVIEW.json')]:
    check('disabled_descriptor_pin:'+field,pin_text(text(file))==pub[field],pub[field])
check('disabled_fence2_only',auth['native_enabled'] is False and auth['agent']==468 and auth['fence']==auth['task']['fence']==2 and auth['task']['agentNumber']==468 and auth['task']['taskId']=='p196-f86-original17-two-checked-exit-successors-full153')
check('selection_and_review_pending',auth['audit_selection']['selected'] is False and auth['review']['complete_current_source_and_controls'] is False and auth['review']['commit'] is None and auth['review']['binding'] is None)
check('no_self_referential_authority_field','prelaunch_commit' not in auth and auth['approved_preparation_commit'] is None and pub['approved_preparation_commit'] is None and pub['commit'] is None)
check('exact_original17_boundary',inp['original_binders']==17 and inp['original_premises']==14 and inp['conclusion_implications']==5 and type(inp['new_premises']) is int and inp['new_premises']==0)
check('same_modules_endpoint',all(inp[k]==old_inputs[k] for k in ['module','core_module','endpoint']))
check('same_exact_budgets',hist['prior_consumed_seconds']==auth['prior_consumed_seconds']=='792.242640543997596' and hist['remaining_seconds']==auth['remaining_seconds']=='407.757359456002404' and hist['ceiling_seconds']=='1200' and hist['reset'] is False)
check('no_native_or_consumed_marker',not(root/'ACTIVATION_CONSUMED.json').exists() and not(root/'LEAN_VERIFICATION.json').exists() and mat['native_processes_started']==0 and inp['native_processes_started']==0)

ops=[]
def equal(a,b):return json.dumps(a,sort_keys=True,separators=(',',':'))==json.dumps(b,sort_keys=True,separators=(',',':'))
def diff(a,b,path=()):
    if equal(a,b):return
    if isinstance(a,dict) and isinstance(b,dict):
        for k in list(a)+[k for k in b if k not in a]:
            if k not in a:ops.append({'path':list(path)+( [k]),'before_exists':False,'after_exists':True,'after':b[k]})
            elif k not in b:ops.append({'path':list(path)+[k],'before_exists':True,'after_exists':False,'before':a[k]})
            else:diff(a[k],b[k],path+(k,))
    elif isinstance(a,list) and isinstance(b,list) and len(a)==len(b):
        for i,(x,y) in enumerate(zip(a,b)):diff(x,y,path+(i,))
    else:ops.append({'path':list(path),'before_exists':True,'after_exists':True,'before':a,'after':b})
def apply(value,operations,reverse=False):
    v=copy.deepcopy(value)
    for op in (reversed(operations) if reverse else operations):
        p=op['path'];node=v
        for k in p[:-1]:node=node[k]
        oldkey='after' if reverse else 'before';newkey='before' if reverse else 'after'
        if op[oldkey+'_exists']:assert equal(node[p[-1]],op[oldkey])
        else:assert p[-1] not in node
        if op[newkey+'_exists']:node[p[-1]]=copy.deepcopy(op[newkey])
        else:del node[p[-1]]
    return v
diff(old_inputs,inp)
fwd=apply(old_inputs,ops);inv=apply(inp,ops,True)
check('input_map_complete_value_inverse',equal(fwd,inp) and equal(inv,old_inputs),{'operations':len(ops)})
check('input_map_complete_byte_inverse',json.dumps(inv,indent=2)+'\n'==text('reference/BASELINE_INPUT_BINDINGS.json'),pin_text(text('reference/BASELINE_INPUT_BINDINGS.json')))
check('input_map_complete_forward_bytes',json.dumps(fwd,indent=2)+'\n'==text('INPUT_BINDINGS.json'),pin_text(text('INPUT_BINDINGS.json')))
save('INPUT_BINDINGS_DELTA.json',{'schema':1,'baseline':pin_text(text('reference/BASELINE_INPUT_BINDINGS.json')),'current':pin_text(text('INPUT_BINDINGS.json')),'operations':ops,'complete_value_inverse':True,'complete_byte_inverse':json.dumps(inv,indent=2)+'\n'==text('reference/BASELINE_INPUT_BINDINGS.json'),'unchanged_runtime_and_standard':True})
for k in ['source_commit','source_root','source_readback']:
    check('source_specification_constant:'+k,{'source_commit':constants['SOURCE_COMMIT'],'source_root':constants['SOURCE_ROOT'],'source_readback':constants['SOURCE_READBACK']}[k]==inp[k])
report={'schema':1,'status':'PASS_DISABLED_CURRENT_PREPARATION' if all(x['passed'] for x in records) else 'FAIL','checks':len(records),'passed':sum(x['passed'] for x in records),'failed':sum(not x['passed'] for x in records),'records':records,'native_processes_started':0,'controller_executions':0,'accepted_parent_stages_rerun':0,'source_author250_suite_invocations':0,'initial_disabled_self_reference_finding_preserved':True,'current_source_root':inp['source_root']}
save('CURRENT_PREPARATION_DATA.json',report)
print(json.dumps({'status':report['status'],'checks':report['checks'],'failed':report['failed'],'failing':[x for x in records if not x['passed']],'runner_hunks':len(hunks),'input_delta_operations':len(ops),'controller_executions':0}))
