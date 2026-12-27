"""Static full-source, saved-input-interface and control review only."""
from pathlib import Path
import ast
import hashlib
import json
import re
import shutil

ROOT=Path('/workspace/scratch/494839441414')
SUBJECT=ROOT/'root_terminal_five_lift'
OUT=Path(__file__).resolve().parent
checks=[]

def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

def check(name,test,**evidence):
    checks.append({'check':name,'pass':bool(test),**evidence})
    if not test:
        raise AssertionError(name)

def write(name,value):
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    raw=(json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode()
    with p.open('xb') as f:f.write(raw)
    return {'path':name,**pin(raw)}

def copy(source,name):
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    raw=source.read_bytes()
    with p.open('xb') as f:f.write(raw)
    return {'path':name,**pin(raw)}

def functions(text):
    tree=ast.parse(text);lines=text.splitlines(keepends=True);out=[]
    def walk(node,parent=''):
        for child in ast.iter_child_nodes(node):
            if isinstance(child,(ast.FunctionDef,ast.AsyncFunctionDef)):
                name=parent+'.'+child.name if parent else child.name
                full=''.join(lines[child.lineno-1:child.end_lineno])
                out.append({'name':name,'full':full,'pin':pin(full.encode()),'ast':ast.dump(child,include_attributes=False)})
                walk(child,name)
            else:walk(child,parent)
    walk(tree)
    return out

def lean_declarations(text):
    matches=list(re.finditer(r'(?m)^(?:(private) )?(def|theorem|structure) ([A-Za-z0-9_]+)',text))
    out=[]
    for m in matches:
        nxt=re.search(r'(?m)^(?:private )?(?:def|theorem|structure) |^#print axioms |^end ',text[m.end():])
        end=m.end()+nxt.start() if nxt else len(text)
        full=text[m.start():end]
        out.append({'name':m[3],'kind':m[2],'visibility':'private' if m[1] else 'public','full':full,'full_pin':pin(full.encode())})
    return out

index_raw=(SUBJECT/'INDEX.json').read_bytes()
check('exact_author_index',pin(index_raw)['git_blob']=='be922b8d9a9af9a8c479ceb5d048efa6c049bbbb')
index=json.loads(index_raw)
author_files=[]
for f in index['files']:
    raw=(SUBJECT/f['path']).read_bytes()
    check('author_pin:'+f['path'],all(pin(raw)[k]==f[k] for k in ('git_blob','bytes','sha256')))
    author_files.append(copy(SUBJECT/f['path'],'author/'+f['path']))
author_files.append(copy(SUBJECT/'INDEX.json','author/INDEX.json'))
worker=(SUBJECT/'lift_all_terminal_paths.py').read_text()
outer=(SUBJECT/'run_once.py').read_text()
base_worker=(ROOT/'root_fourth_chosen_lift/lift_saved_paths.py').read_text()
base_outer=(ROOT/'root_fourth_chosen_lift/run_once.py').read_text()
check('closed_worker_basis',pin(base_worker.encode())['git_blob']=='4a31c7ee969e1f1d35c7723843e2d3d65cad38ba')
check('closed_outer_basis',pin(base_outer.encode())['git_blob']=='4e079b9e3baef0dad63fb9f78e03b7483aee17d4')
inverse=json.loads((SUBJECT/'OUTER_INVERSE.json').read_text())
forward=base_outer
for j,e in enumerate(inverse['edits']):
    check('outer_forward_region:'+str(j),forward.count(e['old'])==1)
    forward=forward.replace(e['old'],e['new'])
check('outer_whole_forward',forward==outer)
back=outer
for j,e in reversed(list(enumerate(inverse['edits']))):
    check('outer_inverse_region:'+str(j),back.count(e['new'])==1)
    back=back.replace(e['new'],e['old'])
check('outer_whole_inverse',back==base_outer and len(inverse['edits'])==2)
check('outer_inverse_whole_pins',inverse['baseline']==pin(base_outer.encode()) and inverse['current']==pin(outer.encode()))
wf=functions(worker);bf=functions(base_worker);of=functions(outer);bof=functions(base_outer)
wmap={x['name']:x for x in wf};bmap={x['name']:x for x in bf}
helper_comparison=[]
for name in ('main.norm','main.cut','main.advance','main.low','main.high'):
    check('normalization_helper_whole_body:'+name,wmap[name]['full']==bmap[name]['full'])
    helper_comparison.append({'name':name,'old':bmap[name],'current':wmap[name],'byte_exact':True})
check('pin_helper_same_ast',wmap['pin']['ast']==bmap['pin']['ast'])
edge_old=bmap['main.new_edge']['full'];edge_new=wmap['main.longer_edge']['full']
edge_changes=[('def new_edge(', 'def longer_edge('), ("stats['full_new_prefix_evaluations']", "stats['new_full_prefix_evaluations']"), ("assert all(checks),'new full physical edge '+str((t,src,eta,checks))", "assert all(checks),'new full-prefix edge invariant'")]
rewritten=edge_old
for j,(a,b) in enumerate(edge_changes):
    check('longer_edge_text_region:'+str(j),rewritten.count(a)==1)
    rewritten=rewritten.replace(a,b)
check('longer_edge_all_arithmetic_unchanged',rewritten==edge_new)
check('outer_two_complete_helpers',[x['full'] for x in of]==[x['full'] for x in bof] and len(of)==2)
check('worker_complete_functions',len(wf)==9 and len(wmap)==9)

expected_old={'git_blob':'87fdda6fbeb1a099f25bee6136ca2c890f34ff43','bytes':7344206,'sha256':'7f31bd720f86573144895b7e17979d79910b9e44a3e483fa8b08eaa2ce468d62'}
old_raw=(ROOT/'semantic_terminal79_execution/RESULT_DATA.json').read_bytes()
check('exact_complete_old_result',pin(old_raw)==expected_old)
old=json.loads(old_raw)
left_raw=(ROOT/'frontier_third_column_preparation/inputs/left_rows.json').read_bytes()
check('exact_left_rows',pin(left_raw)=={'git_blob':'6ba9acb587cbd702e2878e95b274ec4360847304','bytes':414,'sha256':'52929af617e548c86d9d6e682f229cc0cc4379f4c2f857c2d7198bc8b97020f8'})
left=json.loads(left_raw)
data_review_path=ROOT/'frontier_terminal79_data_review/REVIEW.json'
data_review=json.loads(data_review_path.read_text())
check('old_data_peer_exact_subject',data_review['result']==expected_old and data_review['checks']==631699)
check('old_data_peer_complete_scope',data_review['counts']==old['counts'] and old['complete'] is True and old['forward_complete'] is True and old['stopped'] is None and old['active'] is None)
check('old_initial_universe_complete',len(old['roots'])==6859 and sum(r['feasible'] is True for r in old['roots'])==45 and sum(r['feasible'] is False for r in old['roots'])==6814)
layers=old['layers'];counts=[];old_live_records=[]
check('old_phase_interval',[l['phase'] for l in layers]==list(range(65,80)))
for li,layer in enumerate(layers):
    t=65+li
    check('old_layer_shape:'+str(t),len(layer['rows'])==len(layer['live'])==len(layer['chosen']) and all(type(x) is bool for x in layer['live']))
    check('old_saved_obligation_count:'+str(t),len(layer['obligations'])==(0 if t==79 else 2*len(layer['rows'])))
    live=[i for i,v in enumerate(layer['live']) if v];counts.append(len(live))
    for i in live:
        row=layer['rows'][i];ob=[]
        check('positive_old_depth:'+str(t)+':'+str(i),len(row)==4-((t-1)//4-16))
        check('positive_old_bounds:'+str(t)+':'+str(i),all(type(x) is int and 0<=x<=18 for x in row))
        if t==65:
            check('root_index_identity:'+str(i),old['roots'][i]['feasible'] is True and old['roots'][i]['prefix']==row)
        if t<79:
            for c in (0,1):
                e=layer['obligations'][2*i+c]
                check('stored_old_edge_index:'+str(t)+':'+str(i)+':'+str(c),e['source_index']==i and e['inward']==c)
                if e['partial_edge'] and e['target_head_guard']:
                    j=e['target_index']
                    check('stored_old_target_index:'+str(t)+':'+str(i)+':'+str(c),0<=j<len(layers[li+1]['rows']) and e['target']==layers[li+1]['rows'][j])
                ob.append(e)
        old_live_records.append({'phase':t,'old_index':i,'prefix':row,'old_live':True,'stored_both_bit_obligations':ob})
check('exact_positive_layer_counts',counts==[45,64,9,9,7,7,2,2,1,1,1,1,1,1,1])
check('new_universe_count',sum(counts)==152 and sum(counts)*19==2888 and sum(counts[:-1])*19*2==5738 and counts[0]*19==855)
check('old_terminal_literal',layers[-1]['rows']==[[8]] and layers[-1]['live']==[True])

structural={
 'exact_inherited_bit':"oldcarry=(x+eta)//10;e=layer['obligations'][2*i+oldcarry]",
 'all_longer_values':'for x in range(19):',
 'both_longer_bits':'for eta in (0,1):',
 'short_rejection_reuse':"if not(e['partial_edge'] and e['target_head_guard']):",
 'short_negative_reuse':"elif not layers[t-64]['live'][e['target_index']]:",
 'full_new_edge_and_same_shorter_target':"target=longer_edge(t,p+[x],eta);assert target[:-1]==e['target'],'identical shorter edge'",
 'same_new_target_state':"j=e['target_index'];y=target[-1];assert (j,y) in lookup[t+1]",
 'backwards_complete_layer':'for t in range(79,64,-1):',
 'terminal_exact_pair':"if t==79:live=p+[x] in ([8,11],[8,16])",
 'choose_without_stopping':"if child['live'] and chosen is None:live=True;chosen=eta",
 'complete_state_after_both_bits':"state={'old_index':i,'extra':x,'prefix':p+[x],'live':live,'chosen':chosen};states.append(state);table[i,x]=state",
 'publish_completed_layer':"output[t]={'phase':t,'states':states,'obligations':edges};lookup[t]=table",
 'witness_same_saved_edge':"assert edge['status']=='COMPLETE_LONG_EDGE' and edge['target_live'];j,y=edge['old_target'],edge['target_extra']",
 'exact_complete_counts':"assert len(roots)==855 and stats['new_states']==2888 and stats['new_transition_choices']==5738",
 'exclusive_worker_output':'OUT.mkdir(exist_ok=False)',
 'exclusive_candidate':"with (OUT/'CANDIDATE_RESULT.json').open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())",
 'post_write_budget':"budget();observed=time.monotonic()-started;os.replace(OUT/'CANDIDATE_RESULT.json',OUT/'RESULT_DATA.json')",
 'all_exceptions_retained':'except BaseException as e:',
 'uncompleted_state_not_claimed':"'status':'INTERRUPTED_NO_UNFINISHED_NEGATIVE_CLAIMS'",
 'separate_partial_layers':"'completed_layers':[output[t] for t in sorted(output)]",
 'fixed_worker_limits':"LIMITS={'seconds':20,'states':5000,'transitions':10000,'result_bytes':67108864}"
}
for n,s in structural.items():check('whole_source_contract:'+n,s in worker)
check('no_early_bit_break',not any(isinstance(n,ast.Break) for n in ast.walk(ast.parse(worker))))
check('single_worker_call_syntax',worker.count("if __name__=='__main__':main()") == 1)
check('single_child_launch',outer.count('subprocess.Popen(')==1 and 'child.wait(timeout=30)' in outer)
check('no_execution_artifacts',all(not (SUBJECT/n).exists() and not (SUBJECT/n).is_symlink() for n in ('host01','execution01')))
check('exact_outer_caps','resource.RLIMIT_AS,(1073741824,1073741824)' in outer and 'resource.RLIMIT_FSIZE,(67108864,67108864)' in outer and 'resource.RLIMIT_CORE,(0,0)' in outer)
check('outer_failure_and_deadline_retention',all(s in outer for s in ('except BaseException as e:',"termination='LAUNCH_FAILED' if child is None else 'HOST_WAIT_FAILED'",'os.killpg(child.pid,signal.SIGKILL)',"if elapsed>30 and termination is None:termination='POST_WAIT_DEADLINE_OVERRUN'","(H/'PROCESS.json').write_text")))

spec=(SUBJECT/'Terminal65FifthLiftSpec.lean.txt').read_text()
own_declarations=lean_declarations(spec)
check('own_lean_spec_two_definitions',[d['name'] for d in own_declarations]==['terminalB','HasContinuation'])
check('own_terminal_exact',"decide (q=[8,11] ∨ q=[8,16])" in spec)
check('own_continuation_same_rows',all(s in spec for s in ('∃ qs : Nat → List Nat, ∃ cs : Nat → Nat,','qs 65=q','65≤s → s≤79','65≤s → s≤78','partialEdgeB s (qs s) (qs (s+1)) (cs s)=true','terminalB (qs 79)=true')))
check('own_no_new_claims',not re.search(r'\b(?:theorem|sorry|admit|axiom|native_decide)\b',re.sub(r'/\-.*?\-/','',spec,flags=re.S)))
references=[
 ('Spec',ROOT/'frontier_saved189_kernel_review/reference/Spec.lean.txt'),
 ('ExceptionalPrefix',ROOT/'frontier_saved189_kernel_review/reference/ExceptionalPrefix.lean.txt'),
 ('HeadDomains',ROOT/'frontier_terminal65_source_review/reference/HeadDomains.lean.txt'),
 ('PersistentOneLift',ROOT/'frontier_persistent_one_lift_review/subject/PersistentOneLift.lean.txt'),
 ('Terminal79Second',ROOT/'root_phase79_second/source/Terminal79Second.lean.txt'),
 ('Terminal79ClosingCarry',ROOT/'runtime_native4_repair01_20261226/source/P196/W20ScalarT240/Terminal79ClosingCarry.lean')]
selected={'Spec':['leftRows','leftRow','clock','advance','cut','norm','leftLow','leftHigh','leftHighDigit','capsB'],'ExceptionalPrefix':['partialRaw','partialEdgeB'],'HeadDomains':['headDomain','caps_head_domain'],'PersistentOneLift':['liftEdgeB','seamGuardB','caps_append_one_prefix78','caps_lift_edge78','caps_seam_guard'],'Terminal79Second':['caps_phase79_second_value'],'Terminal79ClosingCarry':['caps_phase79_heads_and_carry']}
apis=[];reference_files=[]
for module,path in references:
    raw=path.read_bytes();text=raw.decode();reference_files.append(copy(path,'reference/'+module+'.lean.txt'))
    ds={d['name']:d for d in lean_declarations(text)}
    for n in selected[module]:
        check('complete_api_present:'+module+'.'+n,n in ds)
        apis.append({'module':module,'source':pin(raw),**ds[n]})
    if module=='Spec':
        literal=re.search(r'def leftRows : List \(List Nat\) := (\[.*?\])\n\ndef leftRow',text,re.S)[1]
        check('exact_spec_leftRows_literal',json.loads(literal)==left)

native=json.loads((OUT/'reference/NATIVE4_REPAIRED_RESULT.json').read_text())
check('exact_repaired_native_result',pin((OUT/'reference/NATIVE4_REPAIRED_RESULT.json').read_bytes())['git_blob']=='88b02d48dc1b2cfcd4bca16faf201e6bc858d107')
check('native_distribution_qualification',native['canonical_acceptance'] is False and native['distribution_qualification']=='LOCAL_QUALIFIED_OBSERVED_LEAN4.19')
native_records=[]
for module,sha in [('Terminal79ClosingCarry','0782a87e3c4a8fce9226c5136608751cc019167b'),('Terminal79Second','507e1e1f746855baf060e53c952016d769795f64')]:
    row=next(r for r in native['subjects'] if r['module']=='P196.W20ScalarT240.'+module)
    check('exact_native_pass:'+module,row['source']['git_blob']==sha and row['status']=='LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS' and row['execution']['returncode']==0 and row['execution']['termination'] is None and len(row['axioms'])==3)
    reference_record=next(f for f in reference_files if f['path']=='reference/'+module+'.lean.txt')
    check('exact_native_source:'+module,row['source']=={k:reference_record[k] for k in ('git_blob','bytes','sha256')})
    native_records.append(row)

basis_files=[]
for source,name in [(ROOT/'frontier_terminal79_data_review/REVIEW.json','OLD_TERMINAL_DATA_PEER.json'),(ROOT/'frontier_fourth_chosen_lift_review/REVIEW.json','OLD_WORKER_SOURCE_PEER.json'),(ROOT/'frontier_persistent_one_lift_review/REVIEW.json','ACTUAL_PROJECTION_SOURCE_PEER.json'),(ROOT/'frontier_persistent_one_lift_review/COMPLETE_API.json','PRIOR_COMPLETE_ACTUAL_API.json')]:
    basis_files.append(copy(source,'basis/'+name))
copy(ROOT/'root_fourth_chosen_lift/lift_saved_paths.py','basis/OLD_WORKER.py')
copy(ROOT/'root_fourth_chosen_lift/run_once.py','basis/OLD_OUTER.py')
write('COMPLETE_FUNCTIONS.json',{'worker_functions':wf,'outer_functions':of,'unchanged_normalization_helpers':helper_comparison,'longer_edge_comparison':{'old':edge_old,'current':edge_new,'edits':[{'old':a,'new':b} for a,b in edge_changes],'whole_exact_after_edits':True},'outer_whole_inverse':inverse,'source_invocations':0})
write('COMPLETE_LEAN_API.json',{'schema':'p196-terminal-fifth-lift-complete-api-v1','own_source':pin(spec.encode()),'own_declarations':own_declarations,'reference_declarations':apis,'reference_sources':reference_files,'new_source_status':'NOT_INVOKED','dependency_reproofs':0})
write('SAVED_INPUT_INTERFACE.json',{'schema':'p196-terminal-fifth-lift-saved-interface-v1','complete_old_result':expected_old,'old_data_peer':pin(data_review_path.read_bytes()),'old_positive_states':old_live_records,'positive_layer_counts':counts,'new_initial_roots':855,'new_states':2888,'new_bit_choices':5738,'old_edge_outcomes_reused_only':True,'new_longer_edge_evaluations_in_review':0,'old_census_replay':0,'state_classification_executed':False})
write('NATIVE_QUALIFICATION.json',{'schema':'p196-terminal-fifth-lift-native-basis-v1','original_result':pin((OUT/'reference/NATIVE4_REPAIRED_RESULT.json').read_bytes()),'canonical_acceptance':False,'distribution_qualification':native['distribution_qualification'],'exact_subjects':native_records,'other_new_source_status':'NOT_INVOKED','new_invocations':0,'custody_index':'9dbce1c3010c608be885c1190fa4db463c0dceca','custody_handoff':'8b9c3bfc5f26c197742257422b1d0b3836febe79'})
comparison=write('COMPARISON.json',{'schema':'p196-terminal-fifth-lift-independent-source-control-comparison-v1','checks':checks,'checks_passed':len(checks),'worker_functions':len(wf),'outer_functions':len(of),'unchanged_normalization_helpers':5,'own_lean_declarations':2,'complete_reference_apis':len(apis),'saved_positive_states':152,'query_invocations':0,'worker_invocations':0,'outer_invocations':0,'transition_evaluations':0,'compiler_invocations':0,'status':'PASS_SOURCE_MATH_INPUT_API_CONTROL_STATIC'})
print(json.dumps({'comparison':comparison,'checks':len(checks),'worker_functions':len(wf),'reference_apis':len(apis),'author_files':len(author_files)}))
