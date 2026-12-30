#!/usr/bin/env python3
"""Prepare authenticated two-history controls; never import or invoke the query."""
import ast
import copy
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
OLD=BASE/'root_third65_resume_preparation'
OUT=BASE/'root_third65_resume2_execution'
def pin(raw):
    if isinstance(raw,str):raw=raw.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def text(value):return json.dumps(value,ensure_ascii=False,indent=2)+'\n'
def load(path):return json.loads(path.read_bytes())
def write_new(path,content):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('x',encoding='utf8') as f:f.write(content)
    return pin(content)
def replacements(original,ops):
    value=original
    for op in ops:
        assert value.count(op['before'])==1,op['name']
        value=value.replace(op['before'],op['after'],1)
    inverse=value
    for op in reversed(ops):
        assert inverse.count(op['after'])==1,op['name']
        inverse=inverse.replace(op['after'],op['before'],1)
    assert inverse==original
    return value
def json_delta(before,after,path=()):
    if before==after:return []
    if isinstance(before,dict) and isinstance(after,dict):
        out=[]
        for k in [*before,*(k for k in after if k not in before)]:
            if k not in before:out.append({'path':list(path+(k,)),'before_exists':False,'after_exists':True,'after':after[k]})
            elif k not in after:out.append({'path':list(path+(k,)),'before_exists':True,'after_exists':False,'before':before[k]})
            else:out.extend(json_delta(before[k],after[k],path+(k,)))
        return out
    return [{'path':list(path),'before_exists':True,'after_exists':True,'before':before,'after':after}]
def apply_json(value,ops,reverse=False):
    value=copy.deepcopy(value)
    for op in reversed(ops) if reverse else ops:
        parent=value
        for k in op['path'][:-1]:parent=parent[k]
        key=op['path'][-1]
        old,new=('after','before') if reverse else ('before','after')
        assert (key in parent)==op[old+'_exists']
        if op[old+'_exists']:assert parent[key]==op[old]
        if op[new+'_exists']:parent[key]=copy.deepcopy(op[new])
        else:del parent[key]
    return value

assert not OUT.exists(),'Execution output already exists; preparation must not change it.'
old_source=(OLD/'resume_third_column_to65.js').read_text()
old_boundary_text=(OLD/'BOUNDARY.json').read_text()
old_binding_text=(OLD/'DRIVER_BINDINGS.json').read_text()
old_worker=(OLD/'driver/run_terminal_once.cjs').read_text()
old_monitor=(OLD/'monitor_once.py').read_text()
expected={
 'source':'3a34caced3dc57d58d012dcd1e601ebc04551f92',
 'boundary':'dc241ec196b7eef2c15913aa1bb6dc00a43585f8',
 'bindings':'5d415d72c1a070949c45b78e632709446209f9be',
 'worker':'defdb34f94b90656f6c5d852e9d5f2ab3cfbdb89',
 'monitor':'8226262e772634ba93e89bcb3028e6d36ff04c6a'}
for name,value in [('source',old_source),('boundary',old_boundary_text),('bindings',old_binding_text),('worker',old_worker),('monitor',old_monitor)]:
    assert pin(value)['git_blob']==expected[name],name

latest_path=BASE/'root_third65_resume_execution/RESULT_DATA.json'
latest_raw=latest_path.read_bytes()
latest_pin={'git_blob':'061c5dca32edc34191e9848e68603483577b20c1','bytes':7223215,'sha256':'6d60a3309f0a5a4a604ab2cd25e32e060e51543ac1e433953fe0a8cdc29809b9'}
assert pin(latest_raw)==latest_pin
latest=json.loads(latest_raw)
prior=load(BASE/'root_third65_reopening_execution/RESULT_DATA.json')
assert latest['status']=='INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS' and latest['complete'] is False
assert latest['counts']['roots']==84 and latest['counts']['records']==356 and latest['counts']['unique_decisions']==441 and latest['counts']['unresolved_old_positive_decisions']==108
assert latest['stopped']['active_decision']=={'preimage':148,'future':0,'candidate_position':1309,'completed_candidates':1309,'last_candidate_index':4049}
assert prior['counts']['completed_future_states']+latest['counts']['completed_future_states']==1458777
assert prior['counts']['completed_forced_states']+latest['counts']['completed_forced_states']==827443

old_boundary=json.loads(old_boundary_text)
boundary=copy.deepcopy(old_boundary)
boundary['status']='NOT_INVOKED_REUSED_SOURCE_AND_DATA_PEERS_INDEPENDENT_CONTROL_REVIEW_PENDING'
boundary['inputs'].append({'argument':'resume1','path':str(latest_path),'pin':latest_pin,'json_field':None})
boundary['scope'].update({'prior_roots':84,'prior_records':356,'completed_same_horizon_decisions':441,
                          'remaining_decisions':108,'resume_cursor':latest['stopped']['active_decision']})
boundary['memo_reuse'].update({'same_horizon_future':1458777,'same_horizon_forced':827443,'complete_decisions':441})
boundary['call_mapping']='original ten arguments, then [resume0, resume1] in chronological order, then unchanged algorithm_limits'
boundary['source_provenance'].update({
 'generic_resume_source_peer':'0de40df3116901aa017c667fd0e6263d080c616e',
 'predecessor_control_peer':'38302357a171d5af9d6abf96c56be250fe7f3a60',
 'latest_partial_saved_data_peer':{'git_blob':'0ff2434603d6462452aa99da76d68798349cfef6','bytes':12095,'sha256':'9456c21ed12b87aedbeff3640cb4f46432ef3c3340926d7f2c6faefea344af62'},
 'latest_partial_data_index':'0c5f68baf07508a48402ea54aa5266b78bb5be56',
 'latest_partial_original_index':'f81030d15930dd6e2d3ebdae8f3e319ea19de32e',
 'latest_partial_original_transport':'42805de9e2494ede20fd92d0ca3d9d8cb5728a34'})
boundary['ordered_history_host_qualifications']=[
 {'argument':'resume0','result':old_boundary['inputs'][-1]['pin'],'outcome':'RAW_RESULT_RETAINED_PROCESS_OR_HOST_FAILURE','kill_reason':'RSS_UNOBSERVABLE','immutable':True},
 {'argument':'resume1','result':latest_pin,'outcome':'PARTIAL_COMPLETED_MEMO_RETAINED','kill_reason':None,'immutable':True}]
assert boundary['inputs'][:11]==old_boundary['inputs'] and boundary['algorithm_limits']==old_boundary['algorithm_limits']
boundary_text=text(boundary);boundary_pin=pin(boundary_text)

worker_ops=[
 {'name':'fixed preparation directory','before':"const SOURCE_ROOT='"+str(OLD)+"';",'after':"const SOURCE_ROOT='"+str(HERE)+"';"},
 {'name':'fixed distinct output directory','before':"const OUT='"+str(BASE/'root_third65_resume_execution')+"';",'after':"const OUT='"+str(OUT)+"';"},
 {'name':'authenticated current boundary','before':'const BOUNDARY_PIN='+json.dumps(pin(old_boundary_text),separators=(',',':'))+';','after':'const BOUNDARY_PIN='+json.dumps(boundary_pin,separators=(',',':'))+';'},
 {'name':'twelve authenticated raw inputs','before':"assert(Object.keys(values).length===11,'all eleven exact raw arguments');",'after':"assert(Object.keys(values).length===12,'all twelve exact raw arguments');"},
 {'name':'ordered two-history roles','before':"['flat','leftRows','firstBase','firstDelta','twoBase','twoDelta','thirdBase','thirdDelta','lateBase','projection','resume0']",'after':"['flat','leftRows','firstBase','firstDelta','twoBase','twoDelta','thirdBase','thirdDelta','lateBase','projection','resume0','resume1']"},
 {'name':'one call imports both histories','before':'values.projection,[values.resume0],limits);','after':'values.projection,[values.resume0,values.resume1],limits);'},
 {'name':'accurate execution qualification','before':'This distinct continuation imports the completed partial horizon65 snapshot and resumes its exact interrupted candidate.','after':'This distinct continuation imports both ordered completed partial horizon65 snapshots and resumes the latest exact interrupted candidate.'}]
worker=replacements(old_worker,worker_ops);worker_pin=pin(worker)

old_binding=json.loads(old_binding_text)
binding=copy.deepcopy(old_binding)
binding.update({'worker_path':str(HERE/'driver/run_terminal_once.cjs'),'worker_pin':worker_pin,
                'source_path':str(HERE/'resume_third_column_to65.js'),
                'boundary_path':str(HERE/'BOUNDARY.json'),'boundary_pin':boundary_pin,
                'output_root':str(OUT),'inputs':boundary['inputs']})
binding_text=text(binding);binding_pin=pin(binding_text)
monitor_ops=[
 {'name':'distinct exclusive output','before':"OUT=Path('"+str(BASE/'root_third65_resume_execution')+"')",'after':"OUT=Path('"+str(OUT)+"')"},
 {'name':'exact twelve-input control bindings','before':'BINDINGS_PIN='+json.dumps(pin(old_binding_text),separators=(',',':')),'after':'BINDINGS_PIN='+json.dumps(binding_pin,separators=(',',':'))}]
monitor=replacements(old_monitor,monitor_ops);ast.parse(monitor);monitor_pin=pin(monitor)

boundary_ops=json_delta(old_boundary,boundary)
binding_ops=json_delta(old_binding,binding)
for old_value,new_value,ops,old_text,new_text in [
 (old_boundary,boundary,boundary_ops,old_boundary_text,boundary_text),
 (old_binding,binding,binding_ops,old_binding_text,binding_text)]:
    assert apply_json(old_value,ops)==new_value
    assert apply_json(new_value,ops,reverse=True)==old_value
# JSON key order is retained by replacing leaf values; added fields are removed in reverse.
assert text(apply_json(boundary,boundary_ops,reverse=True))==old_boundary_text
assert text(apply_json(binding,binding_ops,reverse=True))==old_binding_text
assert text(apply_json(old_boundary,boundary_ops))==boundary_text
assert text(apply_json(old_binding,binding_ops))==binding_text

old_funcs={n.name:ast.get_source_segment(old_monitor,n) for n in ast.parse(old_monitor).body if isinstance(n,ast.FunctionDef)}
new_funcs={n.name:ast.get_source_segment(monitor,n) for n in ast.parse(monitor).body if isinstance(n,ast.FunctionDef)}
assert old_funcs==new_funcs and len(old_funcs)==8
helper_start=old_worker.index('function pin(');helper_end=old_worker.index('let entered=')
old_helpers=old_worker[helper_start:helper_end]
new_helpers=worker[worker.index('function pin('):worker.index('let entered=')]
assert old_helpers==new_helpers
assert worker.count('const result=query(')==1
assert 'values.projection,[values.resume0,values.resume1],limits);' in worker
assert binding['source_pin']==pin(old_source)==boundary['program']
assert binding['limits']==old_binding['limits'] and binding['algorithm_limits']==old_binding['algorithm_limits']
assert not OUT.exists()

for name,value in [('resume_third_column_to65.js',old_source),('BOUNDARY.json',boundary_text),('DRIVER_BINDINGS.json',binding_text),('driver/run_terminal_once.cjs',worker),('monitor_once.py',monitor)]:
    write_new(HERE/name,value)
for name,value in [('BOUNDARY.json',old_boundary_text),('DRIVER_BINDINGS.json',old_binding_text),('driver/run_terminal_once.cjs',old_worker),('monitor_once.py',old_monitor)]:
    write_new(HERE/'predecessor'/name,value)
for name,old,new,ops in [('WORKER_INVERSE.json',old_worker,worker,worker_ops),('MONITOR_INVERSE.json',old_monitor,monitor,monitor_ops)]:
    write_new(HERE/name,text({'schema':'p196-two-history-control-whole-text-inverse-v1','predecessor':pin(old),'successor':pin(new),
                            'operations':ops,'whole_forward_exact':True,'whole_inverse_exact':True,'query_invocations':0}))
for name,old,new,ops in [('BOUNDARY_INVERSE.json',old_boundary_text,boundary_text,boundary_ops),('BINDINGS_INVERSE.json',old_binding_text,binding_text,binding_ops)]:
    write_new(HERE/name,text({'schema':'p196-two-history-control-whole-json-inverse-v1','predecessor':pin(old),'successor':pin(new),
                            'operations':ops,'whole_forward_exact':True,'whole_inverse_exact':True,'query_invocations':0}))
comparison={'schema':'p196-two-history-controls-author-comparison-v1','status':'AUTHOR_STATIC_CHECKS_PASS_INDEPENDENT_REVIEW_PENDING',
 'source_unchanged':pin(old_source),'predecessor_controls':expected,
 'current_controls':{'worker':worker_pin,'monitor':monitor_pin,'boundary':boundary_pin,'bindings':binding_pin},
 'scope':boundary['scope'],'memo_reuse':boundary['memo_reuse'],
 'input_order':[r['argument'] for r in boundary['inputs']],
 'raw_input_count':12,'function_arguments':'original ten values, ordered array [resume0,resume1], unchanged limits',
 'worker_operations':len(worker_ops),'monitor_operations':len(monitor_ops),
 'boundary_operations':len(boundary_ops),'bindings_operations':len(binding_ops),
 'unchanged_monitor_functions':[{'name':k,'pin':pin(v),'full':v} for k,v in old_funcs.items()],
 'unchanged_worker_helper_block':{'pin':pin(old_helpers),'full':old_helpers},
 'unchanged_limits':binding['limits'],'unchanged_algorithm_limits':binding['algorithm_limits'],
 'output_directory_absent':not OUT.exists(),'query_invocations':0,'worker_invocations':0,'monitor_invocations':0,
 'native_invocations':0,'old_original_bytes_modified':0,
 'next_action':'Root independent boundary/control review, then root-owned single fresh invocation only.'}
write_new(HERE/'AUTHOR_COMPARISON.json',text(comparison))
print(json.dumps({'worker':worker_pin,'monitor':monitor_pin,'boundary':boundary_pin,'bindings':binding_pin,
                  'worker_operations':len(worker_ops),'monitor_operations':len(monitor_ops),'boundary_operations':len(boundary_ops),'binding_operations':len(binding_ops),
                  'output_exists':OUT.exists(),'query_invocations':0}))
