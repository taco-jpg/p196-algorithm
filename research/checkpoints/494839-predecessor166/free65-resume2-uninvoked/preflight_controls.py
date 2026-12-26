#!/usr/bin/env python3
"""Read-only binding/AST checks and worker syntax-only parsing. No driver call."""
import ast
import hashlib
import json
import os
import subprocess
import time
from pathlib import Path

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
OUT=BASE/'root_third65_resume2_execution'
def pin(raw):
    if isinstance(raw,str):raw=raw.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def pairs(items):
    out={}
    for k,v in items:
        if k in out:raise AssertionError('duplicate field '+k)
        out[k]=v
    return out
def load(path):return json.loads(path.read_bytes(),object_pairs_hook=pairs)
checks=[]
def check(name,value):
    checks.append({'name':name,'pass':bool(value)})
    if not value:raise AssertionError(name)
started=time.monotonic()
binding=load(HERE/'DRIVER_BINDINGS.json')
boundary=load(HERE/'BOUNDARY.json')
author=load(HERE/'AUTHOR_COMPARISON.json')
old_binding=load(HERE/'predecessor/DRIVER_BINDINGS.json')
old_boundary=load(HERE/'predecessor/BOUNDARY.json')
check('exclusive future output absent before checks',not OUT.exists())
check('bindings exact current identity',pin((HERE/'DRIVER_BINDINGS.json').read_bytes())==author['current_controls']['bindings'])
check('boundary exact current identity',pin((HERE/'BOUNDARY.json').read_bytes())==author['current_controls']['boundary'])
for key in ('worker','source','boundary'):
    check('complete bound '+key,pin(Path(binding[key+'_path']).read_bytes())==binding[key+'_pin'])
check('unchanged original mathematical source',binding['source_pin']==boundary['program']==author['source_unchanged'] and binding['source_pin']['git_blob']=='3a34caced3dc57d58d012dcd1e601ebc04551f92')
check('full source peer retained',binding['source_review']=='0de40df3116901aa017c667fd0e6263d080c616e')
check('data peer retained',boundary['source_provenance']['latest_partial_saved_data_peer']['git_blob']=='0ff2434603d6462452aa99da76d68798349cfef6')
check('latest partial original custody retained',boundary['source_provenance']['latest_partial_original_index']=='f81030d15930dd6e2d3ebdae8f3e319ea19de32e')
check('boundary binding input equality',binding['inputs']==boundary['inputs'])
roles=[r['argument'] for r in binding['inputs']]
check('exact12 ordered input roles',roles==['flat','leftRows','firstBase','firstDelta','twoBase','twoDelta','thirdBase','thirdDelta','lateBase','projection','resume0','resume1'])
check('all prior11 records exact',binding['inputs'][:11]==old_binding['inputs']==old_boundary['inputs'])
input_pins=[]
for item in binding['inputs']:
    raw=Path(item['path']).read_bytes()
    check('full input identity '+item['argument'],pin(raw)==item['pin'])
    value=json.loads(raw,object_pairs_hook=pairs)
    check('input field exists '+item['argument'],item['json_field'] is None or item['json_field'] in value)
    input_pins.append({'argument':item['argument'],'path':item['path'],'pin':item['pin']})
check('ordered raw histories exact',binding['inputs'][-2]['pin']['git_blob']=='7f275b56bce121575fee68fd4eae132a4c31adff' and binding['inputs'][-1]['pin']['git_blob']=='061c5dca32edc34191e9848e68603483577b20c1')
check('exact pending cursor',boundary['scope']['resume_cursor']=={'preimage':148,'future':0,'candidate_position':1309,'completed_candidates':1309,'last_candidate_index':4049})
check('exact84 roots356 records441 decisions108 remaining',tuple(boundary['scope'][k] for k in ('prior_roots','prior_records','completed_same_horizon_decisions','remaining_decisions'))==(84,356,441,108))
check('cumulative complete states',boundary['memo_reuse']['same_horizon_future']==1458777 and boundary['memo_reuse']['same_horizon_forced']==827443 and boundary['memo_reuse']['complete_decisions']==441)
check('unchanged algorithm limits',binding['algorithm_limits']==boundary['algorithm_limits']==old_binding['algorithm_limits']==old_boundary['algorithm_limits'])
check('unchanged host limits',binding['limits']==old_binding['limits']=={'wall_seconds':60,'rss_bytes':2147483648,'node_old_space_mib':1536,'result_bytes':134217728,'sample_seconds':0.05})
check('distinct output path',binding['output_root']==str(OUT) and binding['output_root']!=old_binding['output_root'])
check('unchanged host qualification of original0',boundary['original_host_qualification']==old_boundary['original_host_qualification'])
check('both actual host qualifications retained',[r['outcome'] for r in boundary['ordered_history_host_qualifications']]==['RAW_RESULT_RETAINED_PROCESS_OR_HOST_FAILURE','PARTIAL_COMPLETED_MEMO_RETAINED'] and [r['kill_reason'] for r in boundary['ordered_history_host_qualifications']]==['RSS_UNOBSERVABLE',None])

old_monitor=(HERE/'predecessor/monitor_once.py').read_text()
monitor=(HERE/'monitor_once.py').read_text()
old_funcs={n.name:ast.get_source_segment(old_monitor,n) for n in ast.parse(old_monitor).body if isinstance(n,ast.FunctionDef)}
new_funcs={n.name:ast.get_source_segment(monitor,n) for n in ast.parse(monitor).body if isinstance(n,ast.FunctionDef)}
check('all8 monitor function bodies byte-exact',old_funcs==new_funcs and len(old_funcs)==8)
tree=ast.parse(monitor)
constants={n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='BINDINGS_PIN'}
check('monitor authenticates full current bindings',constants['BINDINGS_PIN']==pin((HERE/'DRIVER_BINDINGS.json').read_bytes()))
old_worker=(HERE/'predecessor/driver/run_terminal_once.cjs').read_text()
worker=(HERE/'driver/run_terminal_once.cjs').read_text()
check('all4 worker helpers byte-exact',old_worker[old_worker.index('function pin('):old_worker.index('let entered=')]==worker[worker.index('function pin('):worker.index('let entered=')])
check('one mathematical call site',worker.count('const result=query(')==1 and 'values.projection,[values.resume0,values.resume1],limits);' in worker)
check('worker count12 invariant',"assert(Object.keys(values).length===12,'all twelve exact raw arguments');" in worker)
check('query result schema unchanged',"result.schema==='P196.sparse-third-column-resume-through65.v1'" in worker)
check('no source or driver invocation recorded',binding['driver_invocations']==binding['mathematical_invocations']==boundary['source_function_invocations']==0)
for name,old_path,new_path in [('WORKER_INVERSE.json','predecessor/driver/run_terminal_once.cjs','driver/run_terminal_once.cjs'),('MONITOR_INVERSE.json','predecessor/monitor_once.py','monitor_once.py')]:
    record=load(HERE/name);old=(HERE/old_path).read_text();new=(HERE/new_path).read_text();f=old
    for op in record['operations']:
        check(name+' forward occurrence '+op['name'],f.count(op['before'])==1)
        f=f.replace(op['before'],op['after'],1)
    check(name+' full forward',f==new and pin(old)==record['predecessor'] and pin(new)==record['successor'])
    inverse=new
    for op in reversed(record['operations']):
        check(name+' inverse occurrence '+op['name'],inverse.count(op['after'])==1)
        inverse=inverse.replace(op['after'],op['before'],1)
    check(name+' full inverse',inverse==old)
node=Path(binding['node_path'])
check('observed Node path exists and is executable',node.is_file() and os.access(node,os.X_OK))
parse_command=[str(node),'--check',binding['worker_path']]
parse=subprocess.run(parse_command,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=10)
check('worker syntax-only parse passed',parse.returncode==0)
check('exclusive future output absent after parse',not OUT.exists())
record={'schema':'p196-third65-two-history-control-preflight-v1','status':'AUTHOR_BOUND_CONTROL_CHECKS_PASS_INDEPENDENT_REVIEW_PENDING',
 'check_count':len(checks),'checks':checks,'elapsed_seconds':time.monotonic()-started,
 'current_controls':author['current_controls'],'source':binding['source_pin'],'source_review':binding['source_review'],
 'authenticated_inputs':input_pins,'unchanged_limits':binding['limits'],'unchanged_algorithm_limits':binding['algorithm_limits'],
 'worker_parse_only':{'command':parse_command,'exit_code':parse.returncode,'stdout':parse.stdout.decode(),'stderr':parse.stderr.decode(),'worker_body_executed':False},
 'monitor_parse_only':True,'query_source_reparsed':False,'query_source_whole_identity_reused':True,
 'output_directory_exists':OUT.exists(),'monitor_invocations':0,'worker_invocations':0,'query_invocations':0,'native_invocations':0,
 'qualification':'Author preparation only. Root independent boundary/control review remains required before its one fresh call. Both original histories remain immutable.'}
raw=(json.dumps(record,ensure_ascii=False,indent=2)+'\n').encode()
with (HERE/'FULL_BOUND_CONTROL_PREFLIGHT.json').open('xb') as f:f.write(raw)
print(json.dumps({'checks':len(checks),'preflight':pin(raw),'output_exists':OUT.exists(),'query_invocations':0}))
