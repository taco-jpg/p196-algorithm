import ast,hashlib,json,pathlib,stat
from decimal import Decimal
root=pathlib.Path(__file__).resolve().parent
checks=[]
def ck(name,ok):
 checks.append({'name':name,'pass':bool(ok)})
 if not ok:raise AssertionError(name)
def read(name):return (root/name).read_text()
def obj(name):return json.loads(read(name))
def pin(p):
 n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for chunk in iter(lambda:f.read(1048576),b''):s.update(chunk);g.update(chunk)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
r=read('verify_three_stages.py');old=read('reference/Wall60/verify_three_stages.py');delta=obj('RUNNER_EXACT_DELTA.json');baseline=obj('BASELINE_BINDINGS.json')
ck('whole-authenticated-f6-runner',pin(root/'reference/Wall60/verify_three_stages.py')==baseline['runner']==delta['before'])
ck('whole-proposed-runner',pin(root/'verify_three_stages.py')==delta['after'])
recovered=r
for op in reversed(delta['operations']):
 ck('unique-inverse:'+op['name'],recovered.count(op['after'])==1)
 recovered=recovered.replace(op['after'],op['before'],1)
ck('whole-five-operation-inverse',recovered==old)
forward=old
for op in delta['operations']:
 ck('unique-forward:'+op['name'],forward.count(op['before'])==1)
 forward=forward.replace(op['before'],op['after'],1)
ck('whole-forward',forward==r)
oldengine=old[old.index('component_specs='):];newengine=r[r.index('component_specs='):]
ck('whole-stage-engine-only-wall-literal',oldengine.replace('        wall=Decimal(60)\n','        wall=Decimal(120)\n',1)==newengine)
parsed=ast.parse(r);ck('python-AST-parse-only',isinstance(parsed,ast.Module))
limits=next(ast.literal_eval(n.value) for n in parsed.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='limits' for t in n.targets))
expected={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}
ck('exact-wall120-CPU60-oneCPU3-limits',limits==expected)
ck('CPU-limit-call-unchanged',r.count('resource.setrlimit(resource.RLIMIT_CPU,(60,60))')==1)
ck('one-Popen-call-site',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='subprocess' and n.func.attr=='Popen' for n in ast.walk(parsed))==1)
ck('precise-current-f6-guards',"authority['fence']==6" in r and "authority['task']['fence']==6" in r and "p196-f86-u26-one-sevenrows49-column50-continuation" in r)
inputs=obj('INPUT_BINDINGS.json');old_inputs=obj('reference/Wall60/INPUT_BINDINGS.json');input_delta=obj('INPUT_EXACT_DELTA.json')
ck('baseline-input-complete-pin',pin(root/'reference/Wall60/INPUT_BINDINGS.json')==baseline['inputs']==input_delta['before'])
ck('current-input-complete-pin',pin(root/'INPUT_BINDINGS.json')==input_delta['after'])
op=input_delta['operation']
ck('four-exact-path-relocations',read('reference/Wall60/INPUT_BINDINGS.json').count(op['before'])==4 and read('INPUT_BINDINGS.json').count(op['after'])==4)
ck('whole-input-inverse',read('INPUT_BINDINGS.json').replace(op['after'],op['before'])==read('reference/Wall60/INPUT_BINDINGS.json'))
ck('all126-object-rows-unchanged',len(inputs['objects'])==126 and inputs['objects']==old_inputs['objects'])
ck('all1476-runtime-rows-unchanged',len(inputs['runtime_and_standard'])==1476 and inputs['runtime_and_standard']==old_inputs['runtime_and_standard'])
ck('one-actual-component-only',inputs['component_order']==['SeventeenOneU26OneFourteenMatchedReturn'])
ck('exact-two-imports',inputs['explicit_imports']==['SeventeenOneU26OneMatchedExitConnection','EightSeventeenFourteenMatchedReturn'])
ck('checked-generic-once-in-inputs',sum(x['module']=='EightSeventeenFourteenMatchedReturn' for x in inputs['objects'])==1)
ck('actual-not-an-input',all(x['module']!='SeventeenOneU26OneFourteenMatchedReturn' for x in inputs['objects']))
ck('unchanged-source-identity',inputs['source_commit']=='b18ad3a9ccf7c0708169ab38b389fd5ddeca5689' and inputs['source_readback']=='71eac52ea39f17920ac021bce18df3cdcd1ec63a')
for key in ['source','audit']:
 ck('unchanged-source-binding:'+key,inputs['sources'][key]['binding']==old_inputs['sources'][key]['binding'] and inputs['sources'][key]['relative_path']==old_inputs['sources'][key]['relative_path'] and inputs['sources'][key]['permissions']==old_inputs['sources'][key]['permissions'])
auth=obj('PRELAUNCH_AUTHORITY.json');pub=obj('PRELAUNCH_PUBLICATION.json');review=obj('ROOT_CURRENT_CONTROL_REVIEW.json')
ck('explicitly-disabled-authority',auth['native_enabled'] is False and auth['root_review_complete'] is False and auth['new_processes_allowed']==0)
ck('disabled-limits-exact',auth['limits']==limits)
ck('no-fabricated-current-review',review['status']=='PENDING_ROOT_CURRENT_CONTROL_REVIEW' and review['review_complete'] is False)
ck('no-enabled-publication',pub['commit'] is None and pub['readback'] is None and pub['status']=='DISABLED_NO_ENABLED_PRELAUNCH')
ck('fresh-unconsumed-local-directory',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
ck('no-generated-object',not (root/'objects/SeventeenOneU26OneFourteenMatchedReturn.olean').exists())
ck('historical-ledger-raw-preserved',pin(root/'reference/Wall60/PRIOR_ATTEMPT_HISTORY.json')==baseline['history'])
ck('closed-failure-raw-preserved',pin(root/'reference/Wall60/LEAN_VERIFICATION.json')==baseline['failure'])
failure=obj('reference/Wall60/LEAN_VERIFICATION.json');h=obj('PRIOR_ATTEMPT_HISTORY.json')
ck('closed-85318-one-timeout',failure['status']=='FAILED' and len(failure['stages'])==1 and failure['stages'][0]['timed_out'] is True and failure['stages'][0]['returncode']==-9 and failure['generated_objects']=={})
ck('closed-ledger-sum',Decimal(failure['prior_consumed_seconds'])+Decimal(failure['current_charge_seconds'])==Decimal('1509.3516461689926'))
ck('new-history-keeps-wall60-charge',h['closed_wall60_attempt']['current_charge_seconds']=='75.24006116' and h['closed_wall60_attempt']['new_column_seconds']=='1509.3516461689926')
ck('separate-phaseB-unchanged',h['separate_phase_b_seconds']=='191.541972642')
ck('original153-excluded',h['original153_history_included'] is False and h['cost_reset'] is False)
ck('same-fourteen-chain-cost-retained',Decimal('149.172859015')+Decimal('75.24006116')==Decimal(h['same_fourteen_chain_prior_seconds']))
physical=[]
for kind,rows in [('object',inputs['objects']),('runtime',inputs['runtime_and_standard']),('source',list(inputs['sources'].values()))]:
 for i,row in enumerate(rows):
  p=pathlib.Path(row['path']);expected=row['binding'] if 'binding' in row else {k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
  actual=pin(p);permission=p.stat().st_mode&0o777
  ok=actual==expected and permission==row['permissions']
  if not ok:raise AssertionError(str(p))
  physical.append({'kind':kind,'index':i,'path':str(p),'pass':True,'bytes':actual['bytes'],'sha256':actual['sha256'],'git_blob_sha1':actual['git_blob_sha1'],'permissions':permission})
ck('1604-current-physical-bindings',len(physical)==1604)
materialized=obj('LOCAL_MATERIALIZATION.json')
ck('75-materialized-custody-files',materialized['status']=='PASS' and len(materialized['files'])==75 and all(x['pass'] for x in materialized['files']))
(root/'CURRENT_PHYSICAL_BINDINGS.json').write_text(json.dumps({'schema':1,'status':'PASS','input_map':pin(root/'INPUT_BINDINGS.json'),'files':physical,'native_runs':0,'old_author_suite_runs':0},indent=2)+'\n')
report={'schema':1,'status':'PASS_CURRENT_BYTES_DISABLED_SHARED_LEDGER_PENDING' if h['pending_shared_column_event'] else 'PASS_CURRENT_BYTES_DISABLED','checks':checks,'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),'physical_bindings':len(physical),'physical_report':pin(root/'CURRENT_PHYSICAL_BINDINGS.json'),'runner':pin(root/'verify_three_stages.py'),'input_map':pin(root/'INPUT_BINDINGS.json'),'source_or_audit_modified':False,'native_runs':0,'old_author_suite_runs':0,'shared_ledger_pending':h['pending_shared_column_event']}
(root/'CURRENT_CONTROL_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','passed','failed','physical_bindings','native_runs']}))
