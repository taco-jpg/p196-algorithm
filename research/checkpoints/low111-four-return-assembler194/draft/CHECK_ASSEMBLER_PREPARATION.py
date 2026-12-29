#!/usr/bin/env python3
"""New bounded DATA checks for the four-target result assembler; never call its main."""
from pathlib import Path
from decimal import Decimal
import ast, hashlib, json, re
R=Path(__file__).resolve().parent
C=Path('/workspace/scratch/cap-four-unrun-generic-continuation193')
checks=[]
def check(name,ok):
    checks.append({'name':name,'pass':bool(ok)})
def fp(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}
s=(R/'SEAL_SERIAL_RESULT.py').read_text()
tree=ast.parse(s)
delta=json.loads((R/'ASSEMBLER_DELTA.json').read_bytes())
config=json.loads((R/'ASSEMBLER_CONFIG.json').read_bytes())
base=(R/'reference/SEAL_SERIAL_RESULT188.py').read_bytes()
current=s
for op in reversed(delta['operations']):
    check('Unique inverse: '+op['label'],current.count(op['new'])==1)
    current=current.replace(op['new'],op['old'],1)
check('Complete exact assembler inverse',current.encode()==base and fp(base)==delta['baseline'] and fp(s.encode())==delta['current'])
check('Source contains no native execution import',not any(isinstance(n,(ast.Import,ast.ImportFrom)) and any(a.name.split('.')[0] in {'subprocess','ctypes','multiprocessing'} for a in n.names) for n in ast.walk(tree)))
calls={ast.unparse(n.func) for n in ast.walk(tree) if isinstance(n,ast.Call)}
check('No process/network API call',not calls & {'os.system','os.execv','os.execve','os.spawnv','subprocess.run','subprocess.Popen','urllib.request.urlopen','requests.get'})
check('Raw report capture remains byte-exact',"report_pin=capture(report_path,'raw/LEAN_VERIFICATION.json',blob_pin(raw_report))" in s)
check('No runtime or accepted-input physical loop added',"'Runtime and accepted object files are not scanned.'" not in s and "Runtime and accepted object files are not scanned." in s and "for row in inputs['runtime_and_standard']" not in s and "for row in inputs['objects']" not in s)
check('Closed report and no inflight required',"report.get('status') not in {'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','FAILED','WRAPPER_FAILED'}" in s and "if report.get('inflight') is not None:raise SealError" in s)
check('Fresh separate output only',"if out.exists():raise SealError" in s and "if root==out or root in out.parents or out in root.parents:raise SealError" in s)
check('Source retains first-failure and whole-prefix gating',"check('Failed stage is terminal in the saved sequence'" in s and "accepted_prefix=eligible_prefix if not issues else []" in s)
check('No automatic component admission',"'component_admission_issued':False" in s and config['native_permission'] is False and config['controller_execution'] is False)
check('Actual closed Root session is required',"launch.get('session_id')==args.expected_session" in s and "terminal.get('session_id') is None" in s)
check('Complete ledger and actual activation bindings present',"report.get('late_column_ledger')==ledger" in s and "cj('ACTIVATION_CONSUMED.json')=={'authority':control_pins['PRELAUNCH_AUTHORITY.json']" in s)
check('Exact current peer selection present',"control_pins['INDEPENDENT_SERIAL_CONTROL_REVIEW.json']==peer_binding" in s)
check('Current four modules and all scopes',config['module_order']==['HeadTenTransientReflectedCarries','OneEightLow111ZeroNineFutureEntry','OneEightLow111ZeroPositiveMatchedReturn','OneEightLow111FourReturn'] and len(config['sources'])==8 and config['accepted_input_count']==47 and config['runtime_entry_count']==1476)
check('Complete query counts',config['query_counts']=={'source_axioms':3,'source_checks':0,'audit_axioms':32,'audit_checks':16})
check('Exact current finite resources',config['limits']=={'memory_bytes':8589934592,'cpu_seconds':120,'wall_seconds':240,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
check('Full prior ledger retained',config['known_column_seconds']=='2071.6336299349926' and config['minimum_current_column_seconds']=='2179.2103990659926' and config['separate_phase_b_seconds']=='191.541972642')
for field,name in [('reviewed_runner','verify_serial_stages.py'),('reviewed_inputs','INPUT_BINDINGS.json'),('reviewed_prior_join_validator','PRIOR_JOIN_VALIDATOR.py'),('required_headten_admission','REQUIRED_HEADTEN_ADMISSION.json'),('query_plan','QUERY_PLAN.json')]:
    check('Exact saved current binding: '+name,fp((C/name).read_bytes())==config[field])
check('Exact own query protocol',fp((R/'QUERY_PROTOCOL.py').read_bytes())==config['query_protocol'])
selected={'load_json_bytes','decimal','three_pass_prefix'}
functions=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in selected]
check('Only three IO-free assembler helpers selected',len(functions)==3 and all(not ({a.id for a in ast.walk(n) if isinstance(a,ast.Name)} & {'open','Path','os','subprocess','eval','exec','__import__'}) for n in functions))
namespace={'json':json,'Decimal':Decimal,'SealError':ValueError}
exec(compile(ast.Module(body=functions,type_ignores=[]),'<three-pure-assembler-DATA-functions>','exec'),namespace)
raw=b'{"unix_ns":1798507138112999999,"monotonic_ns":999999999999999999,"fraction":0.10000000000000000001}'
parsed=namespace['load_json_bytes'](raw)
check('Nanoseconds stay arbitrary-precision exact integers',type(parsed['unix_ns']) is int and parsed['unix_ns']==1798507138112999999 and parsed['monotonic_ns']==999999999999999999)
check('Fraction remains exact Decimal',parsed['fraction']==Decimal('0.10000000000000000001') and type(parsed['fraction']) is Decimal)
prefix=namespace['three_pass_prefix'];order=config['module_order']
for name,flags,expected in [
    ('No stages',[],[]),('Compile only',[True],[]),('Compile and replay only',[True,True],[]),
    ('First full component then failed compile',[True,True,True,False],order[:1]),
    ('Two complete components and unfinished audit',[True]*8,order[:2]),
    ('Third audit rejected after two complete components',[True]*8+[False],order[:2]),
    ('All four complete components',[True]*12,order)
]:
    check('Three-stage prefix: '+name,prefix(order,[{'eligible_stage':x} for x in flags])==expected)
success_node=next(n for n in ast.walk(tree) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='success' for t in n.targets))
success_expr=compile(ast.Expression(body=success_node.value),'<current-stage-success-DATA>','eval')
for label,complete,rc,timeout,overrun,rejection,identity,expected in [
    ('Exact success',True,0,False,False,None,True,True),
    ('Real rc0 with wall overrun',True,0,False,True,'MEASURED_WALL_LIMIT_EXCEEDED',True,False),
    ('Wait timeout',True,-9,True,True,'MEASURED_WALL_LIMIT_EXCEEDED',True,False),
    ('CPU or other nonzero exit',True,-9,False,False,None,True,False),
    ('Incomplete wrapper stage',False,0,False,False,None,True,False),
    ('Wrong stage identity',True,0,False,False,None,False,False)
]:
    observed=eval(success_expr,{'__builtins__':{}},{'complete':complete,'stage':{'returncode':rc,'timed_out':timeout,'measured_wall_overrun':overrun,'acceptance_rejection':rejection},'identity_ok':identity})
    check('Current eligibility fixture: '+label,observed is expected)
check('Partial remainder uses stage subtotal only',"charged=decimal(report['recorded_stage_charge_seconds'])-total" in s and "charged=decimal(report['current_charge_seconds'])-total" not in s)
check('Full wrapper is separately accounted',"complete_charge=Decimal(end_ns-start_ns)/Decimal(1000000000);overhead=complete_charge-total" in s and "running=prior+complete_charge" in s and "decimal(report['recorded_wrapper_overhead_seconds'])==overhead" in s)
start=999999999999999999
end=start+10000000001
stage_sum=Decimal('8.000000001')
whole=Decimal(end-start)/Decimal(1000000000)
check('Exact current wrapper arithmetic fixture',whole==Decimal('10.000000001') and whole-stage_sum==Decimal('2') and Decimal(config['minimum_current_column_seconds'])+whole==Decimal('2189.2103990669926'))
result={'schema':194,'status':'PASS_CURRENT_ASSEMBLER_DATA_PREPARATION' if all(x['pass'] for x in checks) else 'FAIL_CURRENT_ASSEMBLER_DATA_PREPARATION','checks':checks,'passed':sum(x['pass'] for x in checks),'failed':sum(not x['pass'] for x in checks),'assembler_main_executions':0,'controller_executions':0,'native_launches':0,'old_suites_rerun':0,'physical_runtime_scans':0,'scope':'Current source/inverse and pure DATA boundary checks only; no actual native report is assembled or accepted.'}
p=R/'PREPARATION_CHECKS.json'
assert not p.exists(),'No overwriting a previous preparation check'
p.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','passed','failed','assembler_main_executions','native_launches']}))
raise SystemExit(0 if result['failed']==0 else 1)
