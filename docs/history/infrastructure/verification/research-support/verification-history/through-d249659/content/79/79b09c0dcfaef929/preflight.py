#!/usr/bin/env python3
from pathlib import Path
import ast,hashlib,json,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;sys.path.insert(0,str(W/'controls'))
import audit_common as m
rows=[]
def need(ok,label):
 rows.append(dict(check=label,passed=bool(ok)))
 if not ok:raise RuntimeError(label)
m.need=need;m.old.need=need
try:
 original=m.check_inputs()
 source=(W/'controls/run_audit_only.py').read_text();tree=ast.parse(source)
 calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='u' and n.func.attr=='run']
 need(len(calls)==1 and isinstance(calls[0].args[0],ast.Constant) and calls[0].args[0].value=='full-type-audit','one full-type action only')
 need("C['ram_audit_path']" in ast.unparse(calls[0]),'new exact RAM audit file selected')
 need(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'fresh uninvoked continuation')
 need(not (m.ORIGINAL/'stage/accepted.json').exists(),'original failed attempt not accepted')
 status='PASS_NO_NATIVE'
except BaseException as e:
 rows.append(dict(check='terminal',passed=False,error=repr(e)));status='FAILED_PRESERVED_NO_NATIVE'
result=dict(schema='p196.1242.audit-only-readiness.v2',status=status,passed=sum(x['passed'] for x in rows),failed=sum(not x['passed'] for x in rows),checks=rows,new_native_actions=0,original_successful_actions_reused_after_new_pass=3,accepted_dependency_replays=0)
(W/'readiness.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ('status','passed','failed','new_native_actions')}))
if result['failed']:raise SystemExit(1)
