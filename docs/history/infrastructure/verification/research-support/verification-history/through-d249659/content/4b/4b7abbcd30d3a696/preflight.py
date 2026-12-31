"""Read-only audit-tail readiness; never invokes Lean or checker."""
from pathlib import Path
import ast,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/'controls'))
spec=importlib.util.spec_from_file_location('audit_tail_preflight_common',W/'controls/audit_common.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
checks=[]
def check(ok,message):
 checks.append(dict(check=message,passed=bool(ok)))
 if not ok:raise RuntimeError(message)
c.need=check
error=None
try:
 check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'new audit-only continuation uninvoked')
 for p in [*sorted((W/'controls').glob('*.py')),W/'preflight.py',W/'seal_controls.py']:
  ast.parse(p.read_text());check(True,'Python syntax '+p.name)
 original=c.check_inputs()
 runner=(W/'controls/run_audit_only.py').read_text();tree=ast.parse(runner)
 calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='u' and n.func.attr=='run']
 check(len(calls)==1 and ast.literal_eval(calls[0].args[0])=='full-type-audit','exactly one native call, to the repaired full audit')
 argv=calls[0].args[1];check(isinstance(argv,ast.List) and [ast.literal_eval(x) for x in argv.elts[1:3]]==['-j1','-DwarningAsError=true'],'original full audit flags literal')
 check(all(not (isinstance(n,ast.Constant) and n.value=='-o') for n in ast.walk(tree)),'no target-object compile output flag')
 check([k.arg for k in calls[0].keywords]==['wall'] and ast.literal_eval(calls[0].keywords[0].value)==1200,'unchanged full audit wall limit')
 check("receipt['new_actions']=[action]" in runner and "actions=original['actions'][:3]+[action]" in runner,'new1 plus original3 recorded separately')
 check('original_successful_gate_reruns=0' in runner and 'original_failure_unchanged=True' in runner,'no original pass replay or failure rewrite claimed')
 check(c.C['historical_boundaries']==c.old.C['historical_boundaries'],'original mixed historical provider qualifications literal')
 check(c.C['new_planned_native_actions']==1 and c.C['successful_original_actions_reused']==3,'one new audit only')
except BaseException:
 error=traceback.format_exc()
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and 'original_context/stage/lib/' not in str(p.relative_to(W)) and p not in (W/'readiness.json',W/'path_map.json',W/'controls/manifest.json'))
report=dict(schema='p196.44.audit-only-readiness.v2',status='PASS_READY_ROOT_ONLY_AUDIT' if error is None else 'FAILED_READONLY_PREPARATION',passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,checked_files=[c.rec(p) for p in files],native_actions=0,new_planned_native_actions=1,reused_original_successful_actions=3,original_failure_preserved=True,providers=127,full_theorems=2,predicate_signatures=1,predicate_body_assertions=1,axiom_endpoints=3,accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
p=W/'readiness.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('checks','checked_files')},indent=2))
if error:raise SystemExit(1)
