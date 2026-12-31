"""Pure exact1242 readiness; does not invoke Lean/checker."""
from pathlib import Path
import ast,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;sys.path.insert(0,str(W/'controls'))
s=importlib.util.spec_from_file_location('p196_1242_common',W/'controls/common.py');c=importlib.util.module_from_spec(s);s.loader.exec_module(c)
checks=[]
def check(v,m):
 checks.append(dict(check=m,passed=bool(v)))
 if not v:raise RuntimeError(m)
c.need=check;error=None
try:
 check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'fresh native scope')
 for p in list((W/'controls').glob('*.py'))+list(W.glob('*.py')):ast.parse(p.read_text());check(True,'Python syntax '+p.name)
 c.check_inputs()
 d=json.loads((W/'controls/control_delta.json').read_bytes())
 for name,oldname,edits in [('controls/common.py','reference/template/common.py',d['common_edits']),('controls/run_twelve_four_two.py','reference/template/run_five_nine_five_fourteen.py',d['runner_edits'])]:
  body=(W/name).read_text();back=body
  for e in reversed(edits):check(back.count(e['after'])==1,'unique exact adaptation '+name);back=back.replace(e['after'],e['before'],1)
  check(back==(W/oldname).read_text(),'whole control inverse '+name)
 runner=(W/'controls/run_twelve_four_two.py').read_text();block=runner[runner.index('    try:\n     text=action'):runner.index('    except BaseException')].encode();c.exact(block,d['four_gate_body']);check(d['four_gate_body_literal'],'four original gate bodies literal')
 common=(W/'controls/common.py').read_text();old=(W/'reference/template/common.py').read_text();check(common[common.index('\ndef check_inputs'):]==old[old.index('\ndef check_inputs'):],'shared complete check_inputs unchanged')
 oldC=json.loads((W/'reference/template/config.json').read_bytes())
 for k in ['limits','runtime','allowed_axioms','historical_boundaries','runtime_paths','accepted_proof_replays']:check(c.C[k]==oldC[k],'original supplier qualification '+k)
 check(len(c.P['providers'])==125 and len(list((c.R/'lib').rglob('*.olean')))==125,'exact125 copied providers')
 check(not (c.R/c.relative(c.NAMES[0],'object')).exists(),'new target uncompiled')
 check(c.C['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'fixed original resource limits')
 check((c.C['full_theorem_assertions'],c.C['definition_signatures'],c.C['definition_body_assertions'],c.C['axiom_endpoint_count'])==(1,0,0,1),'full1 no-predicate scope')
 check(c.C['provider_authority']['accepted621_full_four_gate_join'] is True and d['accepted621_imported'] is True,'actual621 full four-gate acceptance joined')
 check(c.C['inherited_retained_acceptances']==oldC['retained_acceptances'],'old two supplier qualifications literal')
 check(set(c.C['retained_acceptances'])==set(oldC['retained_acceptances'])|{'P196.Direct196Overflow.BSixTwoOneObstruction'},'one additional accepted621 only')
except BaseException:error=traceback.format_exc()
files=sorted(p for p in W.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p not in [W/'readiness.json',W/'controls/manifest.json',W/'path_map.json'])
def rec(p):return dict(relative_path=str(p.relative_to(W)),**{k:c.pin(p)[k] for k in ['bytes','sha256','git_blob']})
r=dict(schema='p196.1242.readiness.v1',status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,providers=125,graph_count=126,full_theorems=1,predicates=0,new_planned_actions=4,native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,ram_stage=str(c.R),persistent_evidence=str(c.E),checked_files=[rec(p) for p in files])
assert not (W/'readiness.json').exists();(W/'readiness.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k not in ['checks','checked_files']},indent=2))
if error:raise SystemExit(1)
