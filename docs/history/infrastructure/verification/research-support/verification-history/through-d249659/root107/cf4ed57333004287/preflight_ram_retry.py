"""Read-only621 RAM readiness; no native proof calls."""
from pathlib import Path
import ast,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;sys.path.insert(0,str(W/'controls'))
s=importlib.util.spec_from_file_location('ram621_common',W/'controls/common.py');c=importlib.util.module_from_spec(s);s.loader.exec_module(c)
checks=[]
def check(v,m):
 checks.append(dict(check=m,passed=bool(v)))
 if not v:raise RuntimeError(m)
c.need=check;error=None
try:
 check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'fresh persistent evidence scope')
 for p in list((W/'controls').glob('*.py'))+list(W.glob('*.py')):ast.parse(p.read_text());check(True,'Python syntax '+p.name)
 c.check_inputs()
 d=json.loads((W/'controls/ram_delta.json').read_bytes());runner=(W/'controls/run_six_two_one.py').read_text();inverse=runner
 for e in reversed(d['runner_edits']):check(inverse.count(e['after'])==1,'unique location edit');inverse=inverse.replace(e['after'],e['before'],1)
 old=(W/'reference/interrupted/controls/run_six_two_one.py').read_text();check(inverse==old,'whole runner inverse')
 block=runner[runner.index('    try:\n     text=action'):runner.index('    except BaseException')].encode();c.exact(block,d['four_gate_body']);check(d['four_gate_body_unchanged'],'four original native gate bodies literal')
 common=(W/'controls/common.py').read_text();oldcommon=(W/'reference/interrupted/controls/common.py').read_text();check(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'complete shared input checks literal')
 oldc=json.loads((W/'reference/interrupted/controls/config.json').read_bytes());base=dict(c.C)
 for k in ['ram_stage','persistent_evidence_root','host_interruption']:base.pop(k)
 base['schema']=oldc['schema'];base['authority_inputs']=base['authority_inputs'][:-4]
 check(base==oldc,'all original config fields unchanged except explicit RAM/interruption metadata')
 check(c.P==json.loads((W/'input/providers.json').read_bytes()) and len(c.P['providers'])==124,'literal124 supplier rows')
 check(len(list((c.R/'lib').rglob('*.olean')))==124,'exact124 copied objects; target not compiled')
 check(not (c.R/c.relative(c.NAMES[0],'object')).exists(),'fresh target object absent')
 o=json.loads((W/'input/host_interruption/outcome.original.json').read_bytes());check(o['status']=='RUNNING' and o['actions']==[],'actual prior RUNNING receipt retained')
 check((W/'input/host_interruption/strict-build.original.log').read_bytes()==b'','actual empty old strict log retained')
 check(c.C['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'unchanged original resource limits')
 check((c.C['full_theorem_assertions'],c.C['definition_signatures'],c.C['axiom_endpoint_count'])==(4,0,4),'full4/no predicates scope unchanged')
except BaseException:error=traceback.format_exc()
files=sorted(p for p in W.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p not in [W/'readiness.json',W/'controls/manifest.json',W/'path_map.json'])
def rec(p):return dict(relative_path=str(p.relative_to(W)),**{k:c.pin(p)[k] for k in ['bytes','sha256','git_blob']})
report=dict(schema='p196.621.ram-readiness.v2',status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,providers=124,graph_count=125,full_theorems=4,predicates=0,new_planned_actions=4,native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,ram_stage=str(c.R),persistent_evidence=str(c.E),checked_files=[rec(p) for p in files])
assert not (W/'readiness.json').exists();(W/'readiness.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['checks','checked_files']},indent=2))
if error:raise SystemExit(1)
