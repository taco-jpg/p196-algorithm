"""Pure readiness for the exact target-only normalization with a fresh RAM stage."""
from pathlib import Path
import ast,copy,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;sys.path.insert(0,str(W/'controls'))
s=importlib.util.spec_from_file_location('ram621_v3_common',W/'controls/common.py');c=importlib.util.module_from_spec(s);s.loader.exec_module(c)
checks=[]
def check(v,m):
 checks.append(dict(check=m,passed=bool(v)))
 if not v:raise RuntimeError(m)
c.need=check;error=None
try:
 check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'fresh v3 persistent native evidence scope')
 for p in list((W/'controls').glob('*.py'))+list(W.glob('*.py')):ast.parse(p.read_text());check(True,'Python syntax '+p.name)
 c.check_inputs()
 d=json.loads((W/'controls/ram_delta.json').read_bytes());runner=(W/'controls/run_six_two_one.py').read_text();inverse=runner
 for e in reversed(d['runner_edits']):check(inverse.count(e['after'])==1,'unique runner schema edit');inverse=inverse.replace(e['after'],e['before'],1)
 old=(W/'reference/failed_v2/controls/run_six_two_one.py').read_text();check(inverse==old,'whole runner inverse to failedv2')
 block=runner[runner.index('    try:\n     text=action'):runner.index('    except BaseException')].encode();c.exact(block,d['four_gate_body']);check(d['four_gate_body_unchanged'],'whole four original gate bodies unchanged')
 common=(W/'controls/common.py').read_text();oldcommon=(W/'reference/failed_v2/controls/common.py').read_text();check(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'shared input checks literal')
 oldC=json.loads((W/'reference/failed_v2/controls/config.json').read_bytes());back=copy.deepcopy(c.C);delta=back.pop('native_source_repair')
 for k in ['schema','ram_stage','persistent_evidence_root']:back[k]=oldC[k]
 back['targets'][0]['source']=oldC['targets'][0]['source'];back['authority_inputs']=back['authority_inputs'][:-delta['added_authority_inputs']]
 check(back==oldC,'all configuration inverse except explicit proof/RAM/evidence delta')
 check(c.C['provider_authority']==oldC['provider_authority'] and c.C['closure']==oldC['closure'],'historical124 provider authority unchanged')
 check(len(c.P['providers'])==124 and len(list((c.R/'lib').rglob('*.olean')))==124,'exact124 copied providers and no target object')
 check(not (c.R/c.relative(c.NAMES[0],'object')).exists(),'fresh target object absent')
 oldout=json.loads((W/'input/native_repair/failure/outcome.json').read_bytes());check(oldout['status']=='FAILED_PRESERVED' and len(oldout['actions'])==1 and oldout['actions'][0]['exit_code']==1,'actual previous concrete strict failure retained')
 aborted=json.loads((W/'input/host_interruption/outcome.original.json').read_bytes());check(aborted['status']=='RUNNING' and aborted['actions']==[],'earlier interrupted receipt remains original UNKNOWN evidence')
 check(c.C['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'original resource limits unchanged')
 check((c.C['full_theorem_assertions'],c.C['definition_signatures'],c.C['axiom_endpoint_count'])==(4,0,4),'full4/no predicates scope unchanged')
except BaseException:error=traceback.format_exc()
files=sorted(p for p in W.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p not in [W/'readiness.json',W/'controls/manifest.json',W/'path_map.json'])
def rec(p):return dict(relative_path=str(p.relative_to(W)),**{k:c.pin(p)[k] for k in ['bytes','sha256','git_blob']})
report=dict(schema='p196.621.normalized-ram-readiness.v3',status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,providers=124,graph_count=125,full_theorems=4,predicates=0,new_planned_actions=4,native_actions=0,accepted_dependency_compilations=0,accepted_dependency_replays=0,ram_stage=str(c.R),persistent_evidence=str(c.E),checked_files=[rec(p) for p in files])
assert not (W/'readiness.json').exists();(W/'readiness.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['checks','checked_files']},indent=2))
if error:raise SystemExit(1)
