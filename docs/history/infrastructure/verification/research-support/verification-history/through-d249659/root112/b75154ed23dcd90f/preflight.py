#!/usr/bin/env python3
"""Read-only exact input and reviewed-contract checks; no native tools."""
from pathlib import Path
import ast,hashlib,json,sys,time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;sys.path.insert(0,str(W/'controls'));import common as m
rows=[];start=time.monotonic()
def need(ok,label):
 rows.append(dict(check=label,passed=bool(ok)))
 if not ok:raise RuntimeError(label)
m.need=need
try:
 m.check_inputs()
 need(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'new context has no native attempt/acceptance')
 restoration=json.loads((W/'stage/restoration.json').read_bytes())
 need(restoration['status']=='EXACT127_PAIRS_PLUS_SIX_UNCOMPILED_SOURCES' and restoration['source_count']==133 and restoration['object_count']==127 and restoration['new_target_objects']==0 and restoration['native_actions']==0,'exact fresh RAM restoration')
 runner=(W/'controls/run_six_continuations.py').read_text();old=(W/'reference/runner.original.py').read_text()
 block=lambda s:s[s.index("     text=action('strict-build'"):s.index('    except BaseException')]
 need(block(runner)==block(old),'literal four-action and registration block')
 common=(W/'controls/common.py').read_text();oldcommon=(W/'reference/common.original.py').read_text()
 need(common[common.index('def check_inputs('):]==oldcommon[oldcommon.index('def check_inputs('):],'literal shared input checks')
 for p in (W/'controls').glob('*.py'):ast.parse(p.read_text());need(True,'Python syntax '+p.name)
 need('for index in range(6):' in runner and 'verify_completed();check_inputs(completed)' in runner,'sequential actual acceptance before each next target')
 need(sum(t['full_theorem_assertions'] for t in m.C['targets'])==13 and sum(t['definition_signatures'] for t in m.C['targets'])==4 and sum(len(t['endpoints']) for t in m.C['targets'])==17,'full13/four predicates/17 endpoint totals')
 status='PASS_NO_NATIVE'
except BaseException as e:
 rows.append(dict(check='terminal',passed=False,error=repr(e)));status='FAILED_PRESERVED_NO_NATIVE'
result=dict(schema='p196.six-continuations.readiness.v1',status=status,passed=sum(x['passed'] for x in rows),failed=sum(not x['passed'] for x in rows),checks=rows,seconds=time.monotonic()-start,native_actions=0,accepted_provider_replays=0)
prior=list(W.glob('readiness_attempt*.json'));attempt=W/f'readiness_attempt{len(prior)+1:02d}.json';attempt.write_text(json.dumps(result,indent=2)+'\n')
if status=='PASS_NO_NATIVE':(W/'readiness.json').write_bytes(attempt.read_bytes())
print(json.dumps({k:result[k] for k in ('status','passed','failed','seconds','native_actions')}))
if result['failed']:print(json.dumps(rows[-1]));raise SystemExit(1)
