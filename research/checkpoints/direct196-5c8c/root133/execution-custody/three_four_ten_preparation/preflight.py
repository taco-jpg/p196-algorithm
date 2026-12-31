#!/usr/bin/env python3
"""Pure singleton readiness; no Lean/checker invocation."""
from pathlib import Path
import ast,json,sys,time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;sys.path.insert(0,str(W/'controls'));import common as m
rows=[];start=time.monotonic()
def need(ok,label):
 rows.append(dict(check=label,passed=bool(ok)))
 if not ok:raise RuntimeError(label)
m.need=need
try:
 m.check_inputs()
 need(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'new scope has no native attempt or registry')
 q=json.loads((W/'stage/restoration.json').read_bytes())
 need(q['status']=='EXACT129_PAIRS_PLUS_ONE_UNCOMPILED_SOURCE' and q['source_count']==130 and q['object_count']==129 and q['new_target_objects']==0 and q['native_actions']==0,'actual exact fresh RAM staging')
 runner=(W/'controls/run_pair.py').read_text();old=(W/'reference/runner.original.py').read_text()
 block=lambda s:s[s.index("     text=action('strict-build'"):s.index('    except BaseException')]
 need(block(runner)==block(old),'literal four-action and acceptance-registration block')
 common=(W/'controls/common.py').read_text();oldcommon=(W/'reference/common.original.py').read_text()
 need(common[common.index('def check_inputs('):]==oldcommon[oldcommon.index('def check_inputs('):],'literal shared input checks')
 need('for index in range(1):' in runner and 'verify_completed();check_inputs(completed)' in runner,'exact one unaccepted target')
 need(sum(t['full_theorem_assertions'] for t in m.C['targets'])==5 and sum(t['definition_signatures'] for t in m.C['targets'])==0 and sum(len(t['endpoints']) for t in m.C['targets'])==5,'full5 predicate0 endpoints5')
 for p in list((W/'controls').glob('*.py'))+list(W.glob('*.py')):ast.parse(p.read_text());need(True,'Python syntax '+str(p.relative_to(W)))
 status='PASS_NO_NATIVE'
except BaseException as e:
 rows.append(dict(check='terminal',passed=False,error=repr(e)));status='FAILED_PRESERVED_NO_NATIVE'
result=dict(schema='p196.saturated3410.singleton-readiness.v1',status=status,passed=sum(r['passed'] for r in rows),failed=sum(not r['passed'] for r in rows),checks=rows,seconds=time.monotonic()-start,native_actions=0,accepted_provider_replays=0)
attempt=W/f'readiness_attempt{len(list(W.glob("readiness_attempt*.json")))+1:02d}.json';attempt.write_text(json.dumps(result,indent=2)+'\n')
if status=='PASS_NO_NATIVE':(W/'readiness.json').write_bytes(attempt.read_bytes())
print(json.dumps({k:result[k] for k in ('status','passed','failed','seconds','native_actions')}))
if result['failed']:print(json.dumps(rows[-1]));raise SystemExit(1)
