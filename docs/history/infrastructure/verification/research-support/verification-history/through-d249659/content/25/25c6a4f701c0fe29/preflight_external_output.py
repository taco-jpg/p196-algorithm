#!/usr/bin/env python3
"""Read-only exact input and reviewed-contract checks; no native tools."""
from pathlib import Path
import ast,hashlib,json,sys,time
sys.dont_write_bytecode=True
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-remaining-three-native-v3');OUT=Path('/workspace/library-files/p196-root126-exact-context-recovery-5c8c105226cc/fresh_readiness');sys.path.insert(0,str(W/'controls'));import common as m
rows=[];start=time.monotonic()
def need(ok,label):
 rows.append(dict(check=label,passed=bool(ok)))
 if not ok:raise RuntimeError(label)
m.need=need
try:
 m.check_inputs()
 need(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'new context has no native attempt/acceptance')
 restoration=json.loads((W/'stage/restoration.json').read_bytes())
 need(restoration['status']=='EXACT132_PAIRS_PLUS_THREE_UNCOMPILED_SOURCES' and restoration['source_count']==135 and restoration['object_count']==132 and restoration['new_target_objects']==0 and restoration['native_actions']==0,'exact fresh RAM restoration')
 runner=(W/'controls/run_pair.py').read_text();old=(W/'reference/runner.original.py').read_text()
 block=lambda s:s[s.index("     text=action('strict-build'"):s.index('    except BaseException')]
 need(block(runner)==block(old),'literal four-action and registration block')
 common=(W/'controls/common.py').read_text();oldcommon=(W/'reference/common.original.py').read_text()
 need(common[common.index('def check_inputs('):]==oldcommon[oldcommon.index('def check_inputs('):],'literal shared input checks')
 for p in list((W/'controls').glob('*.py'))+list((W/'hosted').glob('*.py'))+list(W.glob('*.py')):ast.parse(p.read_text());need(True,'Python syntax '+str(p.relative_to(W)))
 need('for index in range(3):' in runner and 'verify_completed();check_inputs(completed)' in runner,'sequential actual acceptance before each next target')
 need(sum(t['full_theorem_assertions'] for t in m.C['targets'])==3 and sum(t['definition_signatures'] for t in m.C['targets'])==3 and sum(len(t['endpoints']) for t in m.C['targets'])==6,'full3/three predicates/six endpoint totals')
 status='PASS_NO_NATIVE'
except BaseException as e:
 rows.append(dict(check='terminal',passed=False,error=repr(e)));status='FAILED_PRESERVED_NO_NATIVE'
result=dict(schema='p196.next687.local-readiness.v1',status=status,passed=sum(x['passed'] for x in rows),failed=sum(not x['passed'] for x in rows),checks=rows,seconds=time.monotonic()-start,native_actions=0,accepted_provider_replays=0)
prior=list(OUT.glob('readiness_attempt*.json'));attempt=OUT/f'readiness_attempt{len(prior)+1:02d}.json';attempt.write_text(json.dumps(result,indent=2)+'\n')
if status=='PASS_NO_NATIVE':(OUT/'readiness.json').write_bytes(attempt.read_bytes())
print(json.dumps({k:result[k] for k in ('status','passed','failed','seconds','native_actions')}))
if result['failed']:print(json.dumps(rows[-1]));raise SystemExit(1)
