#!/usr/bin/env python3
from pathlib import Path
import json,runpy,sys,traceback
ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/cap-nine-eighteen-peer158')
ns=runpy.run_path(str(ROOT/'review_current.py'),run_name='cap_current_review_definitions')
raw=json.loads((ROOT/'complete-review-inputs.json').read_text())['inputs']
cfg=json.loads((ROOT/'configuration.json').read_text())
attempt=sys.argv[1]
dst=ROOT/attempt
dst.mkdir(exist_ok=False)
snapshot={'reviewer_source':ns['pin']((ROOT/'review_current.py').read_text()),'configuration':ns['pin']((ROOT/'configuration.json').read_text()),'input_roles':len(raw),'native_invocations':0,'codec_invocations':0}
(dst/'execution-inputs.json').write_text(ns['dump'](snapshot))
try:
 result=ns['review'](raw,cfg)
 for name,text in result['outputs'].items():(dst/name).write_text(text)
 expected={'outputs':{n:ns['pin'](t) for n,t in result['outputs'].items()},'objects':{n:ns['pin'](ns['dump'](v)) for n,v in result['objects'].items()}}
 (dst/'expected-reproduction.json').write_text(ns['dump'](expected))
 print(ns['dump']({'status':'PASS','counts':result['audit']['counts'],'outputs':expected['outputs'],'complete_objects':expected['objects']}).rstrip())
except BaseException as error:
 checks=[]
 trace=error.__traceback__
 while trace is not None:
  if 'checks' in trace.tb_frame.f_locals:checks=trace.tb_frame.f_locals['checks']
  trace=trace.tb_next
 failure={'schema':'NineEighteen158.CapIndependentAttemptFailure.v1','snapshot':snapshot,'error':str(error),'traceback':traceback.format_exc(),'complete_executed_checks':checks,'candidate_changes':0,'native_invocations':0,'codec_invocations':0}
 (dst/'failure.json').write_text(ns['dump'](failure))
 print(ns['dump']({'status':'FAILED_REVIEWER_ATTEMPT','error':str(error),'checks_executed':len(checks),'failure':ns['pin'](ns['dump'](failure))}).rstrip())
 raise
