#!/usr/bin/env python3
from pathlib import Path
import hashlib,json
root=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-eleven-nine-peer156')
def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(s):
    b=s.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
cfg=json.loads((root/'configuration.json').read_text());raw=json.loads((root/'complete-inputs.json').read_text())['inputs'];code=(root/'review.py').read_text();repro=(root/'reproduce.py').read_text()
outs={k:(root/'current'/(k+'.json')).read_text() for k in ['audit','bindings','history','review']}
h={'schema':'Orbit.ElevenNinePeer.CompleteStandaloneHelpers.v1','reviewer':'/root/orbit_route','source_author':'/root/cap_analysis','runtime':'Python 3 standard library only','complete_python_source':code,'complete_reproduction_source':repro,'review_source_pin':pin(code),'reproduction_source_pin':pin(repro),'configuration':cfg,'input_pins':cfg['input_pins'],'output_pins':{k:pin(s) for k,s in outs.items()},'expected_independent_counts':json.loads(outs['audit'])['counts'],'entrypoint':'Execute complete_reproduction_source under a non-main module name, then call reproduce(raw_inputs, helpers, complete_expected_outputs). The result returns report, all four complete output strings, and all four complete current objects.','returned_object_fields':['complete_current_contract','complete_completed_closure','complete_native_bindings','complete_history'],'closed_author_reproduction_reused':pin(raw['author:reproduction']),'prohibitions':['No Lean/compiler/checker invocation.','No object decoding or encoding.','No parent or author reproduction invocation.','No network, run, ref, or canonical mutation.']}
(root/'helpers.json').write_text(enc(h));print(enc({'helpers':pin(enc(h)),'source':pin(code),'reproduction_source':pin(repro),'input_count':len(h['input_pins']),'output_count':len(h['output_pins'])}))
