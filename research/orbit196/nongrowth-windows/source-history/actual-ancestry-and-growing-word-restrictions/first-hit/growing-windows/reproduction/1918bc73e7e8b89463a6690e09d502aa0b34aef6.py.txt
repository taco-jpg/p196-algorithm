#!/usr/bin/env python3
from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(t):
 b=t.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
cfg=json.loads((p/'configuration.json').read_text());src=(p/'build.py').read_text();r=(p/'reproduce.py').read_text();roles=['current_source','complete_API','complete_contract','current_closure','complete_history','complete_delta','native_bindings','scope','audit'];outs={k:(p/(k+('.lean' if k=='current_source' else '.json'))).read_text() for k in roles}
h={'schema':'Orbit.GrowingWindows.CompleteStandaloneAuthorHelpers.v1','author':'/root/orbit_route','module':cfg['module'],'runtime':'Python 3 standard library only','complete_python_source':src,'complete_reproduction_source':r,'source_script':pin(src),'reproduction_script':pin(r),'configuration':cfg,'input_pins':cfg['input_pins'],'output_pins':{k:pin(t) for k,t in outs.items()},'entrypoint':'Execute complete_reproduction_source with a non-main module name, then call reproduce(raw_inputs, helpers, complete_expected_outputs). It returns report, nine complete output strings and four complete current objects. The build-only entry is build(raw_inputs, helpers.configuration) from complete_python_source.','returned_objects':['complete_API','complete_contract','current_closure','native_bindings'],'proofs_codecs_network':'NONE: pure metadata construction and exact whole-text comparison only.'}
(p/'helpers.json').write_text(enc(h));print(enc({'helpers':pin(enc(h)),'source':pin(src),'reproduction_source':pin(r),'inputs':len(cfg['input_pins']),'outputs':len(outs)}))
