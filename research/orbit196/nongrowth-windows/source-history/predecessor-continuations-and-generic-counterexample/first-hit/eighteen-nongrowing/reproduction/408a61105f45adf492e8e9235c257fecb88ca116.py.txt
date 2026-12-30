import json, pathlib, traceback
from prepare import ROOT, pin, emit

out=ROOT/'independent002'
assert not out.exists(), 'Immutable peer attempt already exists'
out.mkdir()
source=(ROOT/'review.py').read_text();raw=json.loads((ROOT/'complete-inputs.json').read_text())['inputs'];cfg=json.loads((ROOT/'configuration.json').read_text())
(out/'review.py').write_text(source);(out/'configuration.json').write_text(emit(cfg))
(out/'intent.json').write_text(emit({'schema':'p196.cap.eighteen-nongrowing.independent-review-intent.v1','reviewer':'/root/cap_analysis','review_function':pin(source),'configuration':pin(emit(cfg)),'complete_inputs':{k:pin(v) for k,v in raw.items()},'native_invocations':0,'codec_invocations':0,'parent_reproductions':0}))
try:
    ns={'__name__':'cap_complete_independent_review'};exec(compile(source,'independent-review','exec'),ns)
    result=ns['review'](raw,cfg)
    for name,text in result['outputs'].items():(out/name).write_text(text,encoding='utf-8')
    receipt={'schema':'p196.cap.eighteen-nongrowing.independent-review-execution.v1','status':'PASS' if result['counts']['data_failed']==0 else 'FAIL','counts':result['counts'],'outputs':{k:pin(v) for k,v in result['outputs'].items()},'complete_objects':{k:pin(emit(v)) for k,v in result['objects'].items()},'directions':result['directions'],'native_invocations':0,'codec_invocations':0}
    (out/'receipt.json').write_text(emit(receipt))
    print(emit({'status':receipt['status'],'counts':receipt['counts'],'failures':[c for c in json.loads(result['outputs']['audit.json'])['checks'] if not c['pass']],'output_sizes':{k:pin(v)['bytes'] for k,v in result['outputs'].items()}}))
    assert receipt['status']=='PASS'
except Exception as exc:
    failure={'schema':'p196.cap.eighteen-nongrowing.independent-review-exception.v1','status':'EXCEPTION','exception':type(exc).__name__,'message':str(exc),'traceback':traceback.format_exc(),'source':pin(source),'configuration':pin(emit(cfg)),'candidate_changes':[],'native_invocations':0,'codec_invocations':0}
    (out/'exception.json').write_text(emit(failure));print(emit(failure));raise
