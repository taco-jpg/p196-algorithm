import json, pathlib
from prepare import ROOT,pin,emit

raw=json.loads((ROOT/'complete-inputs.json').read_text())['inputs']
cfg=json.loads((ROOT/'configuration.json').read_text())
source=(ROOT/'review.py').read_text()
receipt=json.loads((ROOT/'independent002/receipt.json').read_text())
reproduce_source='''\n\ndef reproduce(raw, helper):
    checks=[]
    for role, expected in helper['configuration']['inputs'].items():
        checks.append({'name':'complete-input:'+role,'pass':pin(raw[role])==expected})
    result=review(raw,helper['configuration'])
    for name,expected in helper['expected']['outputs'].items():
        checks.append({'name':'complete-output:'+name,'pass':pin(result['outputs'][name])==expected})
    for name,expected in helper['expected']['objects'].items():
        checks.append({'name':'complete-returned-object:'+name,'pass':pin(emit(result['objects'][name]))==expected})
    checks.append({'name':'complete-eight-directions','pass':result['directions']==8})
    checks.append({'name':'independent-data-all-pass','pass':result['counts']['data_failed']==0 and result['counts']==helper['expected']['counts']})
    return {'checks':checks,'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),'result':result}
'''
helper={'schema':'p196.cap.eighteen-nongrowing.complete-independent-helper.v1','reviewer':'/root/cap_analysis','language':'Python3 pure DATA','source':source+reproduce_source,'configuration':cfg,'entrypoint':'reproduce(complete_raw_dictionary, helper)','expected':{'outputs':receipt['outputs'],'objects':receipt['complete_objects'],'counts':receipt['counts']},'returns':'Five complete peer output texts and eight full current API/closure/contract/history/native/parent/failure/transport objects.','native_invocations':0,'codec_invocations':0,'parent_reproductions':0,'author_reproduction_in_entrypoint':0}
path=ROOT/'helpers.json';assert not path.exists();path.write_text(emit(helper))
out=ROOT/'standalone001';assert not out.exists();out.mkdir()
(out/'intent.json').write_text(emit({'schema':'p196.cap.eighteen-nongrowing.standalone-intent.v1','helper':pin(path.read_bytes()),'inputs':cfg['inputs']}))
ns={'__name__':'cap_standalone_reproduction'};exec(compile(helper['source'],'complete-independent-helper','exec'),ns)
answer=ns['reproduce'](raw,helper)
checks=list(answer['checks'])
for name,text in answer['result']['outputs'].items():
    (out/name).write_text(text,encoding='utf-8')
    checks.append({'name':'saved-whole-output-byte-identity:'+name,'pass':text==(ROOT/'independent002'/name).read_text()})
for name,obj in answer['result']['objects'].items():(out/('returned-'+name+'.json')).write_text(emit(obj),encoding='utf-8')
repro={'schema':'p196.cap.eighteen-nongrowing.complete-independent-reproduction.v1','reviewer':'/root/cap_analysis','status':'PASS' if all(c['pass'] for c in checks) else 'FAIL','helper':pin(path.read_bytes()),'complete_input_roles':len(cfg['inputs']),'physical_input_identities':len({p['blob'] for p in cfg['inputs'].values()}),'whole_outputs':receipt['outputs'],'complete_returned_objects':receipt['complete_objects'],'directions':8,'standalone_checks':len(answer['checks']),'saved_output_comparisons':5,'checks':checks,'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),'counts':answer['result']['counts'],'separate_current_author_reproduction':pin(raw['peer:current-author-reproduction.json']),'parent_author_peer_reproductions':0,'native_invocations':0,'codec_invocations':0}
(ROOT/'reproduction.json').write_text(emit(repro));(out/'receipt.json').write_text(emit(repro))
print(emit({'status':repro['status'],'helper':pin(path.read_bytes()),'reproduction':pin(emit(repro)),'inputs':repro['complete_input_roles'],'physical_inputs':repro['physical_input_identities'],'outputs':len(receipt['outputs']),'objects':len(receipt['complete_objects']),'standalone':repro['standalone_checks'],'saved_comparisons':5,'passed':repro['passed'],'failed':repro['failed']}))
assert repro['failed']==0
