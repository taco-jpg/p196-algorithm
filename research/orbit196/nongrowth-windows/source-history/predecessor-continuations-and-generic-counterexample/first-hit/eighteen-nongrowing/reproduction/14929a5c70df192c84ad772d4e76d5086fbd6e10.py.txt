import ast, json, pathlib
from prepare import pin, emit, ROOT

dest=ROOT/'author-reproduction001'
assert not dest.exists(), 'Current author reproduction already has an immutable attempt directory'
dest.mkdir()
raw=json.loads((ROOT/'complete-inputs.json').read_text())['inputs']
h=json.loads(raw['author:helpers.json'])
ordered={role:raw[role] for role in h['configuration']['inputs']}
checks=[]
for role,expected in h['configuration']['inputs'].items():
    checks.append({'name':'input:'+role,'pass':pin(ordered[role])==expected})
tree=ast.parse(h['source'])
assert all(isinstance(n,(ast.Import,ast.ImportFrom,ast.FunctionDef)) for n in tree.body)
assert {alias.name for n in tree.body if isinstance(n,ast.Import) for alias in n.names}=={'hashlib','json','re'}
(dest/'intent.json').write_text(emit({'schema':'p196.cap.eighteen-nongrowing.current-author-reproduction-intent.v1','helpers':pin(raw['author:helpers.json']),'inputs':{k:pin(v) for k,v in ordered.items()},'scope':'ONE_CURRENT_AUTHOR_PURE_DATA_BUILD_NO_PARENT_NATIVE_CODEC_REPETITION'}))
ns={'__name__':'cap_current_author_reproduction'}
exec(compile(h['source'],'published-author-helper','exec'),ns)
outputs=ns['build'](ordered,h['configuration'])
assert list(outputs)==list(h['expected_whole_outputs'])
for name,text in outputs.items():
    (dest/name).write_text(text,encoding='utf-8')
    checks.append({'name':'expected-whole-output:'+name,'pass':pin(text)==h['expected_whole_outputs'][name]})
    checks.append({'name':'saved-whole-text:'+name,'pass':text==raw['author-output:'+name]})
audit=json.loads(outputs['audit.json'])
receipt={'schema':'p196.cap.eighteen-nongrowing.current-author-reproduction.v1','reviewer':'/root/cap_analysis','status':'PASS' if all(x['pass'] for x in checks) else 'FAIL','helper':pin(raw['author:helpers.json']),'inputs':len(ordered),'outputs':{k:pin(v) for k,v in outputs.items()},'original_author_checks':45+8,'saved_output_comparisons':8,'checks':checks,'passed':sum(x['pass'] for x in checks),'failed':sum(not x['pass'] for x in checks),'author_DATA':audit['passed'],'author_failed':audit['failed'],'native_invocations':0,'codec_invocations':0,'parent_reproductions':0}
(dest/'receipt.json').write_text(emit(receipt),encoding='utf-8')
print(emit({k:v for k,v in receipt.items() if k not in ['checks','outputs']}))
assert receipt['failed']==0 and receipt['author_failed']==0
