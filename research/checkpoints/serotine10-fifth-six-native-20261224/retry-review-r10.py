from pathlib import Path
import ast,difflib,hashlib,json,re,zipfile
root=Path('/workspace/scratch/serotine18-fifth-six-candidate')
p=root/'research/checkpoints/serotine10-fifth-six-native-20261224'
attempt=p/'attempts/ci51683585321'
checks=[]
def ck(name,ok):
    checks.append({'check':name,'passed':bool(ok)})
    assert ok,name
sha=lambda b:hashlib.sha256(b).hexdigest()
delta=json.loads((root/'RETRY-DELTA.json').read_text())
ck('exact25frozenfiles',len(delta)==25)
for path,pin in delta.items():
    b=(root/path).read_bytes()
    ck('exactpin:'+path,len(b)==pin['bytes'] and sha(b)==pin['sha256'])
old=json.loads((attempt/'original-frozen-gate.json').read_text())
new=json.loads((p/'frozen-gate.json').read_text())
allowed={'status','restoration','modules','new_modules','controller_sha256','workflow_sha256','partial_compile_reuse','fresh_source_compilations_expected','actual_failure_source','actual_failure_carrier'}
ck('onlyapprovedfrozenfields',all(new.get(k)==old.get(k) for k in new.keys()|old.keys() if k not in allowed))
qn='P196.Actual196NongrowthAdjacency.Incoming10176NineFifth'
q17='P196.Actual196NongrowthAdjacency.Incoming10176SeventeenFifth'
for field in ['modules','new_modules']:
    ck('exactmodulemembership:'+field,set(new[field])==set(old[field]))
    for m in new[field]:
        expect=dict(old[field][m])
        if m==qn:expect.update(source_sha256='572016f6f4daf7e5d57a68e489dd685fb268648febba84dadec9e6752e46b0cd',source_bytes=7527)
        ck('exactmodulechange:'+field+':'+m,new[field][m]==expect)
ck('unchangedaccepted44andoriginal29',len(new['old_selected_modules'])==29 and new['original_ledger_sha256']==old['original_ledger_sha256'])
ck('original31selected169audit6types',new['module_count']==31 and new['endpoint_count']==169 and len(new['new_endpoints'])==6)
ck('exact2newreplays1newcompile',new['new_native_lean_modules']==2 and new['fresh_source_compilations_expected']==1)
for name in ['restore-original-products.py','run-intended-types.py']:
    ck('unchangedengine:'+name,(p/name).read_bytes()==(attempt/('original-'+name)).read_bytes())
for name,digest in new['controller_sha256'].items():ck('controllerpin:'+name,sha((p/name).read_bytes())==digest)
wf=(root/'.github/workflows/research-r10-prior10-verify.yml').read_text()
oldwf=(attempt/'original-workflow.yml').read_text()
insert1='      - name: Restore original compiled-only Q17 without accepting it\n        run: python3 research/checkpoints/serotine10-fifth-six-native-20261224/restore-partial-compile.py\n'
insert2='            ${{ runner.temp }}/r10-fifth-six-partial-compile/restore-receipt.json\n'
ck('only2workflowinsertions',wf.replace(insert1,'').replace(insert2,'')==oldwf)
ck('workflowpin',sha(wf.encode())==new['workflow_sha256'])
b=(p/'check-bound-products.py').read_text()
ck('beforechecksoriginal29ledger',"len(ledger)==29" in b and 'module not in ledger' in b)
ck('failureproofold44receiptbeforepartialfinalchecks',b.index("(out/'after-original-inputs.json').write_text")<b.index("assert partial_observed==partial_expected==before")<b.index("assert report['status']=='passed'")<b.index('assert len(ledger)==31'))
ck('partialsourcecompileforbidden',"(?:Building|Built)" in b and "q17_source_recompiled=False" in b)
for name in ['restore-partial-compile.py','check-bound-products.py']:ast.parse((p/name).read_text())
spec=new['partial_compile_reuse']
ck('immutableoriginalcarrier',spec['archive']['commit']=='a324fa9c53bf98609d02148fcf16a128c0043133' and new['actual_failure_source']=='52bc12d3b4c27c938ae6cc0d9f12dee2be9cb88b')
manifest=json.loads((p/'partial-compile-manifest.json').read_text())
ck('manifestpin',sha((p/'partial-compile-manifest.json').read_bytes())==spec['manifest_sha256'])
ck('exact8unacceptedproducts',len(manifest['files'])==8 and manifest['accepted_replay_key'] is None and manifest['ledger_modified'] is False)
ck('originalfirst2replaysfull6required',manifest['official_replays_still_required']==2 and manifest['full_imported_types_still_required']==6)
orig=Path('/tmp/p196-root10-fifth6-failed/original.zip').read_bytes()
ck('originalproviderzip',sha(orig)==manifest['artifact_sha256']==spec['archive']['sha256'] and len(orig)==manifest['artifact_bytes']==spec['archive']['bytes']==525532)
with zipfile.ZipFile('/tmp/p196-root10-fifth6-failed/original.zip') as z:
    ck('original58zipcrc',len(z.infolist())==58 and z.testzip() is None)
    for path,pin in manifest['files'].items():
        raw=z.read(pin['archive_member'])
        ck('actualpartial:'+path,len(raw)==pin['bytes'] and sha(raw)==pin['sha256'] and 'Incoming10176SeventeenFifth.' in path)
    oldsource=z.read('p196-algorithm/p196-algorithm/lean/P196/Actual196NongrowthAdjacency/Incoming10176NineFifth.lean').decode()
newsource=(p/'sources/Incoming10176NineFifth.lean.txt').read_text()
headers=lambda s:[m.groups() for m in re.finditer(r'^theorem (\w+)([\s\S]*?) := by\n',s,re.M)]
ck('full3publicpropositionsunchanged',headers(newsource)==headers(oldsource) and len(headers(newsource))==3)
ck('canonicalactualwrappersentirelyunchanged',newsource[newsource.index('/-- The same canonical1000'):]==oldsource[oldsource.index('/-- The same canonical1000'):])
ck('noadmittedtermsornewaxioms',re.search(r'\b(sorry|admit|axiom|native_decide)\b',newsource) is None)
for path in ['ImportedTypes.lean.txt','original-kernel-replay-ok.json']:
    original=Path('/tmp/p196-root10-fifth6-failed/extracted/p196-algorithm/p196-algorithm/research/checkpoints/serotine10-fifth-six-native-20261224')/path
    ck('byteexactoriginal:'+path,(p/path).read_bytes()==original.read_bytes())
receipt={'status':'INDEPENDENT_PARTIAL_RETRY_REVIEW_PASS_NATIVE_PENDING','assertions':len(checks),'checks':checks,'frozen_sha256':sha((p/'frozen-gate.json').read_bytes()),'source_repair_sha256':sha(newsource.encode()),'original_source':'52bc12d3b4c27c938ae6cc0d9f12dee2be9cb88b','original_failure_carrier':'a324fa9c53bf98609d02148fcf16a128c0043133','native_commands':0,'new_ledger_keys':0,'scope':'same2modules/full6;1newsourcecompile;2firstofficialreplays;44unchangedacceptedsets;29genuinekeys'}
(p/'retry-review-r10.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='checks'}))

