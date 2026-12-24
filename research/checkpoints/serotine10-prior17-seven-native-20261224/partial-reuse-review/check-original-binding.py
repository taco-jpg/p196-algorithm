from pathlib import Path
import ast,hashlib,json,re,zipfile
root=Path('/workspace/scratch/serotine18-prior17-seven-partial-retry')
old=Path('/workspace/scratch/serotine18-prior17-seven-candidate')
rel=Path('research/checkpoints/serotine10-prior17-seven-native-20261224')
p=root/rel;o=old/rel
sha=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def ck(label,condition):
    assert condition,label
    checks.append(label)
f=json.loads((p/'frozen-gate.json').read_text());original=json.loads((o/'frozen-gate.json').read_text())
part=json.loads((p/'partial-compile-original-parts.json').read_text())
manifest=json.loads((p/'partial-compile-products-manifest.json').read_text())
archive=Path('/tmp/p196-root10-seven-failure1/original.zip').read_bytes()
ck('original706489B artifact',len(archive)==706489 and sha(archive)==part['archive_sha256']=='6b511d103b6ee6e467a6605b578db5564a878ded4f0124e1203ed93dfe83695b')
offset=0
for row in part['parts']:
    b=archive[offset:offset+row['bytes']];offset+=row['bytes']
    ck(row['name']+' originalSHA256',sha(b)==row['sha256'])
    ck(row['name']+' originalGitBlob',hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==row['git_blob'])
ck('four actual parts exhaust original',offset==len(archive) and len(part['parts'])==4)
with zipfile.ZipFile('/tmp/p196-root10-seven-failure1/original.zip') as z:
    ck('original47 unique members',len(z.namelist())==len(set(z.namelist()))==47 and z.testzip() is None)
    ck('exact eight partial products',len(manifest)==8)
    for name,pin in manifest.items():
        b=z.read(pin['artifact_member'])
        ck(name+' original compiled binding',len(b)==pin['bytes'] and sha(b)==pin['sha256'])
        if name.endswith('.lean'):ck('unchanged actual partial source',b==(root/name).read_bytes())
ck('partial objectb1c62f7f',manifest['lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/PriorSeventeenThird.olean']['sha256']=='b1c62f7f2cda803ec1fd757932a0f215770ed5a286860e d8932585106e7905d3'.replace(' ',''))
ck('real immutable carrier',f['partial_compile']['carrier_commit']=='ad223229fe7729ecac7c1926bda7a65e8e5e3118')
ck('compiled only never accepted',f['partial_compile']['status']=='COMPILED_ONLY_NOT_ACCEPTED' and f['partial_compile']['new_acceptance_keys']==0)
for k in ['base_commit','registry_target','registry_sha256','unchanged_verifier_sha256','original_ledger_sha256','original_ledger_bytes','old_selected_modules','new_endpoints','module_count','endpoint_count','new_native_lean_modules','new_official_replays_required','intended_audit','native_budget_seconds','lean_threads','address_space_kib','main_activation']:
    ck('unchanged '+k,f[k]==original[k])
for table in ['modules','new_modules']:
    for name,row in original[table].items():
        new=f[table][name]
        if name.endswith('.SevenHeadPredecessors'):
            ck(table+' only two SevenHead source fields changed',{k:v for k,v in row.items() if k not in ['source_sha256','source_bytes']}=={k:v for k,v in new.items() if k not in ['source_sha256','source_bytes']})
        else:ck(table+' unchanged '+name,new==row)
ck('two fresh replays seven full types',f['new_official_replays_required']==2 and len(f['new_endpoints'])==7 and f['intended_audit']['example_count']==9)
ck('all old ledger bytes unchanged',(p/'original-kernel-replay-ok.json').read_bytes()==(o/'original-kernel-replay-ok.json').read_bytes() and sha((p/'original-kernel-replay-ok.json').read_bytes())==f['original_ledger_sha256'])
ck('actual25 old keys',len(json.loads((p/'original-kernel-replay-ok.json').read_text()))==25)
for key in ['manifest','parts']:
    ck('partial '+key+' pin',sha((root/f['partial_compile'][key+'_path']).read_bytes())==f['partial_compile'][key+'_sha256'])
for n,digest in f['controller_sha256'].items():
    ast.parse((p/n).read_text())
    ck(n+' actual helper pin',sha((p/n).read_bytes())==digest)
ck('unchanged original restoration',(p/'restore-original-products.py').read_bytes()==(o/'restore-original-products.py').read_bytes())
ck('unchanged seven type runner',(p/'run-intended-types.py').read_bytes()==(o/'run-intended-types.py').read_bytes())
ck('unchanged original full seven type source',(p/'ImportedTypes.lean.txt').read_bytes()==(o/'ImportedTypes.lean.txt').read_bytes())
b=(p/'check-bound-products.py').read_text();ob=(o/'check-bound-products.py').read_text()
ck('old40 verification block byte-identical',b[b.index('extra_raw='):b.index("result={'status'")]==ob[ob.index('extra_raw='):ob.index("result={'status'")])
ck('canonical replay and fulltype acceptance block byte-identical',b[b.index('    report_bytes='):]==ob[ob.index('    report_bytes='):])
ck('explicit partial before/after equality',"assert result['compiled_only_inputs']==before['compiled_only_inputs']" in b)
ck('SevenHead object absence remains',"else:\n            assert not (root/('lean/.lake/build/lib/lean/'+stem+'.olean')).exists()" in b)
h=(p/'restore-partial-compile.py').read_text()
calls=[c for c in ast.walk(ast.parse(h)) if isinstance(c,ast.Call) and isinstance(c.func,ast.Attribute) and isinstance(c.func.value,ast.Name) and c.func.value.id=='subprocess']
ck('only three git subprocess sites',len(calls)==3 and all(isinstance(c.args[0],ast.List) and isinstance(c.args[0].elts[0],ast.Constant) and c.args[0].elts[0].value=='git' for c in calls))
ck('no ledger write and byte equality after',"assert ledger_path.read_bytes()==ledger_before" in h and "ledger_path.write" not in h)
ck('restore exactly original source and companions',"assert set(manifest)==expected and len(manifest)==8" in h)
w=(root/'.github/workflows/research-r10-prior10-verify.yml').read_text()
ck('workflow bound',sha(w.encode())==f['workflow_sha256'])
ck('one same finite branch','branches: [research/serotine10-prior10-nine-verify-20261224]' in w)
ck('original canonical command retained','timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT"' in w)
ck('restore before bind',w.index('restore-partial-compile.py')<w.index('run: python3 '+str(rel)+'/check-bound-products.py'))
ck('original partial receipt retained','r10-prior17-seven-partial-reuse/restore-receipt.json' in w)
ck('two sources still unaccepted',all(not r['previously_accepted'] for r in f['new_modules'].values()))
seven=f['new_modules']['P196.Actual196NongrowthAdjacency.SevenHeadPredecessors']
ck('new repaired SevenHead d0dd9440',seven['source_sha256']=='d0dd1c3712e539ae2c6858b025ef58eb57706876e7dc7c5d633924b3137f5627' and seven['source_bytes']==9440)
ck('active and snapshot exact repaired bytes',(root/seven['source_path']).read_bytes()==(root/seven['snapshot']).read_bytes() and sha((root/seven['source_path']).read_bytes())==seven['source_sha256'])
receipt={'status':'STATIC_AND_ORIGINAL_ARTIFACT_BINDING_PASS_NOT_NATIVE_ACCEPTANCE','assertions':len(checks),'checks':checks,'original_failed_source':'cb2499b6703041bdfe5659f993ed99b2c9694aaa','failure_carrier':f['partial_compile']['carrier_commit'],'original_artifact_sha256':sha(archive),'original_products':manifest,'new_native_processes':0,'git_ref_writes':0,'official_replays_still_required':2,'full_intended_types_still_required':7,'old_ledger_entries':25}
out=p/'partial-reuse-review/static-original-binding.json'
out.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'assertions':len(checks),'receipt_sha256':sha(out.read_bytes()),'receipt_bytes':out.stat().st_size,'native_processes':0}))
