import pathlib,json,ast,hashlib,re,zipfile
r=pathlib.Path('/workspace/scratch/serotine18-fifth-six-candidate')
p=r/'research/checkpoints/serotine10-fifth-six-native-20261224'
a=p/'attempts/ci51683585321'
f=json.loads((p/'frozen-gate.json').read_text())
o=json.loads((a/'original-frozen-gate.json').read_text())
checks=[]
def ck(n,c):
 assert c,n
 checks.append(n)
for key in ['base_commit','old_selected_modules','new_endpoints','original_ledger_sha256','original_ledger_bytes','intended_audit','registry_sha256','unchanged_verifier_sha256','module_count','endpoint_count','new_official_replays_required','accepted_reused_keys_required','inherited_original_product_sets']:
 ck('unchanged '+key,f[key]==o[key])
for m in f['old_selected_modules']:ck('unchanged accepted '+m,f['modules'][m]==o['modules'][m])
q='P196.Actual196NongrowthAdjacency.Incoming10176NineFifth'
s='P196.Actual196NongrowthAdjacency.Incoming10176SeventeenFifth'
ck('Q17 source and audit descriptor unchanged',f['new_modules'][s]==o['new_modules'][s])
ck('only Q9 source hash and size changed',set(k for k in f['new_modules'][q] if f['new_modules'][q][k]!=o['new_modules'][q][k])=={'source_sha256','source_bytes'})
ck('full6 snapshot remains exact',hashlib.sha256((r/f['intended_audit']['snapshot']).read_bytes()).hexdigest()==f['intended_audit']['source_sha256'])
for n in ['restore-original-products.py','run-intended-types.py']:ck(n+' executable unchanged',(p/n).read_bytes()==(a/('original-'+n)).read_bytes())
for n in ['restore-partial-compile.py','check-bound-products.py']:
 ast.parse((p/n).read_text())
 ck(n+' AST and pin',hashlib.sha256((p/n).read_bytes()).hexdigest()==f['controller_sha256'][n])
ck('workflow pin',hashlib.sha256((r/'.github/workflows/research-r10-prior10-verify.yml').read_bytes()).hexdigest()==f['workflow_sha256'])
checker=(p/'check-bound-products.py').read_text()
ck('old44 after receipt precedes new success assertions',checker.index("(out/'after-original-inputs.json').write_text")<checker.index("assert partial_observed==partial_expected==before")<checker.index("assert report['status']=='passed'")<checker.index('assert len(ledger)==31'))
z=zipfile.ZipFile('/tmp/p196-root10-fifth6-failed/original.zip')
m=json.loads((p/'partial-compile-manifest.json').read_text())
ck('exact8 original partial products',len(m['files'])==8)
for path,pin in m['files'].items():
 b=z.read(pin['archive_member'])
 ck(path,len(b)==pin['bytes'] and hashlib.sha256(b).hexdigest()==pin['sha256'])
ck('no partial acceptance key',m['accepted_replay_key'] is None and m['ledger_modified']==False)
ck('real original29 ledger untouched',hashlib.sha256((p/'original-kernel-replay-ok.json').read_bytes()).hexdigest()==f['original_ledger_sha256'] and len(json.loads((p/'original-kernel-replay-ok.json').read_text()))==29)
published=json.loads((a/'original-published-q17-manifest.json').read_text())
ck('published partial status and no key',published['canonical_replay_key'] is None and not published['official_replay_completed'] and not published['full_intended_type_audit_completed'])
ck('published original failure ZIP identity',published['original_archive_sha256']==m['artifact_sha256'] and published['original_archive_bytes']==m['artifact_bytes'] and published['source_commit']==m['source_commit'])
ck('published exact eight paths',set(published['files'])==set(m['files']))
for path,pin in m['files'].items():
 pub=published['files'][path]
 ck('published manifest '+path,pub['bytes']==pin['bytes'] and pub['sha256']==pin['sha256'] and pub['original_member']==pin['archive_member'])
ck('actual immutable failure carrier configured',f['partial_compile_reuse']['archive']['commit']=='a324fa9c53bf98609d02148fcf16a128c0043133' and f['partial_compile_reuse']['archive']['path'].endswith('/ci51683585321/original.zip'))
carrier=f['partial_compile_reuse']['archive']['commit']
out={'status':'BOUNDED_STATIC_RETRY_INPUTS_PASS','assertions':len(checks),'checks':checks,'new_native_invocations':0,'partial_carrier':carrier,'carrier_ready':bool(re.fullmatch('[0-9a-f]{40}',carrier))}
(a/'partial-retry-static.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'assertions':len(checks),'new_native_invocations':0,'carrier_ready':out['carrier_ready']}))

