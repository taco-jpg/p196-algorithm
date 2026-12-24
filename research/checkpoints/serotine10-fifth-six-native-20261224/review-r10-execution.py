from pathlib import Path
import ast,hashlib,json,re,zipfile
root=Path('/workspace/scratch/serotine18-fifth-six-candidate')
packet=root/'research/checkpoints/serotine10-fifth-six-native-20261224'
oldroot=Path('/workspace/scratch/serotine18-forward-four-candidate')
actual=Path('/tmp/p196-root10-forward4-accepted')
frozen=json.loads((packet/'frozen-gate.json').read_text())
delta=json.loads((root/'DELTA.json').read_text())
checks=[]
sha=lambda b:hashlib.sha256(b).hexdigest()
def ck(n,c):
 checks.append({'name':n,'passed':bool(c)})
 assert c,n
ck('exact final delta',sha((root/'DELTA.json').read_bytes()).startswith('8717409d'))
ck('exact38 paths',len(delta)==38)
for path,pin in delta.items():
 b=(root/path).read_bytes()
 ck('exact delta '+path,len(b)==pin['bytes'] and sha(b)==pin['sha256'])
for path in packet.glob('*.py'):
 ast.parse(path.read_text())
 ck('parse controller '+path.name,True)
ck('strict frozen source identity',sha((packet/'frozen-gate.json').read_bytes())=='389fae240311450f153ad60a853df853e4369f87dc2089e3c1345aad567304ef')
ck('original base',frozen['base_commit']=='d778ada7e587574e3da8f5d5f5486536941523aa')
ck('31 selected169 canonical audits',frozen['module_count']==31 and frozen['endpoint_count']==169)
ck('exact2fresh6types',frozen['new_native_lean_modules']==2 and frozen['new_official_replays_required']==2 and len(frozen['new_endpoints'])==6)
ck('44old29keys',frozen['inherited_original_product_sets']==44 and frozen['accepted_reused_keys_required']==29 and len(frozen['old_selected_modules'])==29)
ck('unchanged proof limits',frozen['native_budget_seconds']==1200 and frozen['lean_threads']==1 and frozen['address_space_kib']==8388608 and not frozen['main_activation'])
ck('unchanged verifier',frozen['unchanged_verifier_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9')
oldreg=json.loads((oldroot/'lean/registry.d/Actual196NongrowthAdjacency.json').read_text())['Actual196NongrowthAdjacency']
reg=json.loads((root/frozen['registry_target']).read_text())['Actual196NongrowthAdjacency']
for key in ['roots','modules','endpoints']:
 ck('original ordered '+key+' preserved',reg[key][:len(oldreg[key])]==oldreg[key])
for e,m in oldreg['endpoint_modules'].items():
 ck('original endpoint owner '+e,reg['endpoint_modules'][e]==m)
ck('onlytwo added modules',set(reg['modules'])-set(oldreg['modules'])==set(frozen['new_modules']))
ck('onlysix added endpoint names',set(reg['endpoints'])-set(oldreg['endpoints'])==set(frozen['new_endpoints']))
report=json.loads((actual/'extracted/_temp/r10-forward-four-evidence/verification.json').read_text())
ck('genuine accepted report source',report['status']=='passed' and report['source_commit']==frozen['base_commit'])
for m in frozen['old_selected_modules']:
 ck('old source bound actual report '+m,frozen['modules'][m]['source_sha256']==report['source_modules_sha256'][m])
ck('original29ledger bytes',(packet/'original-kernel-replay-ok.json').read_bytes()==(actual/'original-accepted-ledger.json').read_bytes())
ledger=json.loads((packet/'original-kernel-replay-ok.json').read_text())
ck('29 genuinekeys set',len(ledger)==29 and set(ledger)==set(frozen['old_selected_modules']))
for m in frozen['new_modules']:
 ck('no new acceptance key '+m,m not in ledger)
 r=frozen['new_modules'][m];src=(root/r['source_path']).read_bytes();snapshot=(root/r['snapshot']).read_bytes()
 ck('original source andsnapshot '+m,src==snapshot and len(src)==r['source_bytes'] and sha(src)==r['source_sha256'])
 audit=(packet/'audits'/((m.rsplit('.',1)[1])+'.lean.txt')).read_bytes()
 ck('originalfull3audit '+m,sha(audit)==r['original_audit_sha256'])
 ck('no missing proof placeholder '+m,not re.search(rb'\b(sorry|admit|axiom|native_decide)\b',src))
joined=(packet/'ImportedTypes.lean.txt').read_text()
ck('exact combined6audit',sha(joined.encode())=='0cb96d416cf150d36b4a13db733b1dd32d3e9f51d2389f48c2a842e8ffeb17e9')
ck('exact6examples',len(re.findall(r'^example\b',joined,re.M))==6)
ck('exact6axiomqueries',len(re.findall(r'^#print axioms ',joined,re.M))==6)
for m in frozen['new_modules']:
 body=(packet/'audits'/((m.rsplit('.',1)[1])+'.lean.txt')).read_text()
 body='\n'.join(x for x in body.splitlines() if not x.startswith('import ')).strip()
 ck('fulloriginal audit body retained '+m,body in joined)
for r,d in frozen['source_review_sha256'].items():
 ck('exact prior source review '+r,sha((packet/r).read_bytes())==d)
for prefix,local in [('additional','original-prior-acceptance.json'),('latest','original-latest-two-acceptance.json'),('forward','original-forward-acceptance.json')]:
 ck('original '+prefix+' receipt pin',sha((packet/local).read_bytes())==frozen[prefix+'_old_receipt_sha256'])
ck('prior distinct source5b698',frozen['additional_old_source_commit']=='5b69857c52c8db2f4f2c2d3213584dc55159f374')
ck('latest distinct sourcecdd4',frozen['latest_old_source_commit']=='cdd4ad43f56881510f3ae89f1a3ac06354bfc7c5')
ck('forward actual sourced778',frozen['forward_old_source_commit']==frozen['base_commit'])
ck('forward original receiptbytes',(packet/'original-forward-acceptance.json').read_bytes()==(actual/'independent-acceptance-r10.json').read_bytes())
manifest=json.loads((packet/'accepted-forward-products-manifest.json').read_text())
ck('forward exact16manifest',(packet/'accepted-forward-products-manifest.json').read_bytes()==(actual/'accepted-forward-four-products-manifest.json').read_bytes() and len(manifest)==16)
with zipfile.ZipFile(actual/'accepted-forward-four-products.zip') as z:
 ck('forward ZIPpin',sha((actual/'accepted-forward-four-products.zip').read_bytes())==frozen['forward_old_archive']['sha256'])
 ck('complete16 archive members',set(z.namelist())==set(manifest) and z.testzip() is None)
 for path,pin in manifest.items():
  b=z.read(path); original=actual/'extracted/p196-algorithm/p196-algorithm'/path
  ck('original accepted product '+path,b==original.read_bytes() and len(b)==pin['bytes'] and sha(b)==pin['sha256'])
for name,pin in frozen['controller_sha256'].items():
 ck('controller pin '+name,sha((packet/name).read_bytes())==pin)
binder=(packet/'check-bound-products.py').read_text()
ck('old44 after receipt before successonly31key',binder.index("(out/'after-original-inputs.json').write_text")<binder.index("assert len(ledger)==31"))
ck('old44 after receipt before report success',binder.index("(out/'after-original-inputs.json').write_text")<binder.index("assert report['status']=='passed'"))
ck('old source commit not incorrectly newbase',"latest['source_commit']==frozen['latest_old_source_commit']==frozen['base_commit']" not in binder)
runner=(packet/'run-intended-types.py').read_text()
ck('combined native budget retained',"remaining=1200-" in runner)
ck('strict warning flags retained',all(x in runner for x in ['-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']))
workflow=(root/'.github/workflows/research-r10-prior10-verify.yml').read_text()
ck('exact workflowpin',sha(workflow.encode())==frozen['workflow_sha256'])
ck('samefinite rootbranch','branches: [research/serotine10-prior10-nine-verify-20261224]' in workflow)
ck('same native concurrency','group: p196-r10-prior10-frozen-nine' in workflow and 'cancel-in-progress: false' in workflow)
ck('actual bounded native command','timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT"' in workflow and 'ulimit -v 8388608' in workflow)
result={'status':'INDEPENDENT_SOURCE_CONTROLLER_INPUT_REVIEW_PASS_NATIVE_PENDING','assertions':len(checks),'checks':checks,'source_base':frozen['base_commit'],'frozen_sha256':sha((packet/'frozen-gate.json').read_bytes()),'native_commands':0,'ref_mutations':0,'scope':'exact2new modules/6fulltypes;31selected/169audits;44oldproductsets;29 genuine reusedkeys'}
(packet/'review-r10-execution.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='checks'}))

