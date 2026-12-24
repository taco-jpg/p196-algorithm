from pathlib import Path
import ast,hashlib,json,zipfile,re
root=Path('/workspace/scratch/serotine18-forward-four-candidate')
packet=root/'research/checkpoints/serotine10-forward-four-native-20261224'
original=Path('/tmp/p196-root10-seven-accepted/extracted/p196-algorithm/p196-algorithm')
sha=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def ck(name,value):
 assert value,name
 checks.append(name)
delta=json.loads((root/'DELTA.json').read_text())
ck('35 exact author delta paths',len(delta)==35)
for p,pin in delta.items():
 b=(root/p).read_bytes();ck('exact staged file '+p,len(b)==pin['bytes'] and sha(b)==pin['sha256'])
f=json.loads((packet/'frozen-gate.json').read_text())
ck('final frozen1aba3abc',sha((packet/'frozen-gate.json').read_bytes())=='1aba3abc4558a822c9b0718c5fce53281f6c9d6582afc127445cece7c2bcfc2e')
ck('original native base',f['base_commit']=='cdd4ad43f56881510f3ae89f1a3ac06354bfc7c5')
ck('same unchanged verifier',f['unchanged_verifier_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9')
ck('native budget unchanged',f['native_budget_seconds']==1200 and f['lean_threads']==1 and f['address_space_kib']==8388608)
ck('exact target counts',f['module_count']==29 and f['endpoint_count']==163 and f['new_native_lean_modules']==2 and f['new_official_replays_required']==2 and f['accepted_reused_keys_required']==27 and f['inherited_original_product_sets']==42)
for name,h in f['controller_sha256'].items():
 ck('pinned controller '+name,sha((packet/name).read_bytes())==h);ast.parse((packet/name).read_text());ck('Python parses '+name,True)
old=json.loads((original/'lean/registry.d/Actual196NongrowthAdjacency.json').read_text())['Actual196NongrowthAdjacency']
new=json.loads((root/'lean/registry.d/Actual196NongrowthAdjacency.json').read_text())['Actual196NongrowthAdjacency']
for key in ['id','title']:ck('registry identity '+key,old[key]==new[key])
ck('scope preserves old explanation',new['scope'].startswith(old['scope']))
for key,added in [('modules',2),('roots',2),('endpoints',4)]:
 ck('original ordered '+key,new[key][:len(old[key])]==old[key])
 ck('exact added '+key,len(new[key])==len(old[key])+added)
for e,m in old['endpoint_modules'].items():ck('old endpoint owner '+e,new['endpoint_modules'][e]==m)
ck('new module inventory',new['modules'][len(old['modules']):]==list(f['new_modules']))
ck('new endpoint inventory',new['endpoints'][len(old['endpoints']):]==f['new_endpoints'])
ck('all endpoint mappings',set(new['endpoint_modules'])==set(new['endpoints']))
report=json.loads(Path('/tmp/p196-root10-seven-accepted/extracted/_temp/r10-prior17-seven-evidence/verification.json').read_text())
for m in f['old_selected_modules']:ck('exact accepted old source '+m,f['modules'][m]['source_sha256']==report['source_modules_sha256'][m])
for m,row in f['new_modules'].items():
 b=(root/row['source_path']).read_bytes();ck('source and snapshot '+m,b==(root/row['snapshot']).read_bytes() and sha(b)==row['source_sha256'])
 ck('new module not preaccepted '+m,row['previously_accepted'] is False)
 oldaudit=(packet/'audits'/(m.rsplit('.',1)[1]+'.lean.txt')).read_bytes();ck('original full audit '+m,sha(oldaudit)==row['original_audit_sha256'])
def body(text):
 return ''.join(line+'\n' for line in text.splitlines() if line.strip() and not line.startswith('import '))
combined=(packet/'ImportedTypes.lean.txt').read_text()
ck('all original type bodies preserved',body(combined)==body((packet/'audits/Incoming10176Fourth.lean.txt').read_text())+body((packet/'audits/Incoming10176FourthCuts.lean.txt').read_text()))
ck('exact4 full examples',len(re.findall(r'(?m)^example\b',combined))==4)
ck('exact4 axiom queries',len(re.findall(r'(?m)^#print axioms ',combined))==4)
ledger=(packet/'original-kernel-replay-ok.json').read_bytes();actual=(original/'lean/.lake/kernel-replay-ok.json').read_bytes()
ck('genuine original27 ledger bytes',ledger==actual and len(json.loads(ledger))==27 and sha(ledger)==f['original_ledger_sha256'])
ck('complete old selected ledger set',set(json.loads(ledger))==set(f['old_selected_modules']))
ck('latest original acceptance bytes',(packet/'original-latest-two-acceptance.json').read_bytes()==Path('/tmp/p196-root10-seven-accepted/independent-acceptance-r10.json').read_bytes())
archive=(root/'original-latest-two-products.zip').read_bytes()
ck('complete original accepted pair ZIP',len(archive)==535274 and sha(archive)==f['latest_old_archive']['sha256']=='8f1e6a967da8a0ee966c9e05bd8d4686f7426361c2baa9ac07b1ad9c14e1006c')
man=json.loads((packet/'accepted-latest-two-products-manifest.json').read_text())
with zipfile.ZipFile(__import__('io').BytesIO(archive)) as z:
 ck('complete unique16 product members',len(z.namelist())==len(set(z.namelist()))==len(man)==16 and set(z.namelist())==set(man) and z.testzip() is None)
 for p,pin in man.items():
  b=z.read(p);ck('original product '+p,len(b)==pin['bytes'] and sha(b)==pin['sha256'])
ck('honest prior accepted source',f['additional_old_source_commit']=='5b69857c52c8db2f4f2c2d3213584dc55159f374')
ck('honest latest accepted source',f['latest_old_source_commit']==f['base_commit'])
checker=(packet/'check-bound-products.py').read_text();after=checker[checker.index('if after:'):]
ck('failure preserves original42 after-receipt first',after.index("(out/'after-original-inputs.json').write_text")<after.index("assert report['status']=='passed'")<after.index('assert len(ledger)==29'))
workflow=(root/'.github/workflows/research-r10-prior10-verify.yml').read_text()
ck('same finite route', 'branches: [research/serotine10-prior10-nine-verify-20261224]' in workflow)
ck('same concurrency', 'group: p196-r10-prior10-frozen-nine' in workflow)
ck('actual unchanged verifier invocation','timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT"' in workflow)
r={'status':'PASS_INDEPENDENT_FROZEN_FORWARD4_EXECUTION_REVIEW','reviewer':10,'native_commands':0,'assertions':len(checks),'checks':checks,'candidate_parent':'780610e48d1255b2c1ae6b5251b7bd668ab70b2b','native_base':f['base_commit'],'frozen_sha256':sha((packet/'frozen-gate.json').read_bytes()),'workflow_sha256':sha((root/'.github/workflows/research-r10-prior10-verify.yml').read_bytes()),'source_hashes':{m:x['source_sha256'] for m,x in f['new_modules'].items()},'selected_modules':29,'canonical_endpoint_audits':163,'fresh_official_replays':2,'genuine_reused_keys':27,'old_product_sets':42,'new_full_types':4,'acceptance_pending':True}
(packet/'review-r10-execution.json').write_text(json.dumps(r,indent=2)+'\n')
(packet/'review-r10-execution.md').write_text("""# Independent review of the original forward fourth/cut verification

This review binds the final frozen1aba3abc, corrected checker4dec764b, workflow449d4297, and the original f06c7568/e6b94868 sources. Both original full audit bodies remain exact and appear in order in the combined four-type audit.

The complete restore helper, before/after binder, strict type runner, full workflow, and their deltas were read. The next base is the actual accepted cdd4 source. The original priorClock acceptance keeps its real5b698 source; the latest accepted pair keeps its realcdd4 source. The genuine27-key ledger is copied byte for byte from the original successful artifact. The exact16-member accepted-pair ZIP and each source/object/trace/C companion were independently rehashed.

All27 previously selected module sources, all159 original endpoint-to-module mappings, and the old registry ordering are retained. Exactly the two intended new sources/four endpoints are added. The resulting gate requires29 selected modules,163 canonical audits, two fresh official replays,27 unchanged accepted keys,42 original input sets, and four complete intended imported types. Neither new object may exist before verification. No later source-only global consumer enters this gate.

The original verifier, toolchain, one-worker limits,8GiB cap,1200-second combined native budget, original fourteen-import closure check, and same finite branch/concurrency are unchanged. Root identified one concrete failure-preservation issue in the draft: checking the successful29-key ledger before writing the original-input after-receipt. The author moved that success assertion after the receipt and passed-report check. Full29-key equality is still mandatory for acceptance; an actual failed new proof will still preserve the already-verified42 original input observations.

The accompanying actual read-only comparison receipt lists every executed assertion. This is source/controller/input review, not native mathematical acceptance. The actual compiler, official same-object replay, full expected-type audit and axiom checks remain required.
""")
print(json.dumps({'assertions':len(checks),'receipt_sha256':sha((packet/'review-r10-execution.json').read_bytes()),'review_sha256':sha((packet/'review-r10-execution.md').read_bytes())}))
