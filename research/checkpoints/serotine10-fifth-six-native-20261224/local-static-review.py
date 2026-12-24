from pathlib import Path
import ast,hashlib,json,re,zipfile
root=Path('/workspace/scratch/serotine18-fifth-six-candidate')
packet=root/'research/checkpoints/serotine10-fifth-six-native-20261224'
previous=Path('/workspace/scratch/serotine18-forward-four-candidate')
sha=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def check(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
f=json.loads((packet/'frozen-gate.json').read_text())
old=json.loads((previous/'research/checkpoints/serotine10-forward-four-native-20261224/frozen-gate.json').read_text())
inputs=json.loads((root/'preparation-inputs.json').read_text())
with zipfile.ZipFile('/tmp/p196-root10-forward4-accepted/original.zip') as original:
 check(original.testzip() is None and len(original.namelist())==65,'genuine accepted4 original artifact CRC/inventory')
 e='_temp/r10-forward-four-evidence/'
 after=json.loads(original.read(e+'after.json'));before=json.loads(original.read(e+'before.json'));report=json.loads(original.read(e+'verification.json'))
 check(report['status']=='passed' and report['source_commit']==f['base_commit']=='d778ada7e587574e3da8f5d5f5486536941523aa','actual preceding accepted source')
 check(report['phases']['kernel_replay']['requested_replay_count']==2 and report['phases']['kernel_replay']['accepted_unchanged_count']==27,'actual prior2fresh/27reused')
 check(before['inherited_product_sets']==after['inherited_product_sets'] and len(after['inherited_product_sets'])==42,'actual prior42 unchanged')
 records={**after['inherited_product_sets'],**after['new_modules']}
 check(len(records)==44,'exact forty-four original accepted record sets')
 regbase=original.read('p196-algorithm/p196-algorithm/lean/registry.d/Actual196NongrowthAdjacency.json')
 ledgerbase=original.read('p196-algorithm/p196-algorithm/lean/.lake/kernel-replay-ok.json')
 ledger=(packet/'original-kernel-replay-ok.json').read_bytes()
 check(ledger==ledgerbase==inputs['ledger']['content'].encode(),'genuine29-key ledger exact originalbytes')
 check(len(ledger)==3516 and sha(ledger)==f['original_ledger_sha256']=='7e35bdbef9ff31cf0b9b0ea90f9143e1e365c4ec2b5de573a447b7f78f1ccf68','actual29-key ledger byte/hash pin')
 keys=json.loads(ledger)
 check(len(keys)==29 and set(keys)==set(f['old_selected_modules']),'exact twenty-nine old selected keys')
 for module in f['old_selected_modules']:
  row=f['modules'][module];prior=records[module]
  check(row['previously_accepted'] is True,'old accepted flag '+module)
  check(row['source_sha256']==prior['source_sha256'],'old source pin '+module)
  check(keys[module]==prior['canonical_replay_key']==row['canonical_replay_key'],'old original replay key '+module)
  check(row['object_sha256']==prior['object_sha256'],'old object pin '+module)
  check(row['trace_sha256']==prior['trace_sha256'],'old trace pin '+module)
 zbytes=(root/'original-forward-products.zip').read_bytes()
 check(len(zbytes)==f['forward_old_archive']['bytes']==302155 and sha(zbytes)==f['forward_old_archive']['sha256'],'actual portable original forward2 ZIP bytes/hash')
 manifest_raw=(root/f['forward_old_manifest_path']).read_bytes()
 check(manifest_raw==inputs['manifest']['content'].encode() and sha(manifest_raw)==f['forward_old_manifest_sha256'],'exact original16 manifest')
 manifest=json.loads(manifest_raw)
 with zipfile.ZipFile(root/'original-forward-products.zip') as z:
  check(z.testzip() is None and len(z.namelist())==16 and set(z.namelist())==set(manifest),'full original16 portable inventory')
  for name,pin in manifest.items():
   b=z.read(name)
   check(len(b)==pin['bytes'] and sha(b)==pin['sha256'],'portable original member '+name)
   check(b==original.read('p196-algorithm/p196-algorithm/'+name),'portable byte equality with actual original artifact '+name)
 for tag in ['additional','latest']:
  for kind in ['receipt','manifest']:
   path=f[tag+'_old_'+kind+'_path'];b=(root/path).read_bytes()
   check(sha(b)==f[tag+'_old_'+kind+'_sha256'],'unchanged '+tag+' '+kind+' pin')
   oldpath=old[tag+'_old_'+kind+'_path']
   check(b==(previous/oldpath).read_bytes(),'prior accepted '+tag+' '+kind+' originalbytes')
  check(f[tag+'_old_archive']==old[tag+'_old_archive'],'unchanged '+tag+' original archive')
  check(f[tag+'_old_source_commit']==old[tag+'_old_source_commit'],'unchanged '+tag+' actual source identity')
 rbytes=(root/f['forward_old_receipt_path']).read_bytes();accepted=json.loads(rbytes)
 check(rbytes==inputs['receipt']['content'].encode() and sha(rbytes)==f['forward_old_receipt_sha256'],'newest original acceptance receipt pin')
 check(accepted['status']=='ACCEPTED_FROM_ORIGINAL_ACTUAL_EVIDENCE' and accepted['source_commit']==f['forward_old_source_commit']==f['base_commit'],'latest acceptance source binds new base')
 check(accepted['new_modules']==after['new_modules'],'latest original accepted source/object/trace/key bindings')
 check(accepted['actual_replay']['status']=='passed' and accepted['actual_replay']['incomplete_count']==0,'genuine forward official replay acceptance')
 check(accepted['full_intended_type_audit']['status']=='passed' and len(accepted['full_intended_type_audit']['observed_axioms'])==4,'genuine preceding4 full-type audit')
 for module,row in accepted['new_modules'].items():
  stem=module.replace('.','/')
  obj=original.read('p196-algorithm/p196-algorithm/lean/.lake/build/lib/lean/'+stem+'.olean')
  tr=original.read('p196-algorithm/p196-algorithm/lean/.lake/build/lib/lean/'+stem+'.trace')
  check(sha(b'leanprover/lean4:v4.19.0'+obj+tr)==keys[module]==row['canonical_replay_key'],'actual latest SAME-object key '+module)

base=json.loads(regbase)['Actual196NongrowthAdjacency'];rr=(root/f['registry_target']).read_bytes();reg=json.loads(rr)['Actual196NongrowthAdjacency']
check(sha(rr)==f['registry_sha256'],'new registry hash')
check(len(reg['modules'])==31 and len(reg['endpoints'])==len(reg['endpoint_modules'])==169,'exact31module/169endpoint inventory')
check(reg['modules'][:29]==base['modules'] and reg['endpoints'][:163]==base['endpoints'],'original29/163 lists unchanged')
check(all(reg['endpoint_modules'][k]==v for k,v in base['endpoint_modules'].items()),'all original163 ownership mappings preserved')
check(reg['roots'][:len(base['roots'])]==base['roots'],'all original roots preserved')
check(set(reg['modules'])==set(f['modules']),'complete thirty-one source module pins')
check(len(f['new_modules'])==2 and len(f['new_endpoints'])==6,'exact two new modules/six names')
check(f['module_count']==31 and f['endpoint_count']==169 and f['inherited_original_product_sets']==44,'all frozen scope counts')
check(f['new_native_lean_modules']==f['new_official_replays_required']==2 and f['accepted_reused_keys_required']==29,'exact two new native modules/two replays/twenty-nine reused')
check(f['native_budget_seconds']==1200 and f['address_space_kib']==8388608 and f['lean_threads']==1,'original native resource bounds')
check(f['unchanged_verifier_sha256']==old['unchanged_verifier_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9','unchanged canonical verifier identity')
srcbase=Path('/workspace/scratch/serotine18-p196-recovery/research/checkpoints')
imports=[];bodies=[]
for short,folder in [('Incoming10176NineFifth','serotine18-incoming10176-forward-fifth-20261224'),('Incoming10176SeventeenFifth','serotine18-incoming10176-seventeen-fifth-20261224')]:
 module='P196.Actual196NongrowthAdjacency.'+short;row=f['new_modules'][module]
 source=(root/row['source_path']).read_bytes()
 check(source==(root/row['snapshot']).read_bytes()==(srcbase/folder/'sources'/str(short+'.lean.txt')).read_bytes(),'exact author source/active/snapshot '+short)
 check(len(source)==row['source_bytes'] and sha(source)==row['source_sha256'],'frozen new source hash '+short)
 check(not row['previously_accepted'],'new source explicitly pending '+short)
 a=(packet/'audits'/str(short+'.lean.txt')).read_bytes()
 check(a==(srcbase/folder/'ImportedAudit.lean.txt').read_bytes() and sha(a)==row['original_audit_sha256'],'unchanged full intended audit '+short)
 s=a.decode();imps=re.findall(r'^import [^\n]+\n',s,re.M);check(len(imps)==1,'one original audit import '+short);imports+=imps;bodies.append(s[len(imps[0]):])
 check(not (root/('lean/.lake/build/lib/lean/'+module.replace('.','/')+'.olean')).exists(),'no new local object '+short)
full=(root/f['intended_audit']['snapshot']).read_bytes()
check(full.decode()==''.join(dict.fromkeys(imports))+'\n'+''.join(bodies),'both entire original audit bodies retained')
check(sha(full)==f['intended_audit']['source_sha256'],'combined full6 audit hash')
check(len(re.findall(r'^example\b',full.decode(),re.M))==6 and len(re.findall(r'^#print axioms ',full.decode(),re.M))==6,'six complete examples and six axiom queries')
for rel,digest in f['source_review_sha256'].items():
 check(sha((packet/rel).read_bytes())==digest,'original independent review '+rel)
for name,digest in f['controller_sha256'].items():
 content=(packet/name).read_bytes();check(sha(content)==digest,'frozen controller '+name);ast.parse(content);checks.append('Python AST '+name)
restore=(packet/'restore-original-products.py').read_text();binder=(packet/'check-bound-products.py').read_text();runner=(packet/'run-intended-types.py').read_text()
check("assert len(sources)==44" in restore and "assert len(json.loads(ledger))==29" in restore,'restore all44 plus genuine29 keys')
check("set(z.namelist())==set(forward_manifest)" in restore,'newest ZIP inventory fully checked')
check("Existing ledger differs; never overwrite it" in restore,'no overwrite of differing existing ledger')
check("assert len(records)==44" in binder and "assert len(old)==44" in binder,'all44 records bound')
check("latest['source_commit']==frozen['latest_old_source_commit']==frozen['base_commit']" not in binder,'priorcdd source not rewritten to newd778 base')
check("forward['source_commit']==frozen['forward_old_source_commit']==frozen['base_commit']" in binder,'newest actual source binds new base')
check(binder.index("(out/'after-original-inputs.json').write_text") < binder.index("assert report['status']=='passed'") < binder.index("assert len(ledger)==31"),'old44 after-receipt saved before success-only acceptance')
check("assert old==before['inherited_product_sets']" in binder,'all original44 unchanged after')
check("replay['module_count']==31 and replay['requested_replay_count']==2 and replay['accepted_unchanged_count']==29" in binder,'actual exact31/two/twenty-nine replay requirement')
check("['endpoint_entries_checked']==169" in binder and "['selected_module_count']==31" in binder,'actual169 canonical audits/31 selected required')
check("'-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true'" in runner and "set(seen)==expected" in runner,'strict full six-type and exact axiom-name gate')
check('exact_six_intended_types_compiled=code==0' in runner,'six-type receipt labels')
w=(root/'.github/workflows/research-r10-prior10-verify.yml').read_bytes()
check(sha(w)==f['workflow_sha256'],'exact workflow pin')
text=w.decode()
check('branches: [research/serotine10-prior10-nine-verify-20261224]' in text and 'group: p196-r10-prior10-frozen-nine' in text,'same finite root branch/concurrency')
check(text.count('timeout 1200 python3 tools/verify.py')==1 and text.count('run-intended-types.py')==1,'single exact canonical gate/full6 invocation')
check('r10-forward-four' not in text and 'restore-partial-compile' not in text,'no stale previous/partial executable route')
check('check-original-dependencies.py' in text and 'r17-full-lake-build.log' in text and 'if: always()' in text,'original fourteen-import check and failure logs retained')
result={'status':'SOURCE_CONTROLLER_AND_ORIGINAL_INPUT_CHECKS_PASSED_NATIVE_PENDING','assertions':len(checks),'checks':checks,
 'base_commit':f['base_commit'],'frozen_sha256':sha((packet/'frozen-gate.json').read_bytes()),'new_modules':f['new_modules'],
 'selected_modules':31,'canonical_endpoint_audits':169,'full_intended_types':6,'new_official_replays_required':2,'original_accepted_keys':29,'original_product_sets':44,
 'genuine_original_latest_zip_sha256':sha(zbytes),'genuine_original_latest_zip_members':16,
 'ledger_sha256':sha(ledger),'native_commands':0,'ref_updates':0,
 'limit':'New-source/audit/controller checks plus direct original16 portable-product comparison with actual successful artifact. Earlier42 accepted source/object/trace/key records are inherited from genuine actual before/after acceptance records; the new native preflight must still check all44 disk sets and companions.'}
(packet/'local-static-review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['checks','new_modules']},indent=2))
