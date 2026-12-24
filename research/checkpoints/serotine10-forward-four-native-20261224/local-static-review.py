from pathlib import Path
import ast,hashlib,json,re,zipfile
root=Path('/workspace/scratch/serotine18-forward-four-candidate')
packet=root/'research/checkpoints/serotine10-forward-four-native-20261224'
sha=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def check(v,label):
 if not v: raise AssertionError(label)
 checks.append(label)
f=json.loads((packet/'frozen-gate.json').read_text())
inputs=json.loads((root/'preparation-inputs.json').read_text())
old=json.loads((root/'original38-receipt.json').read_text())
oldraw=(root/'original38-receipt.json').read_bytes()
check(sha(oldraw)==f['original_receipt_sha256'],'original38 receipt exact pinned bytes')
check(old['status']=='complete' and old['module_count']==38,'original38 receipt complete')
check(old['native_proof_commands']==0 and old['ledger_modified']==False,'original38 intake did not prove or synthesize')
records=dict(old['records'])
for tag,status,source,count in [
 ('additional','PASSED_ORIGINAL_TWO_MODULE_NINE_ENDPOINT_EVIDENCE','5b69857c52c8db2f4f2c2d3213584dc55159f374',9),
 ('latest','PASSED_ORIGINAL_TWO_MODULE_SEVEN_ENDPOINT_EVIDENCE','cdd4ad43f56881510f3ae89f1a3ac06354bfc7c5',7)]:
 raw=(root/f[tag+'_old_receipt_path']).read_bytes()
 check(sha(raw)==f[tag+'_old_receipt_sha256'],tag+' original receipt pin')
 receipt=json.loads(raw)
 check(receipt['status']==status and receipt['source_commit']==source,tag+' real accepted source/status')
 types=receipt['intended_type_receipt'] if tag=='additional' else receipt['intended_types']
 check(len(receipt['new_modules'])==2 and len(types['observed_axioms'])==count and types['status']=='passed' and types['returncode']==0,tag+' exact accepted theorem scope')
 mr=(root/f[tag+'_old_manifest_path']).read_bytes()
 check(sha(mr)==f[tag+'_old_manifest_sha256'],tag+' original product manifest pin')
 manifest=json.loads(mr);check(len(manifest)==16,tag+' original sixteen products')
 for module,row in receipt['new_modules'].items():
  check(module not in records,tag+' disjoint accepted module '+module)
  files={path:pin for path,pin in manifest.items() if Path(path).name.split('.')[0]==module.rsplit('.',1)[1]}
  check(len(files)==8,tag+' exact eight original products '+module)
  records[module]={**row,'files':files}
check(len(records)==42,'exact forty-two inherited sets')
ledgerbytes=(packet/'original-kernel-replay-ok.json').read_bytes()
ledger=json.loads(ledgerbytes)
check(ledgerbytes==inputs['ledger']['content'].encode(),'ledger exact original Git response bytes')
check(sha(ledgerbytes)==f['original_ledger_sha256'] and len(ledgerbytes)==3264,'ledger original bytes/hash')
check(len(ledger)==27 and set(ledger)==set(f['old_selected_modules']),'exact twenty-seven old keys')
for module in f['old_selected_modules']:
 row=f['modules'][module];record=records[module]
 check(row['previously_accepted'] is True,'accepted flag '+module)
 check(row['source_sha256']==record['source_sha256'],'original source pin '+module)
 check(ledger[module]==record['canonical_replay_key']==row.get('canonical_replay_key',ledger[module]),'original canonical key '+module)
 for field in ['object_sha256','trace_sha256']:
  if field in row:check(row[field]==record[field],'original '+field+' '+module)

zpath=root/'original-latest-two-products.zip';zb=zpath.read_bytes()
check(len(zb)==535274 and sha(zb)==f['latest_old_archive']['sha256'],'actual published latest2 ZIP bytes/hash')
manifest=json.loads((root/f['latest_old_manifest_path']).read_text())
with zipfile.ZipFile(zpath) as z:
 check(z.testzip() is None and len(z.namelist())==16 and set(z.namelist())==set(manifest),'original16 ZIP CRC and full inventory')
 for name,pin in manifest.items():
  b=z.read(name);check(len(b)==pin['bytes'] and sha(b)==pin['sha256'],'original ZIP member '+name)
 for module in json.loads((root/f['latest_old_receipt_path']).read_text())['new_modules']:
  stem=module.replace('.','/')
  obj=z.read('lean/.lake/build/lib/lean/'+stem+'.olean')
  tr=z.read('lean/.lake/build/lib/lean/'+stem+'.trace')
  key=sha(b'leanprover/lean4:v4.19.0'+obj+tr)
  check(key==ledger[module]==records[module]['canonical_replay_key'],'actual original SAME-object key '+module)

base=json.loads(inputs['registry']['content'])['Actual196NongrowthAdjacency']
regraw=(root/f['registry_target']).read_bytes()
reg=json.loads(regraw)['Actual196NongrowthAdjacency']
check(sha(regraw)==f['registry_sha256'],'new registry hash')
check(len(reg['modules'])==29 and len(reg['endpoints'])==len(reg['endpoint_modules'])==163,'exact29/163 registry')
check(reg['modules'][:27]==base['modules'] and reg['endpoints'][:159]==base['endpoints'],'original registry lists unchanged')
check(all(reg['endpoint_modules'][k]==v for k,v in base['endpoint_modules'].items()),'original159 ownership mappings unchanged')
check(reg['roots'][:len(base['roots'])]==base['roots'],'original registry roots unchanged')
check(set(reg['modules'])==set(f['modules']),'all selected module source pins present')
check(len(f['new_modules'])==2 and len(f['new_endpoints'])==4,'new exact two/four scope')
check(f['base_commit']=='cdd4ad43f56881510f3ae89f1a3ac06354bfc7c5','accepted native base cdd4')
check(f['additional_old_source_commit']=='5b69857c52c8db2f4f2c2d3213584dc55159f374','old prior source not rewritten to new base')
check(f['latest_old_source_commit']==f['base_commit'],'latest accepted source bound')
check(f['module_count']==29 and f['endpoint_count']==163 and f['inherited_original_product_sets']==42,'all declared scope counts')
check(f['new_native_lean_modules']==f['new_official_replays_required']==2 and f['accepted_reused_keys_required']==27,'exact new compile/replay/reuse counts')
check(f['native_budget_seconds']==1200 and f['address_space_kib']==8388608 and f['lean_threads']==1,'unchanged native resource bound')
check(f['unchanged_verifier_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9','unchanged canonical verifier pin')
check(not any('partial' in k for k in f),'no obsolete compiled-only restoration metadata')
originals=Path('/workspace/scratch/serotine18-p196-recovery/research/checkpoints/serotine18-incoming10176-fourth-20261224')
bodies=[];imps=[]
for short,an in [('Incoming10176Fourth','ImportedAudit.lean.txt'),('Incoming10176FourthCuts','cuts/ImportedAudit.lean.txt')]:
 module='P196.Actual196NongrowthAdjacency.'+short;row=f['new_modules'][module]
 active=(root/row['source_path']).read_bytes();snap=(root/row['snapshot']).read_bytes()
 check(active==snap and sha(active)==row['source_sha256'] and len(active)==row['source_bytes'],'new exact source snapshot '+short)
 src=originals/('sources/'+short+'.lean.txt' if short=='Incoming10176Fourth' else 'cuts/sources/'+short+'.lean.txt')
 check(active==src.read_bytes(),'unchanged author source '+short)
 audit=(packet/'audits'/str(short+'.lean.txt')).read_bytes()
 check(audit==(originals/an).read_bytes() and sha(audit)==row['original_audit_sha256'],'unchanged complete author audit '+short)
 a=audit.decode();imports=re.findall(r'^import [^\n]+\n',a,re.M)
 check(len(imports)==1,'original one import '+short);imps+=imports;bodies.append(a[len(imports[0]):])
 check(not (root/('lean/.lake/build/lib/lean/'+module.replace('.','/')+'.olean')).exists(),'no new local object '+short)
combined=(root/f['intended_audit']['snapshot']).read_bytes()
check(combined.decode()==''.join(dict.fromkeys(imps))+'\n'+''.join(bodies),'both complete audit bodies preserved exactly')
check(sha(combined)==f['intended_audit']['source_sha256'],'combined audit exact hash')
check(len(re.findall(r'^example\b',combined.decode(),re.M))==4 and len(re.findall(r'^#print axioms ',combined.decode(),re.M))==4,'four complete intended types and axiom queries')
for name,digest in f['controller_sha256'].items():
 b=(packet/name).read_bytes();check(sha(b)==digest,'controller pin '+name);ast.parse(b);checks.append('Python AST '+name)
restore=(packet/'restore-original-products.py').read_text()
binder=(packet/'check-bound-products.py').read_text()
runner=(packet/'run-intended-types.py').read_text()
check("assert len(sources)==42" in restore and "assert len(json.loads(ledger))==27" in restore,'restore42 and original27 ledger')
check("'latest_old_archive'" in restore and "set(z.namelist())==set(latest_manifest)" in restore,'latest full original ZIP member check')
check("Existing ledger differs; never overwrite it" in restore,'never overwrite an existing differing ledger')
check("assert len(records)==42" in binder and "assert len(old)==42" in binder,'bind every original42 source/object/trace/key set')
check("assert old==before['inherited_product_sets']" in binder,'old42 unchanged after actual gate')
check("assert len(ledger)==29 and set(ledger)==set(frozen['old_selected_modules']) | set(frozen['new_modules'])" in binder,'exact after29-key ledger')
check(binder.index("(out/'after-original-inputs.json').write_text") < binder.index("assert report['status']=='passed'") < binder.index("assert len(ledger)==29"),'original42 after-receipt precedes success-only ledger requirement')
check("replay['module_count']==29 and replay['requested_replay_count']==2 and replay['accepted_unchanged_count']==27" in binder,'exact actual replay report requirement')
check("['endpoint_entries_checked']==163" in binder and "['selected_module_count']==29" in binder,'actual selected/audit counts')
check("['autoImplicit" not in runner and "'-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true'" in runner,'original strict imported type flags')
check("expected=set(frozen['new_endpoints'])" in runner and "set(seen)==expected" in runner,'exact four imported axiom names')
workflow=(root/'.github/workflows/research-r10-prior10-verify.yml').read_bytes()
check(sha(workflow)==f['workflow_sha256'],'workflow exact hash')
w=workflow.decode()
check('branches: [research/serotine10-prior10-nine-verify-20261224]' in w and 'group: p196-r10-prior10-frozen-nine' in w,'same finite branch and concurrency')
check('restore-partial-compile.py' not in w and 'r10-prior17-seven' not in w,'no obsolete partial step/path')
check(w.count('timeout 1200 python3 tools/verify.py')==1 and w.count('run-intended-types.py')==1,'one canonical verifier and one four-type invocation')
check('check-original-dependencies.py' in w,'existing original fourteen-import closure check retained')
check('if: always()' in w and 'r17-full-lake-build.log' in w and 'r17-lake-build-invocations.jsonl' in w,'original native logs preserved on failure')
result={
 'status':'SOURCE_CONTROLLER_AND_ORIGINAL_INPUT_CHECKS_PASSED_NATIVE_PENDING',
 'assertions':len(checks),'checks':checks,'source_base':f['base_commit'],
 'frozen_sha256':sha((packet/'frozen-gate.json').read_bytes()),
 'new_source_sha256':{m:r['source_sha256'] for m,r in f['new_modules'].items()},
 'selected_modules':29,'canonical_endpoint_audits':163,'intended_full_types':4,'new_official_replays_required':2,
 'original_product_sets':42,'actual_prior_zip_sha256':sha(zb),'actual_prior_zip_members':16,
 'ledger_sha256':sha(ledgerbytes),'ledger_original_entries':27,
 'original_38_receipt_sha256':sha(oldraw),
 'scope_limit':'Static source/controller and exact original published input checks only; original latest16 products directly rehashed. Earlier38 and prior2 are bound by their genuine accepted receipt/manifest. No new Lean, replay or imported audit has run; the actual gate must still validate all42 disk product sets before and after.',
 'native_commands':0,'ref_updates':0,'main_mutation':False}
(packet/'local-static-review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='checks'},indent=2))
