from pathlib import Path
import json, zipfile, tarfile, hashlib, zstandard
root=Path('/tmp/p196_post50_23_failure_51657381220')
out=root/'retention'
out.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
with zipfile.ZipFile(root/'partial.zip') as z:
 cache=json.loads(z.read('cache-files.json'))
 doc=json.loads(z.read('artifact-source.json'))
 cfg=json.loads(z.read('evidence/INPUTS.json'))
 resources=json.loads(z.read('evidence/w20-resource-monitor.json'))
 toolchain=z.read('evidence/lean-toolchain').decode().strip()
 for name in z.namelist():
  if name.startswith('evidence/'):
   p=out/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(z.read(name))
 for name in ['artifact-source.json','cache-files.json']:(out/name).write_bytes(z.read(name))
 for module,h in doc['current_import_closure_sha256'].items():
  data=z.read('sources/lean/'+module.replace('.','/')+'.lean')
  assert sha(data)==h==cfg['preservation_import_closure_sha256'][module]
 assert len(doc['current_import_closure_sha256'])==110
 assert doc['source_commit']=='433527977d87ab081a1a5325a3bbe7af2248cbfc'
 assert len(z.read('lake.tar.zst'))==doc['archive_bytes'] and sha(z.read('lake.tar.zst'))==doc['archive_sha256']
seen={};stored={}
with zipfile.ZipFile(root/'partial.zip') as z, z.open('lake.tar.zst') as compressed, zstandard.ZstdDecompressor().stream_reader(compressed) as stream, tarfile.open(fileobj=stream,mode='r|') as tar:
 for m in tar:
  assert m.isfile() and m.name in cache['files'] and m.name not in seen
  data=tar.extractfile(m).read();p=cache['files'][m.name]
  assert len(data)==p['bytes'] and sha(data)==p['sha256'];seen[m.name]=p
  if m.name.endswith(('.olean','.trace')) or m.name=='.lake/kernel-replay-ok.json':stored[m.name]=data
assert set(seen)==set(cache['files'])
ledger_raw=stored['.lake/kernel-replay-ok.json'];ledger=json.loads(ledger_raw)
(out/'actual-ledger.json').write_bytes(ledger_raw)
objects={};missing=[]
for module,source_hash in doc['current_import_closure_sha256'].items():
 stem='.lake/build/lib/lean/'+module.replace('.','/');o=stem+'.olean';t=stem+'.trace'
 if o not in stored:missing.append(module);continue
 h=hashlib.sha256(toolchain.encode());h.update(stored[o]);h.update(stored.get(t,b''));key=h.hexdigest()
 objects[module]={'actual_object_key':key,'source_sha256':source_hash,'olean_sha256':sha(stored[o]),'trace_sha256':sha(stored[t]) if t in stored else None,'saved_ledger_value':ledger.get(module),'saved_ledger_matches':ledger.get(module)==key,'recognized_attempt_compile_seconds':resources['module_totals_seconds'].get(module,0)}
prior=json.loads((out/'evidence/w20-foundation50-intake.json').read_text())
new=set(objects)-set(cfg['expected_existing87_sha256'])
assert len(objects)==105 and len(new)==18 and len(missing)==5
assert len(seen)==len(cache['files'])
assert resources['violations']==[]
for module in cfg['expected_existing87_sha256']:
 assert objects[module]['actual_object_key']==prior['objects'][module]['actual_object_key']
 assert objects[module]['recognized_attempt_compile_seconds']==0
prior_partial=json.loads((out/'evidence/w20-partial23-intake.json').read_text())
assert len(prior_partial['objects'])==10
assert sha(ledger_raw)==prior_partial['ledger_before_sha256']==prior_partial['ledger_after_sha256']
for module in new:
 assert module not in ledger
 row=objects[module]
 if module in prior_partial['objects']:
  old=prior_partial['objects'][module]
  assert all(row[k]==old[k] for k in ['actual_object_key','olean_sha256','trace_sha256'])
  assert row['recognized_attempt_compile_seconds']==0
  row['recognized_same_object_compile_seconds']=old['recognized_prior_compile_seconds']
  row['compile_cost_source_run']=old['compile_cost_source_run']
  row['compile_cost_resource_sha256']=old['prior_resource_sha256']
 else:
  assert row['recognized_attempt_compile_seconds']>0
  row['recognized_same_object_compile_seconds']=row['recognized_attempt_compile_seconds']
  row['compile_cost_source_run']=51657381220
  row['compile_cost_resource_sha256']=sha((out/'evidence/w20-resource-monitor.json').read_bytes())
binding=json.loads((out/'evidence/w20-downstream-input-binding.json').read_text())
assert len(binding['accepted50_module_keys'])==50
for module,key in binding['accepted50_module_keys'].items():
 assert ledger[module]==objects[module]['actual_object_key']==key
obj={'schema':'p196-failed23-actual-object-inventory-v1','source_commit':doc['source_commit'],'status':'UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS','objects':objects,'new_compiled_unreplayed':sorted(new),'absent_modules':missing,'original50_keys_preserved':True,'unchanged_foundation_objects':87,'unchanged_foundation_current_invocations':0,'ledger_sha256':sha(ledger_raw),'actual_ledger_bytes':len(ledger_raw),'resource_sha256':sha((out/'evidence/w20-resource-monitor.json').read_bytes()),'compile_failure_module_costs_without_objects':{k:v for k,v in resources['module_totals_seconds'].items() if k not in objects},'no_cache_installation_or_ledger_mutation':True}
(out/'OBJECT_INVENTORY.json').write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
print(json.dumps({'tar_members':len(seen),'objects':len(objects),'new_unreplayed':obj['new_compiled_unreplayed'],'absent':len(missing),'ledger_bytes':len(ledger_raw),'ledger_sha256':sha(ledger_raw),'accepted50_keys_exact':True,'old87_invocations':0,'resource_violations':resources['violations'],'new_costs':{m:objects[m]['recognized_attempt_compile_seconds'] for m in new}}))
