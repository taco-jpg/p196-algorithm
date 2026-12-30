from pathlib import Path
import hashlib,json,os
ROOT=Path(__file__).resolve().parent
BASE=Path('/workspace/scratch/494839441414')
PLAN=json.loads((ROOT/'PLAN.json').read_text())
assert not (ROOT/'INSTALLATION.json').exists()
extract=json.loads((ROOT/'EXTRACTION.json').read_text())
assert extract['status']=='EXACT_ORIGINAL_MEMBERS_EXTRACTED_NOT_REPLAYED'
objects=BASE/'root_pending/checkpoint235/native/objects'
def digest(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
for module in PLAN['existing_modules']:
 rel=module.replace('.','/')+'.olean';target=objects/rel
 expected=PLAN['files']['.lake/build/lib/lean/'+rel]
 assert target.stat().st_size==expected['bytes'] and digest(target)==expected['sha256'],module
ledger=json.loads((ROOT/'extracted'/PLAN['ledger']).read_text())
installed=[]
for module,source in PLAN['new_local_modules'].items():
 rel=module.replace('.','/');objkey='.lake/build/lib/lean/'+rel+'.olean'
 src=ROOT/'extracted'/objkey;expected=PLAN['files'][objkey]
 assert src.stat().st_size==expected['bytes'] and digest(src)==expected['sha256']
 text=(ROOT/'source'/(module.split('.')[-1]+'.lean.txt')).read_bytes()
 assert hashlib.sha256(text).hexdigest()==source['sha256']
 trace=json.loads((ROOT/'extracted'/('.lake/build/lib/lean/'+rel+'.trace')).read_text())
 messages=trace['log'];assert all(x['level']!='error' for x in messages)
 audits=[x['message'] for x in messages if 'depends on axioms:' in x['message'] or 'does not depend on any axioms' in x['message']]
 assert len(audits)==text.count(b'#print axioms')
 for msg in audits:
  if 'does not depend on any axioms' in msg:continue
  names={x.strip() for x in msg.split('depends on axioms:',1)[1].strip().strip('[]').split(',')}
  assert names<= {'propext','Classical.choice','Quot.sound'},names
 target=objects/(rel+'.olean');assert not target.exists(),module
 target.parent.mkdir(parents=True,exist_ok=True)
 with target.open('xb') as out:out.write(src.read_bytes());out.flush();os.fsync(out.fileno())
 os.chmod(target,0o444);assert digest(target)==expected['sha256']
 tracecopy=ROOT/'original_traces'/(module.split('.')[-1]+'.trace.json')
 tracecopy.parent.mkdir(exist_ok=True)
 tracecopy.write_text(json.dumps(trace,indent=2)+'\n')
 installed.append({'module':module,'source':source,'bytes':expected['bytes'],'sha256':expected['sha256'],'original_clean_audits':len(audits),'original_replay_ledger_key':ledger.get(module),'qualification':'PRESERVED_ORIGINAL_COMPILED_OBJECT_WITH_CLEAN_AXIOM_TRACE','installed':str(target)})
receipt={'schema':'P196_JOINT53_EXISTING_PROOF_REUSE_V1','status':'EXACT_FOUR_OBJECTS_INSTALLED_COPY_ONLY','original_run':PLAN['original_run'],'retained_commit':PLAN['retained_commit'],'installed':installed,'existing_dependency_hashes_matched':PLAN['existing_modules'],'source_invocations':0,'old_native_replays':0,'new_53_query':0,'qualification':'Four retained Joint53 dependency objects are copied with their exact original clean traces. No new replay status is inferred.'}
(ROOT/'INSTALLATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
