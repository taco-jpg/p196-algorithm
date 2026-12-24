from pathlib import Path
import json,hashlib,zipfile
p=Path('/tmp/p196-root10-raw7114-failed')
out=p/'publication'
out.mkdir(exist_ok=True)
b=(p/'original.zip').read_bytes()
assert len(b)==878305 and hashlib.sha256(b).hexdigest()=='d228e0cdc4b18fc49fac50e88fcd1497280043b8c8ec214806e41e21f7ed00ed'
manifest={'original_run':51686431727,'source_commit':'e9070c611cc3c861d1876147d9b155e67833fecc','job_id':159774050177,'artifact_id':17809231030,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'parts':[],'members':[]}
for i,start in enumerate(range(0,len(b),196608)):
 data=b[start:start+196608];n=f'original-part-{i:02d}.bin';(out/n).write_bytes(data)
 manifest['parts'].append({'name':n,'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob_sha':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()})
with zipfile.ZipFile(p/'original.zip') as z:
 assert z.testzip() is None
 for n in z.namelist():
  v=z.read(n);manifest['members'].append({'path':n,'bytes':len(v),'sha256':hashlib.sha256(v).hexdigest()})
 (out/'before.json').write_bytes(z.read('_temp/r25-raw7114-evidence/before.json'))
 for n in z.namelist():
  if '/runtime/' in n:
   q=out/'runtime'/n.split('/runtime/',1)[1];q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(z.read(n))
before=json.loads((out/'before.json').read_text())
assert before['status']=='EXACT_ORIGINAL_27_IMPORTS_STAGED' and len(before['dependencies'])==27
install=json.loads((out/'runtime/install-toolchain.json').read_text())
locate=json.loads((out/'runtime/locate-compiler.json').read_text())
assert install['returncode']==0 and locate['returncode']==1
assert locate['command']==['elan','which','--toolchain','leanprover/lean4:v4.19.0','lean']
assert not list((p/'extracted').rglob('*.olean'))
(out/'original-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
(out/'job.log').write_bytes((p/'job.log').read_bytes())
(out/'FAILURE.md').write_text('# Original raw7114 bootstrap failure\n\nOriginal e9070c611cc3c861d1876147d9b155e67833fecc / run51686431727 / job159774050177 failed before all P196 native proof stages. All27 exact original source/object pairs staged successfully. The pinned Lean4.19 installation returned0. The subsequent elan which --toolchain ... lean command returned1: actual elan reports USAGE: elan which <command>. No target object, compile, official replay, imported-type audit or mathematical acceptance exists for this attempt.\n\nThe COMPLETE original84-member878305-byte artifact17809231030 is retained in five exact binary parts, with its original SHA256d228e0cdc4b18fc49fac50e88fcd1497280043b8c8ec214806e41e21f7ed00ed, all member hashes, original job log, actual runtime command receipts/logs, and complete27-input staging receipt. Reassembly is byte-exact and CRC-verified. This is a tooling invocation failure; no source theorem, intended type, import set, proof limit or verification condition is changed by diagnosing it. A separate minimal locator repair is required before retrying the original gate. P196 remains unresolved.\n')
(out/'intake.json').write_text(json.dumps({'status':'ORIGINAL_BOOTSTRAP_FAILURE_PRESERVED','artifact_sha256':manifest['sha256'],'members':len(manifest['members']),'staged_original_imports':27,'toolchain_install_returncode':0,'locator_returncode':1,'p196_native_commands':0,'new_target_objects':0,'accepted':False},indent=2)+'\n')
script="""from pathlib import Path
import hashlib,json,zipfile
p=Path(__file__).resolve().parent
m=json.loads((p/'original-manifest.json').read_text())
parts=[]
for row in m['parts']:
 b=(p/row['name']).read_bytes()
 assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256']
 parts.append(b)
b=b''.join(parts)
assert len(b)==m['bytes'] and hashlib.sha256(b).hexdigest()==m['sha256']
q=p/'original-reassembled.zip';q.write_bytes(b)
with zipfile.ZipFile(q) as z:
 assert z.testzip() is None and len(z.namelist())==len(m['members'])
 for row in m['members']:
  b=z.read(row['path'])
  assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256']
print('Exact original archive reassembled and verified.')
"""
(out/'reassemble.py').write_text(script)
text=[{'path':str(f.relative_to(out)),'content':f.read_text()} for f in sorted(out.rglob('*')) if f.is_file() and f.suffix!='.bin']
print(json.dumps({'manifest':manifest,'text_files':text}))
