from pathlib import Path
import hashlib,json
R=Path(__file__).resolve().parent
T=Path('/workspace/scratch/ffba608bf883/provenance/completion35_assembly')
I=Path('/workspace/scratch/ffba608bf883/p196-runtime/accepted488-preparation/frozen')
O=R/'controller35_static_checkout'
B=json.loads((R/'controller35_final_binding.json').read_text())
C=json.loads((R/'controller35_final_commit.json').read_text())
assert C['sha']==B['commit']=='9bc4c8ce3b2f31c3303ab672e880d5e738639e4e'
assert C['tree']['sha']==B['tree']=='41882b34801e311d224f919d7a98d21f40234ef3'
assert [p['sha'] for p in C['parents']]==B['parents']==['9e78ec664911cfe1796043f38a9501e2c88a8736']
assert not O.exists(),'Do not overwrite an existing preflight checkout'
sha=lambda b:hashlib.sha256(b).hexdigest()
rows=[]
def put(path,raw,pin,size,git=None):
 assert len(raw)==size and sha(raw)==pin,path
 if git:assert hashlib.sha1(b'blob '+str(size).encode()+b'\0'+raw).hexdigest()==git,path
 p=O/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
 rows.append({'path':path,'sha256':pin,'bytes':size})
for r in B['file_readbacks']:
 rel=r['path'].removeprefix(B['prefix']+'/')
 if r['path']=='.github/workflows/ffba-completion35.yml':rel='workflow.yml.txt'
 raw=(T/'controller/published'/rel).read_bytes()
 put(r['path'],raw,r.get('source_sha256',r.get('sha256')),r['utf8_bytes'],r['git_blob_sha'])
prefix='research/checkpoints/ffba-left-tail-verified52/'
M=json.loads((T/'controller/published/control_manifest.json').read_text())
for r in M['files']:
 path=r['path'];rel=path.removeprefix(prefix)
 if (O/path).exists():
  raw=(O/path).read_bytes();assert len(raw)==r['bytes'] and sha(raw)==r['sha256'];continue
 if rel.startswith('completion35-source-20261224/'):
  raw=(T/'frozen'/rel.split('/',1)[1]).read_bytes()
 elif rel.startswith('accepted488-intake-controls-20261224/'):
  raw=(I/rel.split('/',1)[1]).read_bytes()
 elif rel=='accepted222-artifact-inventory-preparation-20261224/inventory.py':raw=(R/'pinned_inventory.py').read_bytes()
 else:raise AssertionError(path)
 put(path,raw,r['sha256'],r['bytes'])
assert len(rows)==len({r['path'] for r in rows})==1602
assert sha((R/'controller35_cap_review.json').read_bytes())=='fa759ca7a80eed827a19a820031f57bca37bc1209c064f79129fb59b65a5aba5'
report={'schema':'p196-completion35-root-local-static-checkout/v1','status':'PASS_EXACT_PUBLISHED_CHECKOUT_ASSEMBLED','controller_commit':B['commit'],'controller_tree':B['tree'],'files':len(rows),'execution_inputs':len(M['files']),'archive_reads':0,'adapter_prepare_calls':0,'intake_calls':0,'compiler_calls':0,'checker_calls':0,'p196_decided':False}
(R/'controller35_root_review/actual_publication_adoption.json').write_text(json.dumps(report,indent=2)+'\n')
(R/'controller35_root_review/local_checkout_inventory.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(report))
