#!/usr/bin/env python3
"""Read existing original E8 archive against future5 locators; no extraction or proof process."""
import hashlib,json,pathlib,zipfile,stat
ROOT=pathlib.Path('/workspace/scratch/ee28969dc423')
ARCHIVE=ROOT/'recovery_E8_original17787307302.zip'
OUT=ROOT/'evidence/future5_hosted'
def sha_file(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
assert ARCHIVE.stat().st_size==102722671 and sha_file(ARCHIVE)=='dd93f4c3b21ad1b97b45f1c2ebff3df8f48bb87d2890e96bb68a9f4c9db1e05e'
rows=json.loads((OUT/'input_byte_locators.json').read_text())['files']
selected=[r for r in rows if r['capsule']=='physical' and r['locator']['provider']=='github_actions_artifact']
assert len(selected)==198
checked=[]
with zipfile.ZipFile(ARCHIVE) as z:
 for r in selected:
  name=r['locator']['archive_member_chain'][0]
  matches=[x for x in z.infolist() if x.filename==name]
  assert len(matches)==1 and not matches[0].is_dir() and not stat.S_ISLNK(matches[0].external_attr>>16)
  data=z.read(matches[0]);digest=hashlib.sha256(data).hexdigest()
  assert len(data)==r['expected_bytes'] and digest==r['expected_sha256'],name
  checked.append({'module':r['module'],'role':r['role'],'member':name,'sha256':digest,'bytes':len(data)})
result={'schema':'p196-future5-actual-existing99-provider-readback-v1','status':'PASS_EXACT198_ACCEPTED_SOURCE_OBJECT_MEMBERS',
 'archive':{'path':str(ARCHIVE),'sha256':'dd93f4c3b21ad1b97b45f1c2ebff3df8f48bb87d2890e96bb68a9f4c9db1e05e','bytes':102722671},
 'input_locator_sha256':sha_file(OUT/'input_byte_locators.json'),'source_object_pair_count':99,
 'verified_members':checked,'provider_downloads':0,'files_extracted':0,'native_processes_launched':0,
 'old_proofs_rebuilt':0,'old_proofs_replayed':0,'proof_credit':0}
p=OUT/'actual99_provider_readback.json';v=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
if p.exists():assert p.read_bytes()==v
else:p.write_bytes(v)
print(json.dumps({'status':result['status'],'sha256':sha_file(p),'pairs':99,'provider_downloads':0,'native_processes':0}))

