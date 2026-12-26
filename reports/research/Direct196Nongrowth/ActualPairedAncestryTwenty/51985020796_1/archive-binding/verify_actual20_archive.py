from pathlib import Path,PurePosixPath
import json,hashlib,zipfile,stat,os
B=Path(__file__).resolve().parent
Z=B.parent/'original_artifacts/P196_ActualPairedTwenty_51985020796_Original.zip'
O=B.parent/'original_artifacts/actual20_original_full'
expected=json.loads((B/'actual20_expected_archive_files.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
assert Z.stat().st_size==102254345
assert hashlib.file_digest(Z.open('rb'),'sha256').hexdigest()=='a09eb6f937b7886e1bfb265ddacfba677a4ae4662a90d181f0419e6389f42c82'
assert os.getxattr(Z,'user.library-file-id').decode()=='libfile_9f89605e76b08191a82f45e5005a3d6d'
files={}
with zipfile.ZipFile(Z) as z:
 rows=z.infolist();names=[r.filename for r in rows]
 assert len(names)==len(set(names))==600
 inv=json.loads(z.read('ORIGINAL_FILE_INVENTORY.json'))
 assert set(inv['files'])==set(names)-{'ORIGINAL_FILE_INVENTORY.json'}
 for r in rows:
  p=PurePosixPath(r.filename)
  assert not p.is_absolute() and '..' not in p.parts and '\\' not in r.filename and not stat.S_ISLNK(r.external_attr>>16)
  raw=z.read(r);v=pin(raw);assert len(raw)==r.file_size
  if r.filename in inv['files']:assert v==inv['files'][r.filename],r.filename
  dest=O.joinpath(*p.parts);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw);files[r.filename]=v
for p,v in expected.items():assert files.get(p)==v,p
result=json.loads((O/'run/result.json').read_text())
assert result['status']=='FAILED' and result['native_processes']==1 and result['accepted_modules']==[]
assert result['source_commit']=='db7b9622445ad439e6a206e1f700a370bdae95c7'
out=json.loads((O/'job-outcomes.json').read_text())
assert str(out['run_id'])=='51985020796' and str(out['run_attempt'])=='1'
assert out['outcomes']=={'PREPARE_OUTCOME':'success','RUNTIME_OUTCOME':'success','NATIVE_OUTCOME':'failure'}
report=dict(schema='p196-actual20-full-original-archive-binding-v1',status='PASS_CUSTODY_ORIGINAL_PROOF_FAILED',archive=pin(Z.read_bytes()),files=files,original_inventory_members=599,all_member_paths_safe=True,all_member_crc_and_pins_verified=True,expected_candidate_members=len(expected),whole_candidate_binding=True,original_run=51985020796,original_job=160729996107,original_head=result['source_commit'],original_native_processes=1,accepted_modules=[],new_native_processes=0,provider_original_acquisitions=0,library_recovery_only=True)
raw=(json.dumps(report,indent=2)+'\n').encode();(B/'actual20_full_archive_binding.json').write_bytes(raw)
print(json.dumps(dict(status=report['status'],members=len(files),candidate_members=len(expected),report=pin(raw))))
