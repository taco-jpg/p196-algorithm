from pathlib import Path,PurePosixPath
import json,hashlib,zipfile,stat,os
B=Path(__file__).resolve().parent
Z=B.parent/'original_artifacts/P196_ActualPairedTwenty_R1_51995134601_Original.zip'
O=B.parent/'original_artifacts/actual20_r1_original_full'
expected=json.loads((B/'actual20_r1_expected_archive_files.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
assert Z.stat().st_size==102605718
assert hashlib.file_digest(Z.open('rb'),'sha256').hexdigest()=='85b708ffbcb9c9e316af8e8098d5174c9a405254ab8d6db9b31f68e40f385ba5'
assert os.getxattr(Z,'user.library-file-id').decode()=='libfile_beea65f6cc948191bc62cdb59029c89d'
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
assert result['source_commit']=='8be9eb410e99317cf99dbf661dfadf810d31d326'
out=json.loads((O/'job-outcomes.json').read_text())
assert str(out['run_id'])=='51995134601' and str(out['run_attempt'])=='1'
assert out['outcomes']=={'PREPARE_OUTCOME':'success','RUNTIME_OUTCOME':'success','NATIVE_OUTCOME':'failure'}
report=dict(schema='p196-actual20-r1-full-original-archive-binding-v1',status='PASS_CUSTODY_ORIGINAL_PROOF_FAILED',archive=pin(Z.read_bytes()),files=files,original_inventory_members=599,all_member_paths_safe=True,all_member_crc_and_pins_verified=True,expected_candidate_members=len(expected),whole_candidate_binding=True,original_run=51995134601,original_job=160762119183,original_head=result['source_commit'],original_native_processes=1,accepted_modules=[],new_native_processes=0,provider_original_acquisitions=0,library_saved_original=True)
raw=(json.dumps(report,indent=2)+'\n').encode();(B/'actual20_r1_full_archive_binding.json').write_bytes(raw)
print(json.dumps(dict(status=report['status'],members=len(files),candidate_members=len(expected),report=pin(raw))))
