import argparse, copy, io, json, os, shutil, tarfile, tempfile, unittest
from pathlib import Path
from unittest.mock import patch
import archive_progress as p
class Test(unittest.TestCase):
 def setUp(self):
  self.t=tempfile.TemporaryDirectory(); self.r=Path(self.t.name); self.w=self.r/"work"; self.c=self.w/"lean/.lake"; self.c.mkdir(parents=True)
  self.data=b"\x00\xffbinary\x80\n"*41; self.f=self.c/"A.olean"; self.f.write_bytes(self.data); self.f.chmod(0o754)
  self.ns=1700000000123456789; os.utime(self.f,ns=(self.ns,self.ns)); (self.c/"kernel-replay-ok.json").write_text('{"prior":"exact-key"}\n')
  self.fp="a"*64; self.prep=b'{"exact":"preparation"}\n'; self.binding={"source_contract_commit":p.CONTRACT,"input_fingerprint":self.fp,"selected_packages":["K7C003"],"preparation_sha256":p.digest(self.prep)}
  self.a=argparse.Namespace(work=str(self.w),contract_root=str(self.r),archive=str(self.r/"a.zip"),package="K7C003",fingerprint=self.fp,provenance_json=str(self.r/"provenance.json"),output=str(self.r/"bundle"),bundle=str(self.r/"bundle"),expected_manifest_sha256="")
  self.key=f"archive-v1-K7C003-{self.fp}-51546968715-1-diagnostic"
  self.v={"schema":1,"origin":{"run_id":51546968715,"head_sha":"f"*40,"cache_key":self.key,"cache_ref":"refs/heads/maintenance/archive-parallel-20261223"},"capture":{"run_id":900,"run_attempt":1,"head_sha":"b"*40,"repository":p.REPO,"ref":"refs/heads/maintenance/archive-parallel-20261223"},"cache_restore":{"exact_hit":True,"matched_key":self.key,"metadata_observation_path":"cache-audit.json"}}
  Path(self.a.provenance_json).write_bytes(p.encode(self.v)); self.env=patch.dict(os.environ,{},clear=True); self.env.start()
  self.mock=patch.object(p,"validate_stage",return_value=(self.prep,self.binding)); self.validation=self.mock.start()
 def tearDown(self): self.mock.stop(); self.env.stop(); self.t.cleanup()
 def packed(self):
  r=p.pack(self.a); self.a.expected_manifest_sha256=r["manifest_sha256"]; shutil.rmtree(self.c); return r
 def mutate(self,edit=None,members=None):
  b=Path(self.a.bundle); m=json.loads((b/"progress-manifest.json").read_text())
  if members is not None:
   with tarfile.open(b/"lake-progress.tar.gz","w:gz") as out:
    for n,data,kind in members:
     ti=tarfile.TarInfo(n); ti.type=kind
     if kind==tarfile.SYMTYPE: ti.linkname="../outside"
     else: ti.size=len(data)
     out.addfile(ti,io.BytesIO(data) if ti.isreg() else None)
   q=b/"lake-progress.tar.gz"; m["payload"].update(bytes=q.stat().st_size,sha256=p.hash_file(q))
  if edit: edit(m)
  (b/"progress-manifest.json").write_bytes(p.encode(m)); self.a.expected_manifest_sha256=p.hash_file(b/"progress-manifest.json")
 def test_roundtrip_binary_mode_mtime_ledger(self):
  r=self.packed(); self.assertFalse(r["compiler_invoked"]); self.assertFalse(r["verification_claimed"]); r=p.restore(self.a); self.assertEqual(r["cache_files"],2)
  self.assertEqual(self.f.read_bytes(),self.data); self.assertEqual(self.f.stat().st_mtime_ns,self.ns); self.assertEqual(self.f.stat().st_mode&0o777,0o754)
  self.assertEqual((self.c/"kernel-replay-ok.json").read_text(),'{"prior":"exact-key"}\n'); self.assertEqual(self.validation.call_count,4)
 def test_canonical_rejection(self):
  self.validation.side_effect=ValueError("source changed")
  with self.assertRaisesRegex(ValueError,"source changed"): p.pack(self.a)
  self.assertFalse(Path(self.a.output).exists())
 def test_source_changed_during_pack(self):
  self.validation.side_effect=[(self.prep,self.binding),(b"changed",self.binding)]
  with self.assertRaisesRegex(ValueError,"inputs changed"): p.pack(self.a)
  self.assertFalse(Path(self.a.output).exists())
 def test_symlink_file(self):
  (self.c/"bad").symlink_to(self.f)
  with self.assertRaisesRegex(ValueError,"linked"): p.pack(self.a)
 def test_symlink_directory(self):
  (self.c/"bad").symlink_to(self.c,target_is_directory=True)
  with self.assertRaisesRegex(ValueError,"linked"): p.pack(self.a)
 def test_no_overwrite_or_merge(self):
  r=p.pack(self.a); self.a.expected_manifest_sha256=r["manifest_sha256"]
  with self.assertRaisesRegex(ValueError,"output exists"): p.pack(self.a)
  with self.assertRaisesRegex(ValueError,"absent"): p.restore(self.a)
 def test_exact_hit_and_key(self):
  v=copy.deepcopy(self.v); v["cache_restore"]["exact_hit"]=False
  with self.assertRaisesRegex(ValueError,"exact cache hit"): p.validate_provenance(v,self.a)
  v=copy.deepcopy(self.v); v["origin"]["cache_key"]=self.key.replace("K7C003","K7C004")
  with self.assertRaisesRegex(ValueError,"does not bind"): p.validate_provenance(v,self.a)
 def test_capture_matches_environment(self):
  with patch.dict(os.environ,{"GITHUB_SHA":"c"*40}):
   with self.assertRaisesRegex(ValueError,"environment"): p.validate_provenance(self.v,self.a)
 def test_manifest_and_payload_hashes(self):
  self.packed(); self.a.expected_manifest_sha256="0"*64
  with self.assertRaisesRegex(ValueError,"trusted artifact"): p.restore(self.a)
  self.a.expected_manifest_sha256=p.hash_file(Path(self.a.bundle)/"progress-manifest.json"); q=Path(self.a.bundle)/"lake-progress.tar.gz"; q.write_bytes(q.read_bytes()+b"changed")
  with self.assertRaisesRegex(ValueError,"payload size/digest"): p.restore(self.a)
 def test_source_binding(self):
  self.packed(); self.mutate(lambda m:m["binding"].update(input_fingerprint="b"*64))
  with self.assertRaisesRegex(ValueError,"different canonical"): p.restore(self.a)
 def test_exact_preparation(self):
  self.packed(); (Path(self.a.bundle)/"archive-preparation.json").write_bytes(self.prep+b" ")
  with self.assertRaisesRegex(ValueError,"byte-for-byte"): p.restore(self.a)
 def test_traversal_absolute_backslash(self):
  self.packed()
  for n in ("../outside","/outside","a\\outside"):
   self.mutate(members=[(n,b"x",tarfile.REGTYPE)])
   with self.assertRaises(ValueError): p.restore(self.a)
   self.assertFalse(self.c.exists()); self.assertFalse((self.w/"lean/outside").exists())
 def test_duplicate_tar(self):
  self.packed(); self.mutate(members=[("A.olean",self.data,tarfile.REGTYPE)]*2)
  with self.assertRaisesRegex(ValueError,"duplicate"): p.restore(self.a)
  self.assertFalse(self.c.exists())
 def test_symlink_tar(self):
  self.packed(); self.mutate(members=[("A.olean",b"",tarfile.SYMTYPE)])
  with self.assertRaisesRegex(ValueError,"linked"): p.restore(self.a)
 def test_missing_and_corrupt_member(self):
  self.packed(); self.mutate(members=[("A.olean",self.data,tarfile.REGTYPE)])
  with self.assertRaisesRegex(ValueError,"lacks listed"): p.restore(self.a)
  self.mutate(members=[("A.olean",b"x"*len(self.data),tarfile.REGTYPE)])
  with self.assertRaisesRegex(ValueError,"contents differ"): p.restore(self.a)
  self.assertFalse(self.c.exists())
 def test_duplicate_manifest(self):
  self.packed(); self.mutate(lambda m:m["cache_files"].append(m["cache_files"][0].copy()))
  with self.assertRaisesRegex(ValueError,"duplicate"): p.restore(self.a)
 def live_attempt(self):
  self.a.attempt_receipt=str(self.r/"receipt.json")
  Path(self.a.attempt_receipt).write_text(json.dumps({"input_fingerprint":self.fp,"status":"failed","return_code":1}))
  self.v["source_kind"]="current-canonical-attempt"
  self.v["origin"].update(run_id=900,head_sha="b"*40,cache_key=f"archive-v1-K7C003-{self.fp}-900-1-diagnostic")
  Path(self.a.provenance_json).write_bytes(p.encode(self.v))
 def test_current_failed_attempt_progress_is_preserved_without_acceptance(self):
  self.live_attempt(); r=self.packed()
  self.assertFalse(r["verification_claimed"])
  m=json.loads((Path(self.a.bundle)/"progress-manifest.json").read_text())
  self.assertEqual(m["provenance"]["canonical_attempt"]["status"],"failed")
  self.assertEqual((Path(self.a.bundle)/"origin-attempt-receipt.json").read_bytes(),Path(self.a.attempt_receipt).read_bytes())
  p.restore(self.a); self.assertEqual(self.f.read_bytes(),self.data)
 def test_current_attempt_cannot_claim_foreign_run(self):
  self.live_attempt(); self.v["origin"]["head_sha"]="f"*40
  with self.assertRaisesRegex(ValueError,"current workflow"):
   p.validate_provenance(self.v,self.a)
 def test_current_attempt_receipt_must_match_source(self):
  self.live_attempt(); Path(self.a.attempt_receipt).write_text(json.dumps({"input_fingerprint":"b"*64,"status":"failed"}))
  with self.assertRaisesRegex(ValueError,"different inputs"):
   p.pack(self.a)
 def test_retained_attempt_receipt_cannot_change(self):
  self.live_attempt(); self.packed()
  (Path(self.a.bundle)/"origin-attempt-receipt.json").write_bytes(b"changed")
  with self.assertRaisesRegex(ValueError,"producer attempt"):
   p.restore(self.a)

if __name__=="__main__": unittest.main(verbosity=2)

