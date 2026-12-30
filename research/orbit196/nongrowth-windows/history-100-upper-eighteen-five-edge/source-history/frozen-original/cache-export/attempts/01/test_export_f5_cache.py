#!/usr/bin/env python3
"""Pure byte-binding fixtures. No fixture is a Lean object or proof receipt."""
import hashlib, io, json, tempfile, unittest, zipfile
from pathlib import Path
from export_f5_cache import Rejected, module_record, source_path, report_from_zip, source_records

class BindingTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.module = "P196.Agent124FourDigit.A124F5Tree"
        self.base = source_path(self.root / "build/lib/lean", self.module)
        self.base.parent.mkdir(parents=True)
        self.obj, self.trace = b"NONLEAN-OBJECT-FIXTURE", b"LAKE-TRACE-FIXTURE"
        self.base.with_suffix(".olean").write_bytes(self.obj)
        self.base.with_suffix(".trace").write_bytes(self.trace)
        self.toolchain = "leanprover/lean4:v4.19.0"
        self.key = hashlib.sha256(self.toolchain.encode()+self.obj+self.trace).hexdigest()
        self.record = {"git_blob":"0"*40}
        self.ledger = {self.module:self.key}
    def tearDown(self):
        self.tmp.cleanup()
    def check(self):
        return module_record(self.module,self.record,self.root,self.toolchain,self.ledger)
    def test_exact_fixture(self):
        self.assertEqual(self.check()["replay_key"],self.key)
    def test_object_change_rejected(self):
        self.base.with_suffix(".olean").write_bytes(self.obj+b"changed")
        with self.assertRaises(Rejected): self.check()
    def test_trace_change_rejected(self):
        self.base.with_suffix(".trace").write_bytes(self.trace+b"changed")
        with self.assertRaises(Rejected): self.check()
    def test_stale_ledger_rejected(self):
        self.ledger[self.module]="0"*64
        with self.assertRaises(Rejected): self.check()
    def test_wrong_toolchain_rejected(self):
        self.toolchain="leanprover/lean4:v4.20.0"
        with self.assertRaises(Rejected): self.check()
    def test_missing_trace_rejected(self):
        self.base.with_suffix(".trace").unlink()
        with self.assertRaises(Rejected): self.check()
    def test_common_provider_identity_required(self):
        self.record["object_sha256"]="f"*64
        with self.assertRaises(Rejected): self.check()
    def test_common_provider_exact_identity(self):
        self.record["object_sha256"]=hashlib.sha256(self.obj).hexdigest()
        self.assertEqual(self.check()["object_bytes"],len(self.obj))
    def test_path_escape_rejected(self):
        with self.assertRaises(Rejected): source_path(self.root,"P196../../escape")
    def test_duplicate_reports_rejected(self):
        data=io.BytesIO()
        with zipfile.ZipFile(data,"w") as archive:
            archive.writestr("a/p196-active-verification.json","{}")
            archive.writestr("b/p196-active-verification.json","{}")
        with self.assertRaises(Rejected): report_from_zip(data.getvalue())
    def test_exact84_partition(self):
        manifest=json.loads(Path(__file__).with_name("INPUT.json").read_text())
        export,common,_=source_records(manifest)
        self.assertEqual(len(export),84)
        self.assertEqual(len(common),16)
        self.assertFalse(any(x.endswith("Entries") or x.endswith("Final") for x in export))
    def test_extra_target_rejected(self):
        manifest=json.loads(Path(__file__).with_name("INPUT.json").read_text())
        manifest["export_modules"].append({"module":"P196.Agent124FourDigit.A124F5Entries","git_blob":"0"*40})
        with self.assertRaises(Rejected): source_records(manifest)

if __name__=="__main__":
    unittest.main()
