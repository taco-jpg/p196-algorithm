"""Bounded exact-archive and confined-write fixtures; no compiler or live cache access."""
from __future__ import annotations
import argparse, copy, hashlib, io, json, os, resource, runpy, sys, tempfile, time, unittest
from pathlib import Path

def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()

parser = argparse.ArgumentParser()
parser.add_argument("--helpers", required=True)
parser.add_argument("--inputs", required=True)
parser.add_argument("--zip", required=True)
parser.add_argument("--record", required=True)
args = parser.parse_args()
root = Path(args.helpers).resolve()
cfg = json.loads(Path(args.inputs).read_bytes())
pins = cfg["partial_retry"]
api = runpy.run_path(str(root / "partial23.py"))
foundation = runpy.run_path(str(root / "foundation50.py"))
safe = runpy.run_path(str(root / "generic_cache.py"))
raw = Path(args.zip).read_bytes()

class Partial23(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workspace = tempfile.TemporaryDirectory(prefix="partial23-fixtures-")
        cls.temp = Path(cls.workspace.name)
        cls.bundle = api["authenticate"](raw, pins, cfg, foundation, safe, cls.temp)

    @classmethod
    def tearDownClass(cls):
        cls.workspace.cleanup()

    def fresh(self):
        own = tempfile.TemporaryDirectory(prefix="partial23-write-fixture-")
        self.addCleanup(own.cleanup)
        repo = Path(own.name)
        target = repo / "lean" / api["LEDGER"]
        target.parent.mkdir(parents=True)
        target.write_bytes(self.bundle["ledger_raw"])
        return repo, {"ledger_raw":self.bundle["ledger_raw"]}

    def test_actual_139_and_751_member_authentication(self):
        self.assertEqual(len(self.bundle["files"]),139)
        self.assertEqual(len(self.bundle["members"]),751)
        self.assertEqual(set(self.bundle["objects"]),api["REUSED"])
        self.assertTrue(all(m not in self.bundle["ledger"] for m in api["REUSED"]))

    def test_original_zip_tampering_rejected(self):
        with self.assertRaises(safe["IntakeError"]):
            api["authenticate"](raw[:-1]+bytes([raw[-1]^1]),pins,cfg,foundation,safe,self.temp)

    def test_extra_restored_output_rejected(self):
        changed=copy.deepcopy(pins)
        changed["output_files"][".lake/build/lib/lean/P196/Other.olean"]={"bytes":0,"sha256":"0"*64}
        with self.assertRaises(AssertionError):
            api["authenticate"](raw,changed,cfg,foundation,safe,self.temp)

    def test_changed_reuse_scope_rejected(self):
        changed=copy.deepcopy(pins)
        changed["reuse_modules"].append("P196.W20ScalarT240.Terminal53C13Boundary")
        with self.assertRaises(AssertionError):
            api["authenticate"](raw,changed,cfg,foundation,safe,self.temp)

    def test_all140_outputs_install_without_ledger_change(self):
        repo,plan=self.fresh()
        result=api["install_outputs"](repo,pins,self.bundle,plan,safe)
        self.assertEqual(len(result),140)
        self.assertEqual((repo/"lean"/api["LEDGER"]).read_bytes(),plan["ledger_raw"])
        for name in pins["output_files"]:
            self.assertEqual((repo/"lean"/name).read_bytes(),self.bundle["members"][name])

    def test_existing_target_rejected_before_writes(self):
        repo,plan=self.fresh()
        name=next(iter(pins["output_files"]))
        p=repo/"lean"/name;p.parent.mkdir(parents=True);p.write_bytes(b"unbound")
        with self.assertRaises(AssertionError):
            api["install_outputs"](repo,pins,self.bundle,plan,safe)
        self.assertEqual(p.read_bytes(),b"unbound")
        self.assertEqual((repo/"lean"/api["LEDGER"]).read_bytes(),plan["ledger_raw"])

    def test_symlink_output_parent_rejected(self):
        repo,plan=self.fresh()
        outside=repo/"outside";outside.mkdir()
        build=repo/"lean/.lake/build";build.symlink_to(outside,target_is_directory=True)
        with self.assertRaises((AssertionError,OSError)):
            api["install_outputs"](repo,pins,self.bundle,plan,safe)
        self.assertEqual(list(outside.iterdir()),[])
        self.assertEqual((repo/"lean"/api["LEDGER"]).read_bytes(),plan["ledger_raw"])

    def test_inherited_compile_cost_cannot_be_reset(self):
        changed=copy.deepcopy(pins)
        module="P196.W20ScalarT240.StationaryNineTail"
        changed["objects"][module]["recognized_same_object_compile_seconds"]=0
        with self.assertRaises(AssertionError):
            api["authenticate"](raw,changed,cfg,foundation,safe,self.temp)

    def test_inherited_cost_origin_cannot_change(self):
        changed=copy.deepcopy(pins)
        module="P196.W20ScalarT240.StationaryNineTail"
        changed["objects"][module]["compile_cost_source_run"]=51652801283
        with self.assertRaises(AssertionError):
            api["authenticate"](raw,changed,cfg,foundation,safe,self.temp)

    def test_changed_ledger_rejected_before_writes(self):
        repo,plan=self.fresh()
        p=repo/"lean"/api["LEDGER"];p.write_bytes(b"{}\n")
        with self.assertRaises(AssertionError):
            api["install_outputs"](repo,pins,self.bundle,plan,safe)
        self.assertEqual(p.read_bytes(),b"{}\n")
        self.assertFalse((repo/"lean/.lake/build").exists())

start=time.monotonic()
stream=io.StringIO()
result=unittest.TextTestRunner(stream=stream,verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(Partial23))
log=stream.getvalue();sys.stdout.write(log)
record={"schema":"p196-partial23-fixtures-v1","status":"passed" if result.wasSuccessful() else "failed",
 "tests_run":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
 "elapsed_seconds":time.monotonic()-start,"inputs_sha256":sha(args.inputs),
 "helper_sha256":sha(root/"partial23.py"),"test_source_sha256":sha(__file__),
 "foundation_sha256":sha(root/"foundation50.py"),"safe_io_sha256":sha(root/"generic_cache.py"),
 "source_commit":os.environ.get("GITHUB_SHA"),"log_sha256":hashlib.sha256(log.encode()).hexdigest(),
 "process_virtual_memory_limit_bytes":resource.getrlimit(resource.RLIMIT_AS)[0],
 "compiler_or_checker_executed":False,"live_cache_or_ledger_modified":False,
 "writes":"isolated TemporaryDirectory fixtures and explicit receipt only"}
Path(args.record).write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
raise SystemExit(0 if result.wasSuccessful() and result.testsRun==10 else 1)
