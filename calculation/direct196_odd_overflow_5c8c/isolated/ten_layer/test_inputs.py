#!/usr/bin/env python3
"""Small rejection fixtures for the seven-target original-input contract; no Lean or network."""
import copy, hashlib, importlib.util, json, os, tempfile, unittest, warnings, zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

def module(name):
    spec = importlib.util.spec_from_file_location(name,HERE/(name+".py"))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

prep, packages = module("prepare"),module("accepted_packages")
POLICY = json.loads((HERE/"policy.json").read_bytes())
D = lambda raw:hashlib.sha256(raw).hexdigest()

class Scope(unittest.TestCase):
    def test_exact_scope(self):
        prep.validate_scope(copy.deepcopy(POLICY))
    def reject(self, change):
        p = copy.deepcopy(POLICY)
        change(p)
        with self.assertRaises(ValueError):
            prep.validate_scope(p)
    def test_missing_input(self):
        self.reject(lambda p:p["required_history_modules"].pop())
    def test_duplicate_input(self):
        self.reject(lambda p:p["required_history_modules"].__setitem__(0,p["required_history_modules"][1]))
    def test_input_target_overlap(self):
        self.reject(lambda p:p["required_history_modules"].__setitem__(0,p["target_order"][0]))
    def test_extra_original(self):
        self.reject(lambda p:p["required_original_modules"].append("P196.Foreign"))
    def test_missing_target(self):
        self.reject(lambda p:p["target_order"].pop())
    def test_duplicate_target(self):
        self.reject(lambda p:p["target_order"].__setitem__(0,p["target_order"][1]))
    def test_fake_data_endpoint(self):
        self.reject(lambda p:p["targets"]["P196.Direct196Overflow.AZeroTenLayerData"]["endpoints"].append("fake"))
    def test_missing_theorem(self):
        self.reject(lambda p:p["targets"][p["target_order"][0]]["endpoints"].pop())
    def test_context_expansion(self):
        self.reject(lambda p:p["context_revalidation_modules"].append("P196.Foreign"))
    def test_extra_package(self):
        self.reject(lambda p:p["isolated_packages"].__setitem__("Foreign",{}))
    def test_core_order(self):
        self.reject(lambda p:p["isolated_packages"]["Core4"]["modules"].reverse())
    def test_cap_increase(self):
        self.reject(lambda p:p["limits"].__setitem__("proof_action_cpu_seconds",1201))

class Environment(unittest.TestCase):
    def pair(self):
        p = copy.deepcopy(POLICY)
        old = {key:copy.deepcopy(p[key]) for key in
               ("runtime","limits","utility_sha256","original","prior_acceptance")}
        runtime = {"status":"passed","compiler_sha256":p["runtime"]["compiler_sha256"],
                   "checker_sha256":p["runtime"]["checker_sha256"]}
        return runtime,old,p
    def test_exact(self):
        packages.check_environment(*self.pair())
    def test_original_metadata_extension_only(self):
        runtime,old,p = self.pair()
        for key in ("manifest_sha256","binding_sha256","ledger_sha256","toolchain"):
            old["original"].pop(key)
        packages.check_environment(runtime,old,p)
    def reject(self, change):
        r,o,p = self.pair()
        change(r,o,p)
        with self.assertRaises(ValueError):
            packages.check_environment(r,o,p)
    def test_failed_runtime(self):
        self.reject(lambda r,o,p:r.__setitem__("status","failed"))
    def test_compiler_mismatch(self):
        self.reject(lambda r,o,p:r.__setitem__("compiler_sha256","0"*64))
    def test_checker_mismatch(self):
        self.reject(lambda r,o,p:r.__setitem__("checker_sha256","0"*64))
    def test_original_run_mismatch(self):
        self.reject(lambda r,o,p:o["original"].__setitem__("run_id",1))
    def test_absent_original_identity(self):
        self.reject(lambda r,o,p:o.__setitem__("original",{}))
    def test_prior_report_mismatch(self):
        self.reject(lambda r,o,p:o["prior_acceptance"].__setitem__("report_sha256","0"*64))
    def test_original_cap_mismatch(self):
        self.reject(lambda r,o,p:o["limits"].__setitem__("proof_action_wall_seconds",1201))

class Archive(unittest.TestCase):
    def pack(self, root, body=b"{}\n", extra=None, duplicate=False):
        archive = root/"in.zip"
        with warnings.catch_warnings():
            warnings.simplefilter("ignore",UserWarning)
            with zipfile.ZipFile(archive,"w") as z:
                z.writestr("record.json",body)
                for name in packages.META:
                    z.writestr(name,b"{}\n")
                if extra:
                    z.writestr(extra,b"{}\n")
                if duplicate:
                    z.writestr("record.json",body)
        return archive,{"record.json":{"bytes":3,"sha256":D(b"{}\n")}}
    def test_exact_and_recheck(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root); dest=root/"out"; dest.mkdir()
            self.assertEqual(packages.unpack_fixed(archive,dest,files,True),{"record.json":{}})
            self.assertEqual(packages.unpack_fixed(archive,dest,files,False),{"record.json":{}})
    def test_altered_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root,b"[]\n"); dest=root/"out"; dest.mkdir()
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,True)
    def test_unlisted_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root,extra="unlisted.json"); dest=root/"out"; dest.mkdir()
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,True)
    def test_duplicate_zip_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root,duplicate=True); dest=root/"out"; dest.mkdir()
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,True)
    def test_changed_saved_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root); dest=root/"out"; dest.mkdir()
            packages.unpack_fixed(archive,dest,files,True)
            path=dest/"record.json"; path.chmod(0o644); path.write_bytes(b"[]\n")
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,False)
    def test_symlink_saved_member(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); archive,files=self.pack(root); dest=root/"out"; dest.mkdir()
            packages.unpack_fixed(archive,dest,files,True)
            path=dest/"record.json"; path.unlink(); other=root/"other"; other.write_bytes(b"{}\n")
            path.symlink_to(other)
            with self.assertRaises(ValueError): packages.unpack_fixed(archive,dest,files,False)
    def test_unsafe_relative(self):
        for name in ("../file","/file","a/../file","./file","a//file",""):
            with self.subTest(name=name):
                with self.assertRaises(ValueError): packages.checked_name(name)

if __name__ == "__main__":
    unittest.main()
