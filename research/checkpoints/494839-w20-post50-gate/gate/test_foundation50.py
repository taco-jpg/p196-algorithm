"""Bounded Python archive/provenance fixtures; no Lean invocation."""
from __future__ import annotations
import argparse, copy, hashlib, importlib.util, io, json, os, stat, subprocess
import sys, tarfile, tempfile, unittest, zipfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
def module(name, filename):
    spec = importlib.util.spec_from_file_location(name, HERE / filename)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value
F = module("foundation_fixture", "foundation50.py")
G = module("gate_fixture", "gate.py")
SAFE = vars(module("safe_fixture", "generic_cache.py"))
REJECTION = (AssertionError, SAFE["IntakeError"])
def pin(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest()}
def zip_case(rows):
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w") as packed:
        for name, data, mode in rows:
            info = zipfile.ZipInfo(name); info.external_attr = mode << 16
            packed.writestr(info, data)
    raw = stream.getvalue()
    return raw, dict(pin(raw), zip_members=len(rows))
def tar_case(rows, directory):
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w") as packed:
        for name, data, kind in rows:
            info = tarfile.TarInfo(name); info.type = kind
            if kind == tarfile.SYMTYPE:
                info.linkname = "/outside"; packed.addfile(info)
            else:
                info.size = len(data); packed.addfile(info, io.BytesIO(data))
    result = subprocess.run(["zstd","-q","-T1","-c"], input=stream.getvalue(), capture_output=True, check=True)
    path = Path(directory) / "case.zst"; path.write_bytes(result.stdout)
    return path
class Actual(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cfg = json.loads(Path(ARGS.config).read_text())
        cls.root = Path(ARGS.compact); cls.full = Path(ARGS.closure)
        cls.cmap = json.loads((cls.root/"cache-files.json").read_text())
        cls.fmap = json.loads((cls.full/"cache-files.json").read_text())
        cls.compact = F.scan_archive(cls.root/"lake.tar.zst",cls.cmap,SAFE)
        cls.complete = F.scan_archive(cls.full/"lake.tar.zst",cls.fmap,SAFE)
        cls.receipt = json.loads((cls.root/"verification.json").read_text())
        cls.binding = json.loads((cls.root/"cache-binding.json").read_text())
        cls.ledger = SAFE["ledger_data"](cls.complete[cls.fmap["ledger"]])
        cls.objects = {}
        for m in cls.fmap["modules"]:
            info = SAFE["object_info"](cls.complete,m,cls.receipt["toolchain"])
            cls.objects[m] = {"actual_object_key":info["computed_key"],
              "olean_sha256":info[".olean"]["sha256"],"trace_sha256":info[".trace"]["sha256"]}
    def test_actual_compact_zip(self):
        rows=F.zip_members(Path(ARGS.accepted_zip).read_bytes(),self.cfg["accepted50_publication"]["zip"],SAFE)
        self.assertEqual(len(rows),8)
        self.assertEqual(rows["verification.json"],(self.root/"verification.json").read_bytes())
    def test_actual_closure_zip(self):
        rows=F.zip_members(Path(ARGS.closure_zip).read_bytes(),self.cfg["accepted50_full_closure"]["zip"],SAFE)
        source=json.loads(rows["artifact-source.json"])
        self.assertEqual(len(rows),112)
        self.assertEqual(source["status"],F.LABEL)
        self.assertEqual(set(rows),set(source["preserved_files"])|{"artifact-source.json","lake.tar.zst"})
    def test_actual_full87_map(self):
        value=F.closure_manifest(self.fmap,self.cfg["expected_existing87_sha256"],SAFE)
        self.assertEqual(len(value["modules"]),87); self.assertEqual(len(value["files"]),610)
    def test_actual_compact_subset_and_ledger(self):
        self.assertEqual(len(self.compact),351); self.assertEqual(len(self.complete),610)
        for name,raw in self.compact.items(): self.assertEqual(self.complete[name],raw)
    def test_actual_all50_keys(self):
        keys=self.receipt["phases"]["kernel_replay"]["accepted_module_keys"]
        self.assertEqual(len(keys),50)
        for m,key in keys.items():
            self.assertEqual(self.objects[m]["actual_object_key"],key)
            self.assertEqual(self.ledger.get(m),key)
    def test_actual_seven_ledger_absences(self):
        missing={m for m,o in self.objects.items() if self.ledger.get(m)!=o["actual_object_key"]}
        self.assertEqual(missing,set(self.cfg["accepted50_full_closure"]["unselected_without_ledger"]))
        self.assertTrue(all(self.ledger.get(m) is None for m in missing))
    def test_actual_prior_resource_map(self):
        rows=F.prior_costs(self.cfg,self.binding,self.objects,{"numeric_cost":G.numeric_cost})
        self.assertEqual(set(rows),set(self.objects))
        self.assertTrue(all(x["known_same_object_compile_replay_seconds"]<=1200 for x in rows.values()))
        self.assertTrue(all(x["zero_lifetime_cost_inferred"] is False for x in rows.values()))
    def test_resource_mismatch_cases(self):
        for field,value in [("actual_object_key","0"*64),("known_same_object_compile_replay_seconds",1201),
                            ("recognized_current_compile_replay_seconds",999)]:
            with self.subTest(field=field):
                broken=copy.deepcopy(self.binding)
                m=next(iter(broken["current_object_resource_costs"]))
                broken["current_object_resource_costs"][m][field]=value
                with self.assertRaises(REJECTION):
                    F.prior_costs(self.cfg,broken,self.objects,{"numeric_cost":G.numeric_cost})
    def test_resource_missing_module(self):
        broken=copy.deepcopy(self.binding)
        broken["current_object_resource_costs"].pop(next(iter(broken["current_object_resource_costs"])))
        with self.assertRaises(REJECTION):
            F.prior_costs(self.cfg,broken,self.objects,{"numeric_cost":G.numeric_cost})
    def test_closure_cannot_promote_partial_label(self):
        broken=copy.deepcopy(self.fmap); broken["status"]="accepted"
        with self.assertRaises(REJECTION):
            F.closure_manifest(broken,self.cfg["expected_existing87_sha256"],SAFE)
    def test_closure_cross_module_output(self):
        broken=copy.deepcopy(self.fmap); m=next(iter(broken["modules"]))
        broken["modules"][m]=sorted(broken["modules"][m]+[".lake/build/lib/lean/Other.olean"])
        with self.assertRaises(REJECTION):
            F.closure_manifest(broken,self.cfg["expected_existing87_sha256"],SAFE)
    def test_closure_missing_module(self):
        broken=copy.deepcopy(self.fmap); broken["modules"].pop(next(iter(broken["modules"])))
        with self.assertRaises(REJECTION):
            F.closure_manifest(broken,self.cfg["expected_existing87_sha256"],SAFE)
class Malformed(unittest.TestCase):
    def test_wrong_zip_digest_and_count(self):
        for key,value in [("sha256","0"*64),("zip_members",2)]:
            with self.subTest(field=key):
                raw,expected=zip_case([("a",b"ok",stat.S_IFREG|0o644)]); expected[key]=value
                with self.assertRaises(REJECTION): F.zip_members(raw,expected,SAFE)
    def test_zip_case_collision(self):
        raw,expected=zip_case([("a",b"1",stat.S_IFREG|0o644),("A",b"2",stat.S_IFREG|0o644)])
        with self.assertRaises(REJECTION): F.zip_members(raw,expected,SAFE)
    def test_zip_symlink_and_traversal(self):
        for row in [("a",b"/outside",stat.S_IFLNK|0o777),("../outside",b"x",stat.S_IFREG|0o644)]:
            with self.subTest(name=row[0]):
                raw,expected=zip_case([row])
                with self.assertRaises(REJECTION): F.zip_members(raw,expected,SAFE)
    def check_tar(self,rows,expected):
        with tempfile.TemporaryDirectory() as directory:
            path=tar_case(rows,directory)
            with self.assertRaises(REJECTION): F.scan_archive(path,{"files":expected},SAFE)
    def test_tar_extra_and_duplicate(self):
        expected={"a":dict(pin(b"1"),archive_type="regular")}
        for extra in [("b",b"2",tarfile.REGTYPE),("a",b"1",tarfile.REGTYPE)]:
            with self.subTest(name=extra[0]):
                self.check_tar([("a",b"1",tarfile.REGTYPE),extra],expected)
    def test_tar_symlink(self):
        self.check_tar([("a",b"",tarfile.SYMTYPE)],{"a":dict(pin(b""),archive_type="regular")})
    def test_tar_wrong_digest(self):
        self.check_tar([("a",b"1",tarfile.REGTYPE)],{"a":dict(pin(b"2"),archive_type="regular")})
    def test_tar_missing_member(self):
        self.check_tar([("a",b"1",tarfile.REGTYPE)],{"a":dict(pin(b"1"),archive_type="regular"),
                                                "b":dict(pin(b"2"),archive_type="regular")})
    def test_resource_nonfinite_bool_and_range(self):
        for value in [float("inf"),float("nan"),True,-1,1201]:
            with self.subTest(value=value): self.assertFalse(G.numeric_cost(value))
class OriginalRun(unittest.TestCase):
    def helper(self,failed_step=None,conclusion="failure"):
        steps=[{"number":n,"name":name,"status":"completed","conclusion":c}
               for n,(name,c) in F.EXPECTED_STEPS.items()]
        if failed_step is not None:
            next(s for s in steps if s["number"]==failed_step)["conclusion"]="failure"
        run={"status":"completed","conclusion":conclusion,"head_sha":F.ORIGINAL_SOURCE,
             "head_branch":F.ORIGINAL_BRANCH,"run_attempt":1,"event":"push","path":F.ORIGINAL_WORKFLOW}
        job={"id":F.ORIGINAL_JOB,"status":"completed","conclusion":"failure","steps":steps}
        return {"api":lambda path: {"jobs":[job]} if "/jobs?" in path else run}
    def test_original_failure_preserved(self):
        row=F.original_run(self.helper())
        self.assertEqual(row["conclusion"],"failure"); self.assertEqual(row["mathematical_stages"],"success")
    def test_relabelled_whole_run_rejected(self):
        with self.assertRaises(REJECTION): F.original_run(self.helper(conclusion="success"))
    def test_failed_mathematics_or_resource_rejected(self):
        for n in [19,24]:
            with self.subTest(step=n):
                with self.assertRaises(REJECTION): F.original_run(self.helper(failed_step=n))
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    for name in ["config","compact","closure","accepted-zip","closure-zip"]:
        parser.add_argument("--"+name,required=True)
    ARGS,remaining=parser.parse_known_args()
    os.environ.setdefault("GITHUB_REPOSITORY","taco-jpg/p196-algorithm")
    unittest.main(argv=[sys.argv[0]]+remaining)
