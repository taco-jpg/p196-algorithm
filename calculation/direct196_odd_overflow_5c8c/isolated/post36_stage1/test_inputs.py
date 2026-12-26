#!/usr/bin/env python3
"""Original-record and confinement fixtures; no compiler, archive download or proof replay."""
import copy, hashlib, importlib.util, json, os, tempfile, unittest
from pathlib import Path
from unittest.mock import patch
ROOT = Path(__file__).resolve().parents[4]
CONTROL = ROOT/"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
OLD = ROOT/"calculation/direct196_odd_overflow_5c8c/isolated/post17"
ORIGINAL = ROOT/"calculation/direct196_odd_overflow_5c8c/verification/post17_36_62_completed_original"
def load(name,path):
    spec = importlib.util.spec_from_file_location(name,path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
common = load("post36_fixture_common",CONTROL/"common.py")
resume = load("post36_fixture_completed36",CONTROL/"completed36.py")
previous = load("unchanged_original33_fixtures",OLD/"test_resume_thirty_three.py")
CASES = json.loads((CONTROL/"input_fixture_cases.json").read_bytes())

def set_value(container,path,value):
    for key in path[:-1]:
        container = container[key]
    if isinstance(container,dict):
        if path[-1] not in container:
            raise AssertionError("fixture must mutate an existing original field")
    elif not isinstance(path[-1],int) or not 0 <= path[-1] < len(container):
        raise AssertionError("fixture must mutate an existing original index")
    container[path[-1]] = copy.deepcopy(value)

class OriginalStageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads((CONTROL/"policy.json").read_bytes())
        cls.old = json.loads((OLD/"policy.json").read_bytes())
        cls.cfg = json.loads((CONTROL/"completed36.json").read_bytes())
        previous.CompleteContractTests.setUpClass()
        cls.prior = previous.CompleteContractTests().check()
        cls.records = {}
        for name,pin in cls.cfg["files"].items():
            if name.endswith(".json"):
                raw = (ORIGINAL/name).read_bytes()
                assert len(raw) == pin["bytes"] and common.sha(raw) == pin["sha256"]
                cls.records[name] = json.loads(raw)
        cls.packages = previous.resume.load_packages(ROOT,cls.old)
        cls.utility = common.load(ROOT,cls.old["utility_path"],cls.old["utility_sha256"],
                                  "post36_fixture_original_utility")

    def check_complete(self,case=None):
        records,cfg,prior = copy.deepcopy((self.records,self.cfg,self.prior))
        if case:
            set_value({"records":records,"cfg":cfg,"prior":prior}[case["area"]],
                      case["path"],case["value"])
        resume.check_spec(cfg)
        return resume.check_complete_records(records,self.old,cfg,prior,previous.resume)

    def check_native(self,name,case=None):
        index = self.old["target_order"].index(name)
        prefix = "targets/"+str(index).zfill(2)+"_"+name.rsplit(".",1)[1]+"/"
        native,local = copy.deepcopy((self.records[prefix+"target-0.json"],
                                      self.records[prefix+"execution.json"]))
        if case:
            set_value({"native":native,"local":local}[case["area"]],case["path"],case["value"])
            local["targets"][name] = copy.deepcopy(native)
            local["actions"] = [copy.deepcopy(native[k])
                               for k in ("build","replay","endpoint_audit")]
        return resume.check_native_record(name,native,local,self.old,
            self.records["runtime.json"],ORIGINAL,self.utility,self.packages,
            self.records["execution.json"]["targets"][name],common)

    def test_original_36_contracts_and_144_actions(self):
        leaves = self.check_complete()
        self.assertEqual(set(leaves),set(self.old["target_order"]))
        self.assertEqual(sum(len(x["endpoints"]) for x in leaves.values()),62)
        self.assertEqual(len(leaves)*4,144)

    def test_last_three_original_action_and_full_type_records(self):
        for name in self.old["target_order"][33:]:
            with self.subTest(module=name):
                self.assertEqual(self.check_native(name),self.records["execution.json"]["targets"][name]["axioms"])

    def test_restore_tree_all_twelve_original_validator_apis(self):
        layers = resume.load_layers(ROOT,self.old,common)
        self.assertEqual([key for key,_ in layers],resume.LAYERS)
        self.assertEqual(len(layers),12)
        self.assertFalse(hasattr(layers[-1][1],"export_config"))
        for key,module in layers:
            expected = {"original":self.old[key]["original"],"files":self.old[key]["files"],
                "prefix":"post17-36-isolated/","export_status":"EXACT_FAILED_RUN_OUTPUTS_EXTRACTED"}
            self.assertEqual(layers[0][1].export_config(self.old[key]),expected)
            self.assertTrue(callable(module.fixed_members))
            self.assertTrue(callable(module.check_api))
            if key != "resume_completed":
                self.assertEqual(module.export_config(self.old[key]),expected)
        old = copy.deepcopy(self.old)
        with tempfile.TemporaryDirectory() as directory:
            legacy = Path(directory)/"legacy"
            legacy.mkdir()
            base,nodes,unpacked = legacy,[],{}
            for key,module in layers:
                archive = base/"complete_resume/original-outputs.zip"
                archive.parent.mkdir(parents=True)
                archive.write_bytes(b"API fixture; parser tested separately")
                old[key]["transport"]["artifact_bytes"] = archive.stat().st_size
                old[key]["transport"]["artifact_sha256"] = common.digest(archive)
                dest = base/"complete_resume/original"
                dest.mkdir()
                nodes.append((key,module,dest))
                base = dest
            for i in reversed(range(len(nodes))):
                key,module,dest = nodes[i]
                spec = old[key]
                policy = {layers[i+1][0]:old[layers[i+1][0]]} if i+1 < len(layers) else {}
                (dest/"policy.json").write_text(json.dumps(policy,sort_keys=True)+"\n")
                spec["original_policy_sha256"] = common.digest(dest/"policy.json")
                if "original_execution_sha256" in spec:
                    (dest/"execution.json").write_text("{}\n")
                    spec["original_execution_sha256"] = common.digest(dest/"execution.json")
                unpacked[dest] = {"policy.json":policy}
                origin = spec["original"]
                api = {
                    "artifact.original.json":{"id":origin["artifact_id"],"name":origin["artifact_name"],
                        "size_in_bytes":origin["artifact_bytes"],"digest":"sha256:"+origin["artifact_sha256"],
                        "expired":False,"workflow_run":{"id":origin["run_id"],"head_sha":origin["source_commit"]}},
                    "run.original.json":{"id":origin["run_id"],"head_sha":origin["source_commit"],
                        "run_attempt":1,"status":"completed","conclusion":origin["conclusion"]},
                    "job.original.json":{"id":origin["job_id"],"run_id":origin["run_id"],
                        "status":"completed","conclusion":origin["conclusion"]}}
                exported = {field:origin[field] for field in
                    ("source_commit","run_id","job_id","artifact_id","artifact_bytes","artifact_sha256")}
                exported.update(status="EXACT_FAILED_RUN_OUTPUTS_EXTRACTED",Lean_invocations=0,
                    ledger_writes=0,ref_updates=0,new_acceptance_claimed=False,
                    members=[{"member":"post17-36-isolated/"+name,**pin}
                        for name,pin in spec["files"].items()])
                api["receipt.json"] = exported
                for name,record in api.items():
                    (dest/name).write_text(json.dumps(record,sort_keys=True)+"\n")
            def unpack(_archive,dest,*_args):
                return unpacked[dest]
            with patch.object(resume,"load_layers",return_value=layers), \
                 patch.object(layers[0][1],"load_packages",return_value=self.packages), \
                 patch.object(layers[0][1],"unpack_exact_outer_container",side_effect=unpack), \
                 patch.object(self.packages,"unpack_fixed",side_effect=unpack), \
                 patch.object(self.packages,"validate_export",wraps=self.packages.validate_export) as exported:
                actual,views = resume.restore_tree(ROOT,legacy,old,common,False)
            self.assertEqual(actual,layers)
            self.assertEqual(set(views),set(self.old["target_order"][:33]))
            self.assertEqual(exported.call_count,12)
            for (key,module,dest),call in zip(nodes,exported.call_args_list):
                self.assertEqual(call.args[0],dest)
                self.assertEqual(call.args[1],layers[0][1].export_config(old[key]))
                self.assertIs(call.args[2],module.check_api)

    def test_frozen_stage_scope(self):
        common.scope(self.policy)

    def test_original_policy_environment_restored(self):
        before = os.environ.get("PINS_SHA256","fixture-current")
        with patch.dict(os.environ,{"PINS_SHA256":before}):
            with common.original_policy_environment():
                self.assertEqual(os.environ["PINS_SHA256"],common.OLD_POLICY_SHA)
            self.assertEqual(os.environ["PINS_SHA256"],before)
            with self.assertRaises(ValueError):
                with common.original_policy_environment():
                    raise ValueError("fixture")
            self.assertEqual(os.environ["PINS_SHA256"],before)

    def test_final_original_api_identity(self):
        for label in ("original","transport"):
            e = self.cfg[label]
            a = {"id":e["artifact_id"],"name":e["artifact_name"],
                 "size_in_bytes":e["artifact_bytes"],"digest":"sha256:"+e["artifact_sha256"],
                 "expired":False,"workflow_run":{"id":e["run_id"],"head_sha":e["source_commit"]}}
            r = {"id":e["run_id"],"head_sha":e["source_commit"],"run_attempt":1,
                 "status":"completed","conclusion":"success"}
            j = {"id":e["job_id"],"run_id":e["run_id"],"status":"completed","conclusion":"success"}
            previous.resume.check_api(a,r,j,e)
            for index,key,value in ((0,"expired",True),(0,"digest","sha256:"+"0"*64),
                                     (1,"run_attempt",2),(1,"conclusion","failure"),
                                     (2,"id",e["job_id"]+1)):
                changed = copy.deepcopy((a,r,j))
                changed[index][key] = value
                with self.subTest(label=label,key=key),self.assertRaises(ValueError):
                    previous.resume.check_api(*changed,e)

    def test_exclusive_exact_copy(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            source,dest = base/"source",base/"dest"
            source.write_bytes(b"original")
            wanted = common.digest(source)
            common.copy_exact(source,dest,wanted)
            self.assertEqual(dest.read_bytes(),b"original")
            self.assertEqual(dest.stat().st_mode & 0o777,0o444)
            with self.assertRaises(ValueError):
                common.copy_exact(source,dest,wanted)
            with self.assertRaises(ValueError):
                common.copy_exact(source,base/"bad","0"*64)
            (base/"link").symlink_to(source)
            with self.assertRaises(ValueError):
                common.copy_exact(base/"link",base/"linked",wanted)

    def test_exact_container_rejects_missing_pin_before_open(self):
        files = copy.deepcopy(self.cfg["files"])
        del files[resume.NESTED_MEMBER]
        with self.assertRaisesRegex(ValueError, "one exact historical container pin"):
            resume.unpack_exact_outer_container(ROOT / "never-opened.zip", ROOT, files,
                False, self.packages)

    def test_exact_container_rejects_changed_size_before_open(self):
        files = copy.deepcopy(self.cfg["files"])
        files[resume.NESTED_MEMBER]["bytes"] += 1
        with self.assertRaisesRegex(ValueError, "one exact historical container pin"):
            resume.unpack_exact_outer_container(ROOT / "never-opened.zip", ROOT, files,
                False, self.packages)

    def test_exact_container_rejects_changed_digest_before_open(self):
        files = copy.deepcopy(self.cfg["files"])
        files[resume.NESTED_MEMBER]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "one exact historical container pin"):
            resume.unpack_exact_outer_container(ROOT / "never-opened.zip", ROOT, files,
                False, self.packages)

    def _container_reject(self, extra_entries=(), missing=(), duplicate=False,
                          nested_size=None, nested_data=b"", existing=False,
                          create=True, saved_bad=False, pattern="bounded original member"):
        import io
        import tempfile
        from unittest.mock import patch
        packages = self.packages
        files = {resume.NESTED_MEMBER: {"bytes": resume.NESTED_BYTES,
                                      "sha256": resume.NESTED_SHA}}
        entries = [(name, 2, b"{}") for name in packages.META]
        entries.append((resume.NESTED_MEMBER,
                        resume.NESTED_BYTES if nested_size is None else nested_size,
                        nested_data))
        for name, size, data, selected in extra_entries:
            entries.append((name, size, data))
            if selected:
                files[name] = {"bytes": size, "sha256": hashlib.sha256(data).hexdigest()}
        entries = [entry for entry in entries if entry[0] not in missing]
        if duplicate:
            entries.append(entries[0])
        class OriginalArchive:
            def __enter__(self):
                return self
            def __exit__(self, *_args):
                return False
            def infolist(self):
                result = []
                for name, size, _data in entries:
                    info = resume.zipfile.ZipInfo(name)
                    info.file_size = size
                    result.append(info)
                return result
            def getinfo(self, name):
                return next(info for info in self.infolist() if info.filename == name)
            def open(self, name):
                return io.BytesIO(next(data for member, _size, data in entries if member == name))
        with tempfile.TemporaryDirectory() as directory:
            dest = Path(directory)
            if existing or saved_bad:
                (dest / "artifact.original.json").write_bytes(b"occupied")
            error = FileExistsError if existing else ValueError
            with patch.object(resume.zipfile, "ZipFile", return_value=OriginalArchive()):
                if existing:
                    with self.assertRaises(error):
                        resume.unpack_exact_outer_container(dest / "input.zip", dest,
                            files, create, packages)
                else:
                    with self.assertRaisesRegex(error, pattern):
                        resume.unpack_exact_outer_container(dest / "input.zip", dest,
                            files, create, packages)

    def test_exact_container_rejects_declared_archive_size(self):
        self._container_reject(nested_size=resume.NESTED_BYTES-1,
            pattern="exact historical container size")

    def test_exact_container_rejects_original_body_digest(self):
        self._container_reject(nested_data=bytes(resume.NESTED_BYTES),
            pattern="exact original file pin")

    def test_exact_container_rejects_oversized_other_zip(self):
        self._container_reject(extra_entries=(("a.zip", 16*1048576+1, b"", True),))

    def test_exact_container_rejects_oversized_lean_object(self):
        self._container_reject(extra_entries=(("a.olean", 16*1048576+1, b"", True),))

    def test_exact_container_rejects_oversized_text(self):
        self._container_reject(extra_entries=(("a.txt", 1048576+1, b"", True),))

    def test_exact_container_rejects_extra_archive_member(self):
        self._container_reject(extra_entries=(("extra.txt", 0, b"", False),),
            pattern="complete bounded unique package")

    def test_exact_container_rejects_duplicate_archive_member(self):
        self._container_reject(duplicate=True, pattern="complete bounded unique package")

    def test_exact_container_rejects_unsafe_path(self):
        self._container_reject(extra_entries=(("../escape.txt", 0, b"", True),),
            pattern="")

    def test_exact_container_rejects_total_uncompressed_size(self):
        self._container_reject(extra_entries=(("a.bin", 129*1048576, b"", True),),
            pattern="complete bounded unique package")

    def test_exact_container_preserves_existing_destination(self):
        self._container_reject(existing=True)

    def test_exact_container_rejects_changed_saved_bytes(self):
        self._container_reject(create=False, saved_bad=True,
            pattern="saved original bytes unchanged")

def rejection(case):
    def test(self):
        with self.assertRaises(ValueError):
            if case["kind"] == "scope":
                policy = copy.deepcopy(self.policy)
                set_value(policy,case["path"],case["value"])
                common.scope(policy)
            elif case["kind"] == "complete":
                self.check_complete(case)
            elif case["kind"] == "native":
                self.check_native(case["module"],case)
            else:
                raise AssertionError("unknown fixture kind")
    return test
for case in CASES:
    setattr(OriginalStageTests,"test_reject_"+case["label"],rejection(case))

if __name__ == "__main__":
    unittest.main()
