"""Bounded read-only provenance fixtures; no Lean, cache install, or ledger write."""
from __future__ import annotations
import copy, io, json, os, resource, runpy, sys, time, unittest
from pathlib import Path

ROOT=Path(os.environ["GATE_ROOT"])
GATE=runpy.run_path(str(ROOT/"gate/gate.py"))
CFG,_=GATE["settings"]()
FOUNDATION=runpy.run_path(str(ROOT/"gate/foundation23.py"))
FOURTH=runpy.run_path(str(ROOT/"gate/fourth2_cache.py"))
SAFE=runpy.run_path(str(ROOT/"gate/generic_cache.py"))
TEMP=Path(os.environ["RUNNER_TEMP"])
RAW={name:(TEMP/"w20-foundation23-compact"/name).read_bytes() for name in CFG["accepted23"]["files"]}

def altered(name, action):
    raw=dict(RAW);data=json.loads(raw[name]);action(data)
    raw[name]=(json.dumps(data,sort_keys=True)+"\n").encode();return raw

def evidence(raw=RAW):
    return FOUNDATION["canonical_evidence"](CFG,raw,SAFE,GATE)

def rejects(test,raw):
    with test.assertRaises((AssertionError,KeyError,TypeError,ValueError)):
        evidence(raw)

class FoundationEvidence(unittest.TestCase):
    def test_actual_canonical_receipt(self):
        receipt,binding,source,resource=evidence()
        self.assertEqual(len(source["objects"]),23)
        self.assertEqual(len(binding["current_import_closure_sha256"]),110)
        self.assertEqual(resource["violations"],[])
    def test_failed_status(self):
        rejects(self,altered("verification.json",lambda d:d.update(status="failed")))
    def test_recorded_error(self):
        rejects(self,altered("verification.json",lambda d:d.update(errors=["fixture"])))
    def test_missing_module(self):
        rejects(self,altered("verification.json",lambda d:d["requested_build_modules"].pop()))
    def test_wrong_source_commit(self):
        rejects(self,altered("verification.json",lambda d:d.update(source_commit="0"*40)))
    def test_unapproved_axiom(self):
        def mutate(d):
            a=next(iter(d["endpoint_audits"].values()))
            a["observed_axioms"][next(iter(a["observed_axioms"]))]=["sorryAx"]
        rejects(self,altered("verification.json",mutate))
    def test_missing_endpoint(self):
        rejects(self,altered("verification.json",
            lambda d:next(iter(d["endpoint_audits"].values()))["requested"].pop()))
    def test_nonzero_replay_reuse(self):
        rejects(self,altered("verification.json",
            lambda d:d["phases"]["kernel_replay"].update(accepted_unchanged_count=1)))
    def test_missing_official_key(self):
        rejects(self,altered("verification.json",
            lambda d:d["phases"]["kernel_replay"]["accepted_module_keys"].popitem()))
    def test_failed_phase(self):
        rejects(self,altered("verification.json",lambda d:d["phases"]["build"].update(status="failed")))
    def test_wrong_resource_limit(self):
        rejects(self,altered("resource-monitor.json",lambda d:d.update(memory_limit_bytes=8589934592)))
    def test_resource_violation(self):
        rejects(self,altered("resource-monitor.json",lambda d:d.update(violations=[{"fixture":True}])))
    def test_compact_label_is_not_acceptance(self):
        rejects(self,altered("artifact-source.json",lambda d:d.update(status="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS")))
    def test_exact_compact_manifest(self):
        source=json.loads(RAW["artifact-source.json"])
        data=FOUNDATION["manifest"](json.loads(RAW["cache-files.json"]),source["objects"],162,False,SAFE)
        self.assertEqual(len(data["files"]),162)
    def test_extra_output_rejected(self):
        source=json.loads(RAW["artifact-source.json"])
        data=json.loads(RAW["cache-files.json"])
        module=next(iter(data["modules"]))
        data["modules"][module].append(".lake/unbound")
        with self.assertRaises(AssertionError):
            FOUNDATION["manifest"](data,source["objects"],162,False,SAFE)

class OriginalFourthEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        reader=SAFE["GitReader"](Path.cwd())
        pins=CFG["fourth2"]
        cls.bundle=FOURTH["authenticate"](
            lambda name:reader.read(pins["retention_commit"],pins["retention_root"]+"/"+name),pins,SAFE)
    def test_original_two_real_ledger_keys(self):
        bundle=self.bundle
        self.assertEqual(len(bundle["ledger"]),10)
        self.assertEqual({m:bundle["ledger"][m] for m in CFG["fourth2"]["selected_keys"]},
                         CFG["fourth2"]["selected_keys"])
        self.assertEqual(len(bundle["members"]),21)
    def test_actual_accepted23_binding(self):
        FOURTH["check_foundation_binding"](CFG["fourth2"],CFG,{"accepted23":CFG["accepted23"]})
    def test_missing_accepted23_binding(self):
        pins=copy.deepcopy(CFG["fourth2"]);pins["current23_acceptance"]=None
        with self.assertRaises(AssertionError):
            FOURTH["check_foundation_binding"](pins,CFG,{"accepted23":CFG["accepted23"]})
    def test_changed_foundation_identity(self):
        wrong=copy.deepcopy(CFG["accepted23"]);wrong["source_commit"]="0"*40
        with self.assertRaises(AssertionError):
            FOURTH["check_foundation_binding"](CFG["fourth2"],CFG,{"accepted23":wrong})
    def test_exact_adopted_sources(self):
        FOURTH["verify_adopted_base"](SAFE["GitReader"](Path.cwd()),CFG["fourth2"],SAFE)

if __name__=="__main__":
    if resource.getrlimit(resource.RLIMIT_AS)!=(2147483648,2147483648):
        raise SystemExit("Fixtures require the actual inherited2GiB address-space limit")
    stream=io.StringIO()
    suite=unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    began=time.monotonic()
    result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
    log=stream.getvalue()
    print(log,end="")
    log_path=TEMP/"w20-foundation31-fixtures.log"
    log_path.write_text(log)
    receipt={
      "schema":1,"status":"passed" if result.wasSuccessful() else "failed",
      "tests_run":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
      "returncode":0 if result.wasSuccessful() else 1,"elapsed_seconds":time.monotonic()-began,
      "source_commit":os.environ["GITHUB_SHA"],"inputs_sha256":os.environ["INPUTS_SHA256"],
      "foundation_sha256":GATE["sha"](ROOT/"gate/foundation23.py"),
      "fourth2_sha256":GATE["sha"](ROOT/"gate/fourth2_cache.py"),
      "test_source_sha256":GATE["sha"](__file__),"log_sha256":GATE["sha"](log_path),
      "process_virtual_memory_limit_bytes":2147483648,"command_wall_limit_seconds":120,
      "compiler_or_checker_executed":False,"live_cache_or_ledger_modified":False}
    GATE["write_json"](TEMP/"w20-foundation31-fixtures.json",receipt)
    raise SystemExit(receipt["returncode"])
