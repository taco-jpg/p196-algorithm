#!/usr/bin/env python3
"""Twenty offline new-custody cases; synthetic openers only, never original endpoints."""
from pathlib import Path
import argparse
import base64
import copy
import hashlib
import importlib.util
import io
import json
import os
import stat
import sys
import tempfile
import unittest
import zipfile

PACKAGE = Path(__file__).resolve().parent
DRIVER_PIN = {"bytes":50774,"sha256":"5a29aeee251999255f125ee76df14e1c5338ed21fc7cc8b6e1937daaba862ab6","git_blob":"6ba60931a55aa47ebf849b06e655c9a56d4c9ec5"}
p = PACKAGE/"custody_width_one.py"
raw = p.read_bytes()
actual = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
          "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
if actual != DRIVER_PIN or p.is_symlink():
    raise ValueError("Exact selected whole new custody driver")
spec = importlib.util.spec_from_file_location("width_one_tested_custody",p)
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
C = D.C
S = C.strict((PACKAGE/"width-one-selection.json").read_bytes())
spec = importlib.util.spec_from_file_location("width_one_retained_cases",PACKAGE/"test_recover_common04.py")
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)



def run_value(selection):
    value = L.run_value(selection)
    value["conclusion"] = "success"
    return value

def job_value(selection):
    value = L.job_value(selection)
    value["conclusion"] = "success"
    return value

def fixture_selection(raw,role="evidence"):
    s = copy.deepcopy(S)
    s["artifacts"][role].update(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
    return s

def member(name,size=0):
    value = zipfile.ZipInfo(name)
    value.file_size = size
    value.compress_type = zipfile.ZIP_STORED
    return value

def write_zip(entries,method=zipfile.ZIP_DEFLATED):
    return L.zip_bytes(entries,method)

class Cases(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.path = Path(self.temp.name)
    def tearDown(self):
        self.temp.cleanup()
    def product(self,raw,role="evidence",selection=None):
        p = self.path/"test.zip"
        p.write_bytes(raw)
        s = fixture_selection(raw,role) if selection is None else selection
        ix,scan = D.inspect_product(p,role,s)
        return p,s,ix,scan

    def test_01_complete_success_run_metadata(self):
        self.assertTrue(D.validate_run(run_value(S),S))
        for field,value in (("head_sha","0"*40),("run_number",2),("conclusion","failure"),("run_attempt",True)):
            v = run_value(S)
            v[field] = value
            with self.assertRaises(ValueError):
                D.validate_run(v,S)

    def test_02_exact_success_job_steps(self):
        self.assertTrue(D.validate_job(job_value(S),S))
        v = job_value(S)
        v["steps"] = v["steps"][:-1]
        with self.assertRaises(ValueError):
            D.validate_job(v,S)
        v = job_value(S)
        v["steps"][3]["conclusion"] = "failure"
        with self.assertRaises(ValueError):
            D.validate_job(v,S)

    def test_03_exact_artifact_and_no_old_ids(self):
        for role in ("evidence","objects"):
            s = D.artifact_profile(S,role)
            self.assertTrue(D.D.validate_artifact(L.artifact_value(s),s))
            value = L.artifact_value(s)
            value["id"] = 18458954101
            with self.assertRaises(ValueError):
                D.D.validate_artifact(value,s)
            value = L.artifact_value(s)
            value["workflow_run"]["head_sha"] = "0"*40
            with self.assertRaises(ValueError):
                D.D.validate_artifact(value,s)

    def test_04_external_Root_field_refusals(self):
        for value in ({},{"schema":"p196.common04.diagnostic-root.v1"},{"schema":"p196.width-one.custody-root.v1","author":"fixture"}):
            with self.assertRaises(ValueError):
                D.validate_root(value,S,{})
        with self.assertRaises(ValueError):
            D.render_workflow("x","0"*64)
        self.assertIn(b"__ROOT_SHA256__",D.WORKFLOW_TEMPLATE.encode())
        self.assertNotIn(b"__ROOT_SHA256__",D.render_workflow("0"*64,"1"*64))

    def test_05_independent_two_artifact_profiles(self):
        one,two = D.artifact_profile(S,"evidence"),D.artifact_profile(S,"objects")
        self.assertNotEqual(one["original"]["artifact"]["id"],two["original"]["artifact"]["id"])
        self.assertEqual(one["bounds"],two["bounds"])
        one["original"]["artifact"]["id"] = 1
        self.assertEqual(S["artifacts"]["evidence"]["id"],18462798291)
        with self.assertRaises(ValueError):
            D.artifact_profile(S,"old")

    def test_06_complete_stored_zip(self):
        raw = write_zip([("p196-width-one-evidence/a.txt",b"complete stored fixture")],zipfile.ZIP_STORED)
        p,s,ix,scan = self.product(raw)
        self.assertEqual(ix["files"]["p196-width-one-evidence/a.txt"],C.pin(b"complete stored fixture"))
        self.assertTrue(scan["all_members_read_to_EOF"])
        self.assertEqual(scan["layout"]["trailing_bytes"],0)

    def test_07_complete_deflated_zip(self):
        body = b"complete repeated fixture "*100
        raw = write_zip([("p196-width-one-evidence/a.txt",body)])
        p,s,ix,scan = self.product(raw)
        self.assertEqual(ix["total_bytes"],len(body))
        self.assertTrue(scan["all_members_crc_checked"])

    def test_08_trailing_zip_data_refused(self):
        raw = write_zip([("p196-width-one-evidence/a.txt",b"complete")])
        for bad in (raw+b"trailing",b"prefix"+raw):
            with self.assertRaises((ValueError,zipfile.BadZipFile)):
                self.product(bad)

    def test_09_duplicate_members_refused(self):
        raw = write_zip([("p196-width-one-evidence/a",b"one"),("p196-width-one-evidence/a",b"two")])
        with self.assertRaises(ValueError):
            self.product(raw)

    def test_10_unsafe_paths_refused(self):
        for name in ("../other","/root","p196-width-one-evidence/../a","p196-width-one-evidence/a\\b","other/a"):
            raw = write_zip([(name,b"fixture")])
            with self.assertRaises(ValueError):
                self.product(raw)


    def test_11_special_member_refused(self):
        target = io.BytesIO()
        info = zipfile.ZipInfo("p196-width-one-evidence/link")
        info.external_attr = (stat.S_IFLNK|0o777)<<16
        with zipfile.ZipFile(target,"w") as archive:
            archive.writestr(info,b"target")
        with self.assertRaises(ValueError):
            self.product(target.getvalue())

    def test_12_bad_CRC_refused(self):
        body = b"CRC_BODY_UNIQUE_123"
        raw = bytearray(write_zip([("p196-width-one-evidence/a",body)],zipfile.ZIP_STORED))
        start = raw.index(body)
        raw[start] ^= 1
        with self.assertRaises((ValueError,zipfile.BadZipFile)):
            self.product(bytes(raw))

    def test_13_evidence_index_overrun_before_streams(self):
        infos = [member("p196-width-one-evidence/a",1073741824),
                 member("p196-width-one-evidence/b",1)]
        with self.assertRaisesRegex(ValueError,"aggregate before any member stream"):
            D.preflight_members(infos,"evidence",S)
        with self.assertRaisesRegex(ValueError,"census preflight"):
            D.preflight_members([member("p196-width-one-runtime/diagnostic-census.json",16777217)],"evidence",S)

    def test_14_object_limits_remain_separate(self):
        _,_,total = D.preflight_members([member("payload/a",2147483648)],"objects",S)
        self.assertEqual(total,2147483648)
        with self.assertRaises(ValueError):
            D.preflight_members([member("payload/a",2147483649)],"objects",S)
        infos = [member("payload/f%02d"%i,2147483648) for i in range(32)]
        self.assertEqual(D.preflight_members(infos,"objects",S)[2],68719476736)
        with self.assertRaises(ValueError):
            D.preflight_members(infos+[member("payload/extra",1)],"objects",S)

    def test_15_selected_whole_body_mismatch(self):
        raw = write_zip([("p196-width-one-evidence/execution.json",b"{}"),
                         ("p196-width-one-runtime/diagnostic-census.json",b"{}")])
        p,s,ix,scan = self.product(raw)
        with self.assertRaisesRegex(ValueError,"closed LOG bodies"):
            D.validate_evidence(p,ix,s)

    def test_16_manifest_payload_correspondence(self):
        s = copy.deepcopy(S)
        s["topological_order"] = ["P196.Fixture"]
        o,t = b"synthetic object bytes",b"synthetic trace bytes"
        item = {"module":"P196.Fixture","olean":C.pin(o),"trace":C.pin(t),
                "replay_key":hashlib.sha256(s["toolchain"].encode()+o+t).hexdigest()}
        s["expected_objects"] = {"P196.Fixture":item}
        manifest = {"schema":"p196.width-one.objects.v1","status":"COMPLETE_CURRENT_FIVE_SOURCE_CLOSURE",
                    "no_inherited_replay_credit":True,"historical_endpoint_requests":0,
                    "whole_repository_native_acceptance":False,"Root_acceptance":None,
                    "source":{"snapshot":s["source"]},"selection":s["profile"],"objects":s["expected_objects"],
                    "files":{"lib/lean/P196/Fixture.olean":{"mode":"100644","identity":C.pin(o)},
                             "lib/lean/P196/Fixture.trace":{"mode":"100644","identity":C.pin(t)}},
                    "file_count":2,"total_bytes":len(o)+len(t)}
        mr = C.encoded(manifest)
        s["object_manifest"] = C.pin(mr)
        raw = write_zip([("manifest.json",mr),("payload/lib/lean/P196/Fixture.olean",o),
                         ("payload/lib/lean/P196/Fixture.trace",t)])
        s["artifacts"]["objects"].update(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
        p,unused,ix,scan = self.product(raw,"objects",s)
        self.assertEqual(D.validate_objects(p,ix,s)["generated_files"],2)
        bad = copy.deepcopy(ix)
        bad["files"]["payload/extra"] = C.pin(b"x")
        with self.assertRaises(ValueError):
            D.validate_objects(p,bad,s)

    def test_17_signed_request_has_no_token(self):
        raw = b"synthetic complete selected archive"
        s = fixture_selection(raw)
        profile = D.artifact_profile(s,"evidence")
        opener = L.Opener([L.Response(code=302,headers={"Location":"https://fixture.blob.core.windows.net/a?sig=x"}),
                           L.Response(raw)])
        place = self.path/"signed"
        place.mkdir()
        acquisition = D.Acquisition(place,profile,"synthetic-secret",opener)
        L.prime(acquisition)
        self.assertEqual(acquisition.archive().read_bytes(),raw)
        self.assertEqual(acquisition.state["signed_requests"],1)
        self.assertEqual(opener.calls[0]["authorization"],"Bearer synthetic-secret")
        self.assertIsNone(opener.calls[1]["authorization"])
        self.assertEqual(acquisition.token,"")
        with self.assertRaises(ValueError):
            acquisition.archive()
        self.assertEqual(len(opener.calls),2)

    def test_18_two_once_only_journals(self):
        for role in ("evidence","objects"):
            raw = ("synthetic complete "+role).encode()
            s = fixture_selection(raw,role)
            place = self.path/role
            place.mkdir()
            opener = L.Opener([L.Response(raw)])
            acquisition = D.Acquisition(place,D.artifact_profile(s,role),"fixture",opener)
            L.prime(acquisition)
            acquisition.archive()
            with self.assertRaises(ValueError):
                acquisition.archive()
            self.assertEqual(acquisition.state["original_archive_requests"],1)
            self.assertEqual(acquisition.state["original_log_requests"],0)
            self.assertEqual(acquisition.state["retries"],0)
            self.assertEqual(len(opener.calls),1)

    def test_19_incomplete_phase_call_domain_refused(self):
        s = copy.deepcopy(S)
        execution = {"status":"PASSED_FRESH_WIDTH_ONE_FIVE_MODULE_CHECK_ONLY","Root_acceptance":None,
                     "snapshot":s["source"],"phases":s["phases"]}
        proof = {"status":"PASSED_FIVE_SOURCE_PROOF_CHECK_ONLY","Root_acceptance":None}
        bodies = {"execution.json":C.encoded(execution),"width-one-native-proof.json":C.encoded(proof),
                  "runtime-preparation.json":b"{}"}
        s["selected_evidence"] = {name:C.pin(body) for name,body in bodies.items()}
        census = {"schema":"p196.public-full.complete-diagnostics.v1",
                  "native_scope":"PASSED_FRESH_WIDTH_ONE_FIVE_MODULE_CHECK_ONLY","Root_acceptance":None,
                  "files":s["selected_evidence"],"file_count":len(bodies),"total_bytes":sum(map(len,bodies.values()))}
        raw = write_zip([("p196-width-one-evidence/"+n,b) for n,b in bodies.items()]+
                        [("p196-width-one-runtime/diagnostic-census.json",C.encoded(census))])
        s["artifacts"]["evidence"].update(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
        p,unused,ix,scan = self.product(raw,"evidence",s)
        with self.assertRaisesRegex(ValueError,"All37 process phases"):
            D.validate_evidence(p,ix,s)

    def test_20_complete_bounded_framing(self):
        bodies = [("evidence/artifact.zip",bytes(range(256))*70),("objects/artifact.zip",b"synthetic\x00binary")]
        lines,summary = D.framed_delivery(bodies)
        self.assertEqual(summary["body_bytes"],sum(len(b) for n,b in bodies))
        chunks = {n:[] for n,b in bodies}
        for line in lines:
            if line.startswith("P196_WIDTH_ONE_CUSTODY_PART "):
                row = C.strict(line.split(" ",1)[1].encode())
                piece = base64.b64decode(row["data"],validate=True)
                self.assertEqual(hashlib.sha256(piece).hexdigest(),row["sha256"])
                chunks[row["path"]].append(piece)
        for name,body in bodies:
            self.assertEqual(b"".join(chunks[name]),body)
        with self.assertRaises(ValueError):
            D.framed_delivery(bodies,limit=100)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out",required=True)
    args = parser.parse_args()
    if "P196_RECOVERY_TOKEN" in os.environ:
        raise ValueError("No real credential in any fixture process")
    names = unittest.defaultTestLoader.getTestCaseNames(Cases)
    if names != S["owned_case_methods"] or len(names) != 20:
        raise ValueError("Complete unfiltered20 case domain")
    before = {name:C.file_pin(PACKAGE/name,16777216) for name in D.STATIC_NAMES}
    result = unittest.TextTestRunner(verbosity=2,stream=sys.stderr).run(unittest.defaultTestLoader.loadTestsFromTestCase(Cases))
    after = {name:C.file_pin(PACKAGE/name,16777216) for name in D.STATIC_NAMES}
    if before != after:
        raise ValueError("Every fixture and production source body unchanged")
    report = {"schema":"p196.width-one.product-custody-cases.v1","status":"PASSED" if result.wasSuccessful() else "FAILED",
              "methods":names,"expected":20,"ran":result.testsRun,
              "failures":[{"method":str(t),"text":s} for t,s in result.failures],
              "errors":[{"method":str(t),"text":s} for t,s in result.errors],
              "skipped":[{"method":str(t),"reason":s} for t,s in result.skipped],
              "expectedFailures":[str(t) for t,s in result.expectedFailures],
              "unexpectedSuccesses":[str(t) for t in result.unexpectedSuccesses],
              "source_before":before,"source_after":after,"original_endpoint_requests":0,
              "HTTP_observations":"Injected finite synthetic openers only; no network fixture.",
              "native_acceptance":False}
    C.atomic(Path(args.out),report,initial=True)
    return 0 if result.wasSuccessful() and result.testsRun == 20 else 1

if __name__ == "__main__":
    raise SystemExit(main())
