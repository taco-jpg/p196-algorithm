#!/usr/bin/env python3
"""Fourteen offline custody/refusal cases; no original endpoint is contacted."""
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
import urllib.error
import warnings
import zipfile

PACKAGE = Path(__file__).resolve().parent
DRIVER_PIN = {"bytes":43564,"sha256":"7977e6a47f4b8c0d55ea924840dda63b14f5afb6328103ed27910b186ef9574e","git_blob":"958524473d3e71fc201797ec59848b6bc91696e6"}
driver_path = PACKAGE/"recover_common04.py"
raw = driver_path.read_bytes()
identity = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
if identity != DRIVER_PIN or driver_path.is_symlink():
    raise ValueError("Exact selected recovery driver")
spec = importlib.util.spec_from_file_location("common04_tested_driver",driver_path)
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
C = D.C
SELECTION = C.strict((PACKAGE/"selection.json").read_bytes())

class Response(io.BytesIO):
    def __init__(self, body=b"", code=200, headers=None):
        super().__init__(body)
        self.code = code
        self.headers = {"Content-Length":str(len(body)),**(headers or {})}
    def __enter__(self):
        return self
    def __exit__(self, *args):
        self.close()

class Opener:
    def __init__(self, responses):
        self.responses = list(responses)
        self.calls = []
    def __call__(self, request, timeout):
        self.calls.append({"url":request.full_url,"authorization":request.get_header("Authorization"),"timeout":timeout})
        if not self.responses:
            raise AssertionError("No unplanned request")
        value = self.responses.pop(0)
        if isinstance(value,BaseException):
            raise value
        return value

def run_value(selection):
    v = selection["original"]
    return {"id":v["run"],"run_number":v["run_number"],"run_attempt":v["attempt"],
            "head_sha":v["head"],"head_branch":v["branch"],"path":v["workflow"],
            "workflow_id":v["workflow_id"],"status":"completed","conclusion":"failure",
            "repository":{"full_name":selection["repository"]},
            "head_commit":{"id":v["head"],"tree_id":v["tree"]},"fixture":True}

def job_value(selection):
    v = selection["original"]
    return {"id":v["job"],"run_id":v["run"],"run_attempt":v["attempt"],"head_sha":v["head"],
            "head_branch":v["branch"],"name":v["job_name"],"status":"completed","conclusion":"failure",
            "run_url":D.API+"/repos/"+selection["repository"]+"/actions/runs/"+str(v["run"]),
            "steps":copy.deepcopy(v["expected_steps"]),"fixture":True}

def artifact_value(selection):
    a,v = selection["original"]["artifact"],selection["original"]
    return {"id":a["id"],"name":a["name"],"size_in_bytes":a["bytes"],"digest":"sha256:"+a["sha256"],
            "expired":False,"workflow_run":{"id":v["run"],"head_sha":v["head"],"head_branch":v["branch"]},
            "archive_download_url":D.API+"/repos/"+selection["repository"]+"/actions/artifacts/"+str(a["id"])+"/zip",
            "fixture":True}

def prime(acquisition):
    acquisition.state["metadata"] = {name:{"status":"COMPLETE_VALIDATED","fixture":True}
                                      for name in ("run","job","artifact")}
    acquisition.save()

def zip_bytes(entries, method=zipfile.ZIP_DEFLATED):
    target = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",UserWarning)
        with zipfile.ZipFile(target,"w",compression=method) as archive:
            for name,body in entries:
                archive.writestr(name,body)
    return target.getvalue()

def fixture_members():
    selection = copy.deepcopy(SELECTION)
    prefix = "p196-public-evidence/"+selection["expected_phase"]["path"]+"/"
    stdout = b"error: synthetic diagnostic fixture\n"
    stderr = b"error: build failed\n"
    receipt = {"schema":"p196.public-full.command.v1","status":"FAILED","returncode":1,
               "complete_streams":True,"overflow":False,"duration_seconds":1.5,
               "wall_seconds":18480,"cpu_seconds":18480,"address_space_bytes":8589934592,
               "cleanup":{"killed":[],"remaining":{}},"interrupted_signal":None,
               "argv":["lake","build","P196.SyntheticFixture"],
               "streams":{name:{"path":name+".log",**C.pin(body)} for name,body in (("stdout",stdout),("stderr",stderr))}}
    execution = {"schema":"p196.clean7768.execution.v1","status":"FAILED_OR_INCOMPLETE",
                 "clean_mode":"CLEAN_ALL_CURRENT_MODULES",
                 "snapshot":{k:selection["source"][k] for k in ("commit","tree","lean_tree")},"fixture":True}
    members = {prefix+"stdout.log":stdout,prefix+"stderr.log":stderr,prefix+"receipt.json":C.encoded(receipt),
               "p196-public-evidence/execution.json":C.encoded(execution),
               "p196-public-evidence/driver-error.txt":b"Synthetic fixture failure only\n",
               "p196-public-runtime/diagnostic-census.json":C.encoded({"fixture":True}),
               "clean-delivery.json":C.encoded({"fixture":True})}
    selection["expected_phase"]["duration_seconds"] = 1.5
    selection["expected_phase"]["argv_count"] = 3
    selection["selected_original_members"] = {name:C.pin(members[name]) for name in selection["selected_original_members"]}
    selection["original"]["artifact"]["files"] = len(members)
    selection["bounds"]["regular_files"] = len(members)
    return selection,members

def fixture_root():
    selection = copy.deepcopy(SELECTION)
    wf = {"sha":D.native_tree([]),"tree":[],"truncated":False}
    ghrows = [{"path":"workflows","mode":"040000","type":"tree","sha":wf["sha"]}]
    gh = {"sha":D.native_tree(ghrows),"tree":ghrows,"truncated":False}
    top = [{"path":".github","mode":"040000","type":"tree","sha":gh["sha"]}]
    root_provider = {"sha":D.native_tree(top),"tree":top,"truncated":False}
    selection["base"] = {"commit":"1"*40,"tree":root_provider["sha"],"files":0}
    selection["protected_github_tree"],selection["protected_workflows_tree"] = gh["sha"],wf["sha"]
    controls = {name:C.pin(("synthetic "+name).encode()) for name in D.STATIC_NAMES}
    controls["public_common.py"] = D.COMMON_PIN
    controls["selection.json"] = D.SELECTION_PIN
    root = {"schema":"p196.common04.diagnostic-root.v1","author":"Root",
            "action":"RECOVER_SELECTED_DIAGNOSTIC_EXACTLY_ONCE","repository":selection["repository"],
            "branch":selection["branch"],"base":selection["base"],
            "base_providers":{"":root_provider,".github":gh,".github/workflows":wf},
            "controls":controls,"selection":D.SELECTION_PIN,
            "source_review":C.pin(b"synthetic source review"),"independent_review":C.pin(b"synthetic peer review"),
            "expected_run_number":1,"expected_attempt":1,
            "archive_grant":{"artifact_id":selection["original"]["artifact"]["id"],"prior_original_requests":0,
                             "maximum_original_requests":1,"maximum_signed_requests":1,"original_log_requests":0,"retries":0},
            "native_acceptance":False,"source_changes":0,"main_changes":0}
    environment = {"GITHUB_REPOSITORY":selection["repository"],"GITHUB_REF":"refs/heads/"+selection["branch"],
                   "GITHUB_EVENT_NAME":"push","GITHUB_RUN_NUMBER":"1","GITHUB_RUN_ATTEMPT":"1","GITHUB_JOB":"recover",
                   "GITHUB_WORKFLOW":"Recover common04 complete diagnostics","GITHUB_SHA":"2"*40,"GITHUB_RUN_ID":"3"}
    return selection,root,environment

class Cases(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.directory = Path(self.temporary.name)
    def tearDown(self):
        self.temporary.cleanup()
    def newdir(self,name):
        path = self.directory/name
        path.mkdir()
        return path
    def archive(self,raw,selection,name="fixture.zip"):
        selection = copy.deepcopy(selection)
        selection["original"]["artifact"]["bytes"] = len(raw)
        selection["original"]["artifact"]["sha256"] = hashlib.sha256(raw).hexdigest()
        selection["bounds"]["archive_bytes"] = len(raw)
        path = self.directory/name
        path.write_bytes(raw)
        return path,selection

    def test_01_duplicate_json_and_whole_pins(self):
        self.assertEqual(C.pin(b""),{"bytes":0,"sha256":hashlib.sha256(b"").hexdigest(),
                                  "git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"})
        self.assertTrue(D.is_pin(C.pin(b"fixture")))
        for raw in (b'{"a":1,"a":2}',b'{"x":NaN}',b'{"x":Infinity}'):
            with self.assertRaises(ValueError):
                C.strict(raw)
        pin = C.pin(b"fixture");pin["bytes"] = True
        self.assertFalse(D.is_pin(pin))

    def test_02_exact_run_metadata(self):
        value = run_value(SELECTION)
        self.assertTrue(D.validate_run(value,SELECTION))
        for key,bad in (("id",1),("run_attempt",2),("head_sha","0"*40),("status","in_progress"),
                        ("conclusion","success"),("run_number",True),("path",".github/workflows/other.yml")):
            other = copy.deepcopy(value);other[key] = bad
            with self.assertRaises(ValueError):
                D.validate_run(other,SELECTION)

    def test_03_exact_job_metadata(self):
        value = job_value(SELECTION)
        self.assertTrue(D.validate_job(value,SELECTION))
        for key,bad in (("id",1),("run_id",2),("run_attempt",2),("head_sha","0"*40),("name","common03"),
                        ("conclusion","success")):
            other = copy.deepcopy(value);other[key] = bad
            with self.assertRaises(ValueError):
                D.validate_job(other,SELECTION)
        for other in (dict(value,steps=value["steps"][:-1]),dict(value,steps=list(reversed(value["steps"])))):
            with self.assertRaises(ValueError):
                D.validate_job(other,SELECTION)

    def test_04_exact_artifact_metadata(self):
        value = artifact_value(SELECTION)
        self.assertTrue(D.validate_artifact(value,SELECTION))
        for key,bad in (("id",18459885054),("size_in_bytes",1),("digest","sha256:"+"0"*64),
                        ("expired",True),("name","unaccepted"),("archive_download_url","https://example.invalid")):
            other = copy.deepcopy(value);other[key] = bad
            with self.assertRaises(ValueError):
                D.validate_artifact(other,SELECTION)
        other = copy.deepcopy(value);other["workflow_run"]["head_sha"] = "0"*40
        with self.assertRaises(ValueError):
            D.validate_artifact(other,SELECTION)

    def test_05_request_domain_and_once_only_journal(self):
        responses = [Response(C.encoded(fn(SELECTION))) for fn in (run_value,job_value,artifact_value)]
        opener = Opener(responses)
        acquisition = D.Acquisition(self.newdir("metadata"),SELECTION,"SYNTHETIC_TOKEN",opener)
        with self.assertRaises(ValueError):
            acquisition.metadata("logs")
        for name in ("run","job","artifact"):
            acquisition.metadata(name)
        with self.assertRaises(ValueError):
            acquisition.metadata("artifact")
        with self.assertRaises(FileExistsError):
            D.Acquisition(acquisition.directory,SELECTION,"SYNTHETIC_TOKEN",opener)
        self.assertEqual(len(opener.calls),3)
        self.assertTrue(all(x["authorization"] == "Bearer SYNTHETIC_TOKEN" for x in opener.calls))
        self.assertTrue(all(x["status"] == "COMPLETE_VALIDATED" for x in acquisition.state["metadata"].values()))
        self.assertEqual(acquisition.state["original_archive_requests"],0)

    def test_06_direct_and_signed_archive_counters(self):
        data = b"synthetic archive transport bytes"
        for signed in (False,True):
            selection = copy.deepcopy(SELECTION)
            selection["original"]["artifact"].update(bytes=len(data),sha256=hashlib.sha256(data).hexdigest())
            replies = [Response(data)]
            if signed:
                replies.insert(0,Response(code=302,headers={"Location":"https://fixture.blob.core.windows.net/container/file?sig=synthetic"}))
            opener = Opener(replies)
            acquisition = D.Acquisition(self.newdir("signed"+str(signed)),selection,"SYNTHETIC_TOKEN",opener)
            prime(acquisition)
            path = acquisition.archive()
            self.assertEqual(path.read_bytes(),data)
            self.assertEqual(acquisition.state["original_archive_requests"],1)
            self.assertEqual(acquisition.state["signed_requests"],int(signed))
            self.assertEqual(acquisition.state["status"],"ORIGINAL_ARCHIVE_CLOSED")
            self.assertEqual(acquisition.token,"")
            if signed:
                self.assertIsNone(opener.calls[1]["authorization"])
            with self.assertRaises(ValueError):
                acquisition.archive()
            self.assertEqual(len(opener.calls),1+int(signed))

    def test_07_wrong_redirect_auth_and_no_retry(self):
        for index,url in enumerate(("http://fixture.blob.core.windows.net/x","https://example.invalid/x",
                                   "https://user:password@fixture.blob.core.windows.net/x","https://fixture.blob.core.windows.net:444/x")):
            opener = Opener([Response(code=302,headers={"Location":url})])
            acquisition = D.Acquisition(self.newdir("bad"+str(index)),SELECTION,"SYNTHETIC_TOKEN",opener)
            prime(acquisition)
            with self.assertRaises(ValueError):
                acquisition.archive()
            self.assertEqual(acquisition.state["original_archive_requests"],1)
            self.assertEqual(acquisition.state["signed_requests"],0)
            self.assertEqual(len(opener.calls),1)
        opener = Opener([urllib.error.URLError("synthetic transport failure")])
        acquisition = D.Acquisition(self.newdir("failure"),SELECTION,"SYNTHETIC_TOKEN",opener)
        prime(acquisition)
        with self.assertRaises(ValueError):
            acquisition.archive()
        with self.assertRaises(ValueError):
            acquisition.archive()
        self.assertEqual(len(opener.calls),1)
        self.assertEqual(acquisition.state["status"],"FAILED_OR_UNCERTAIN")

    def test_08_valid_zip_complete_census(self):
        selection,members = fixture_members()
        path,selection = self.archive(zip_bytes(list(members.items())),selection)
        census,selected = D.inspect_archive(path,self.directory,selection)
        self.assertEqual(census["files"],7)
        self.assertEqual(census["entries"],7)
        self.assertTrue(census["all_member_CRCs_read"])
        self.assertEqual(census["expanded_bytes"],sum(map(len,members.values())))
        self.assertEqual(selected,members)
        proof = D.validate_selected(selected,selection)
        self.assertFalse(proof["native_acceptance"])
        self.assertEqual(proof["status"],"FAILED_OR_INCOMPLETE")

    def test_09_zip_duplicate_and_path_refusals(self):
        selection,members = fixture_members()
        entries = list(members.items())
        vectors = [
            entries+[entries[0]],
            entries+[("../outside",b"x")],
            entries+[("/absolute",b"x")],
            entries+[("p196-public-evidence/../escape",b"x")],
            entries+[("p196-public-evidence//gap",b"x")],
            entries+[("p196-public-evidence/back\\slash",b"x")],
            entries+[("unselected/native.olean",b"x")],
            entries+[("p196-public-evidence/collision",b"x"),("p196-public-evidence/collision/child",b"x")]
        ]
        for index,rows in enumerate(vectors):
            path,selected = self.archive(zip_bytes(rows),selection,"bad%02d.zip"%index)
            selected["original"]["artifact"]["files"] = len(rows)
            selected["bounds"]["regular_files"] = len(rows)
            with self.assertRaises((ValueError,zipfile.BadZipFile)):
                D.inspect_archive(path,self.directory,selected)
        self.assertFalse((self.directory.parent/"outside").exists())

    def test_10_zip_modes_encryption_and_limits(self):
        for mode in (stat.S_IFLNK|0o777,stat.S_IFIFO|0o600,stat.S_IFCHR|0o600):
            info = zipfile.ZipInfo("p196-public-evidence/file")
            info.external_attr = mode << 16
            with self.assertRaises(ValueError):
                D.safe_member(info,100)
        info = zipfile.ZipInfo("p196-public-evidence/file");info.flag_bits = 1
        with self.assertRaises(ValueError):
            D.safe_member(info,100)
        info.flag_bits = 0;info.file_size = 101
        with self.assertRaises(ValueError):
            D.safe_member(info,100)
        selection,members = fixture_members()
        path,selection = self.archive(zip_bytes(list(members.items())),selection)
        for key,value in (("member_bytes",1),("expanded_bytes",1),("regular_files",1),("archive_members",1)):
            other = copy.deepcopy(selection);other["bounds"][key] = value
            with self.assertRaises(ValueError):
                D.inspect_archive(path,self.directory,other)

    def test_11_zip_crc_and_complete_size_refusals(self):
        selection,members = fixture_members()
        raw = bytearray(zip_bytes(list(members.items()),zipfile.ZIP_STORED))
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            info = archive.infolist()[0]
            offset = info.header_offset+30+len(info.filename.encode())+len(info.extra)
        raw[offset] ^= 1
        path,selection = self.archive(bytes(raw),selection)
        with self.assertRaises(zipfile.BadZipFile):
            D.inspect_archive(path,self.directory,selection)
        good = zip_bytes(list(members.items()))
        path,selection = self.archive(good,selection,"good.zip")
        other = copy.deepcopy(selection);other["original"]["artifact"]["sha256"] = "0"*64
        with self.assertRaises(ValueError):
            D.inspect_archive(path,self.directory,other)
        response = Response(b"abc")
        with self.assertRaises(ValueError):
            D.stream_response(response,self.directory/"short",4,4)
        response = Response(b"abcde",headers={})
        with self.assertRaises(ValueError):
            D.stream_response(response,self.directory/"long",4,4)

    def test_12_selected_stream_and_receipt_bindings(self):
        selection,members = fixture_members()
        prefix = "p196-public-evidence/"+selection["expected_phase"]["path"]+"/"
        self.assertEqual(D.validate_selected(members,selection)["status"],"FAILED_OR_INCOMPLETE")
        for name,body in (
            (prefix+"stdout.log",members[prefix+"stdout.log"][:-1]),
            (prefix+"receipt.json",C.encoded(dict(C.strict(members[prefix+"receipt.json"]),returncode=0))),
            (prefix+"receipt.json",C.encoded(dict(C.strict(members[prefix+"receipt.json"]),returncode=True))),
            ("p196-public-evidence/execution.json",C.encoded(dict(C.strict(members["p196-public-evidence/execution.json"]),status="PASSED")))
        ):
            other = dict(members);other[name] = body
            with self.assertRaises(ValueError):
                D.validate_selected(other,selection)
        path,selected = self.archive(zip_bytes(list(members.items())),selection)
        selected["selected_original_members"][prefix+"stdout.log"] = C.pin(b"wrong")
        with self.assertRaises(ValueError):
            D.inspect_archive(path,self.directory,selected)

    def test_13_framing_roundtrip_and_bound(self):
        files = [("empty.bin",b""),("binary.bin",bytes(range(256))*101)]
        lines,summary = D.framed_delivery(files)
        begin = json.loads(lines[0].split(" ",1)[1])
        end = json.loads(lines[-1].split(" ",1)[1])
        recovered = {name:bytearray() for name,body in files}
        indices = {name:0 for name,body in files}
        for line in lines[1:-1]:
            row = json.loads(line.split(" ",1)[1])
            self.assertEqual(row["index"],indices[row["path"]]);indices[row["path"]] += 1
            chunk = base64.b64decode(row["data"],validate=True)
            self.assertEqual(len(chunk),row["bytes"])
            self.assertEqual(hashlib.sha256(chunk).hexdigest(),row["sha256"])
            recovered[row["path"]].extend(chunk)
        self.assertEqual([(name,bytes(recovered[name])) for name,body in files],files)
        self.assertEqual(end["body_bytes"],sum(len(body) for name,body in files))
        self.assertEqual(end["manifest"],C.pin(C.encoded(begin["files"])))
        self.assertEqual(end["preceding_frames"],C.pin(("".join(x+"\n" for x in lines[:-1])).encode()))
        self.assertEqual(summary["frame_bytes"],len(("".join(x+"\n" for x in lines)).encode()))
        for bad in ([("same",b"a"),("same",b"b")],[("../outside",b"x")]):
            with self.assertRaises(ValueError):
                D.framed_delivery(bad)
        with self.assertRaises(ValueError):
            D.framed_delivery(files,100)
        with self.assertRaises(ValueError):
            D.framed_delivery(files,chunk=8192)

    def test_14_root_binding_environment_and_tree_refusals(self):
        selection,root,environment = fixture_root()
        self.assertEqual(D.native_tree([]),"4b825dc642cb6eb9a060e54bf8d69288fbee4904")
        self.assertTrue(D.validate_root(root,selection,environment))
        after = D.proposed_tree(root,C.pin(C.encoded(root)),selection)
        self.assertEqual(after["new_files"],6)
        self.assertEqual(after["files"],6)
        self.assertNotEqual(after["tree"],root["base"]["tree"])
        mutations = [
            lambda x:x.update(expected_attempt=2),
            lambda x:x.update(expected_run_number=True),
            lambda x:x.update(native_acceptance=True),
            lambda x:x["archive_grant"].update(prior_original_requests=1),
            lambda x:x["archive_grant"].update(maximum_original_requests=True),
            lambda x:x["base_providers"][""].update(truncated=True),
            lambda x:x["controls"].pop("selection.json")]
        for mutate in mutations:
            other = copy.deepcopy(root);mutate(other)
            with self.assertRaises((ValueError,StopIteration)):
                D.validate_root(other,selection,environment)
        bad_environment = dict(environment,GITHUB_RUN_ATTEMPT="2")
        with self.assertRaises(ValueError):
            D.validate_root(root,selection,bad_environment)
        saved = D.PACKAGE
        try:
            package = self.directory/"checkout"/".github"/"public-p196-common04-diagnostic"
            package.mkdir(parents=True)
            workflow_directory = package.parent/"workflows";workflow_directory.mkdir()
            controls = {}
            for name in D.STATIC_NAMES:
                body = ("synthetic "+name).encode()
                (package/name).write_bytes(body)
                controls[name] = C.pin(body)
            fixture = copy.deepcopy(root);fixture["controls"] = controls
            body = C.encoded(fixture);(package/"ROOT.json").write_bytes(body)
            root_pin = C.pin(body)
            (workflow_directory/"p196-common04-diagnostic.yml").write_bytes(
                D.render_workflow(root_pin["sha256"],controls["recover_common04.py"]["sha256"]))
            D.PACKAGE = package
            self.assertEqual(D.repository_root(),package.parent.parent)
            first = D.control_observation(fixture,root_pin,selection)
            self.assertEqual(first["ROOT.json"],root_pin)
            (package/"selection.json").write_bytes(b"changed")
            with self.assertRaises(ValueError):
                D.control_observation(fixture,root_pin,selection)
        finally:
            D.PACKAGE = saved

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out",required=True)
    args = parser.parse_args()
    if "P196_RECOVERY_TOKEN" in os.environ:
        raise ValueError("The fixture process must not inherit a live token")
    names = unittest.defaultTestLoader.getTestCaseNames(Cases)
    if names != SELECTION["standalone_case_methods"] or len(names) != 14:
        raise ValueError("Exact complete unfiltered fourteen-method domain")
    before = {name:C.file_pin(PACKAGE/name,16777216) for name in D.STATIC_NAMES}
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Cases)
    result = unittest.TextTestRunner(verbosity=2,stream=sys.stderr).run(suite)
    after = {name:C.file_pin(PACKAGE/name,16777216) for name in D.STATIC_NAMES}
    if before != after:
        raise ValueError("Whole fixture and production source bytes unchanged")
    report = {"schema":"p196.common04.offline-cases.v1","status":"PASSED" if result.wasSuccessful() else "FAILED",
              "methods":names,"expected":14,"ran":result.testsRun,
              "failures":[{"method":str(test),"text":text} for test,text in result.failures],
              "errors":[{"method":str(test),"text":text} for test,text in result.errors],
              "skipped":[{"method":str(test),"reason":reason} for test,reason in result.skipped],
              "expectedFailures":[str(test) for test,text in result.expectedFailures],
              "unexpectedSuccesses":[str(test) for test in result.unexpectedSuccesses],
              "source_before":before,"source_after":after,"original_endpoint_requests":0,
              "HTTP_observations":"Synthetic injected opener only; no network-backed fixture.",
              "native_acceptance":False}
    C.atomic(Path(args.out),report,initial=True)
    return 0 if result.wasSuccessful() and result.testsRun == 14 else 1

if __name__ == "__main__":
    raise SystemExit(main())
