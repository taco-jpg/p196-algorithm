#!/usr/bin/env python3
"""Sixteen owned synthetic methods; no real Git, network, Lean or authority."""
import base64
import copy
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
FORBIDDEN = []
def audit(event, args):
    if event.startswith(("socket.", "subprocess.")) or event in (
        "os.system", "os.exec", "os.posix_spawn", "os.fork", "os.forkpty"):
        FORBIDDEN.append(event)
        raise RuntimeError("fixture forbidden operation: " + event)
sys.addaudithook(audit)

def pin(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

manifest=json.loads((HERE/"source-manifest.json").read_bytes())
for name in ("pack_transport.py","test_pack_transport.py","input.json","composition.json"):
    raw=(HERE/name).read_bytes()
    if pin(raw)!=manifest["files"][name]:
        raise SystemExit("synthetic source whole identity mismatch")
spec=importlib.util.spec_from_file_location("checked_pack_transport", HERE/"pack_transport.py")
C=importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
SUBJECT=json.loads((HERE/"input.json").read_bytes())
COMPOSITION=json.loads((HERE/"composition.json").read_bytes())
OPERATIONS,NODES=C.validate_composition(COMPOSITION,SUBJECT)


class Done:
    def __init__(self, code=0):
        self.returncode=code
        self.pid=987654
    def poll(self):
        return self.returncode
    def wait(self, timeout=None):
        return self.returncode


class OwnedTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix="frontier2651-fixture-")
        self.root=Path(self.temp.name)
        (self.root/".git"/"objects").mkdir(parents=True)
        (self.root/"out").mkdir()
        self.evidence=C.Evidence(self.root/"out")
        self.token="fixture-token-never-a-real-credential"
        self.controller="1"*40

    def tearDown(self):
        self.temp.cleanup()
        self.assertEqual(FORBIDDEN, [])

    def runner(self):
        return C.Git(self.root,self.evidence,self.controller,self.token,time.time()+1000)

    def fake_popen(self, stdout=b"ok\n", stderr=b"", code=0, observer=None):
        def start(argv, **kw):
            if observer is not None:
                observer(argv,kw)
            kw["stdout"].write(stdout)
            kw["stderr"].write(stderr)
            kw["stdout"].flush()
            kw["stderr"].flush()
            return Done(code)
        return start

    def actual_diff(self):
        return b"".join((":000000 "+r["mode"]+" "+"0"*40+" "+r["git_blob"]+" A\0"+r["path"]+"\0").encode()
                        for r in OPERATIONS)

    def test_01_exact_fixed_whole_subject_and_graph(self):
        self.assertEqual(C.identity((HERE/"input.json").read_bytes()),C.INPUT_PIN)
        self.assertEqual(C.identity((HERE/"composition.json").read_bytes()),C.COMPOSITION_PIN)
        self.assertEqual(C.validate_input(SUBJECT),SUBJECT)
        ops,nodes=C.validate_composition(COMPOSITION,SUBJECT)
        self.assertEqual((len(ops),len(nodes)),(2651,455))
        self.assertEqual(sum(r["bytes"] for r in ops),413226042)
        self.assertEqual(len(SUBJECT["selected_nodes"]),455)
        self.assertTrue(all(row["server_presence_before"] is None for row in SUBJECT["selected_nodes"]))
        self.assertEqual(max(row["bytes"] for row in ops),13749295)
        self.assertEqual(sum(n["before"] is None for n in nodes),444)

    def test_02_reject_changed_base_unselected_entry_and_partition(self):
        for mutate in (
            lambda v: v["before"].update(actual_commit="0"*40),
            lambda v: v["after"].update(tree="0"*40),
            lambda v: v["nodes"][0]["after_entries"][0].update(sha="0"*40),
            lambda v: v["operations"][0].update(path="lean/P196/Forbidden.lean"),
            lambda v: v["operations"][0].update(mode="100755"),
            lambda v: v["operations"][0]["identity"].update(bytes=C.MAX_PAYLOAD_BYTES+1),
            lambda v: v["operations"].pop(),
            lambda v: v["counts"].update(additions=2652),
        ):
            value=copy.deepcopy(COMPOSITION)
            mutate(value)
            with self.assertRaises(C.Stop):
                C.validate_composition(value,SUBJECT)
        bad=copy.deepcopy(SUBJECT)
        bad["selected_nodes"][0]=bad["selected_nodes"][1]
        with self.assertRaises(C.Stop):
            C.validate_composition(COMPOSITION,bad)

    def test_03_fixed_input_branches_fences_and_actual_nulls(self):
        for key,value in (("control_branch","other"),("custody_branch","main"),("controller_parent","0"*40)):
            bad=copy.deepcopy(SUBJECT);bad[key]=value
            with self.assertRaises(C.Stop):
                C.validate_input(bad)
        bad=copy.deepcopy(SUBJECT);bad["actual"]["run"]=1
        with self.assertRaises(C.Stop):
            C.validate_input(bad)
        bad=copy.deepcopy(SUBJECT);bad["limits"]["transport_fence"]=21
        with self.assertRaises(C.Stop):
            C.validate_input(bad)
        with self.assertRaises(C.Stop):
            C.parse(b'{"a":1,"a":2}')

    def test_04_raw_tree_order_modes_and_exact_whole_nodes(self):
        rows=[{"path":"a.txt","mode":"100644","type":"blob","sha":"1"*40},
              {"path":"a","mode":"040000","type":"tree","sha":"2"*40}]
        expected=b"100644 a.txt\0"+bytes.fromhex("1"*40)+b"40000 a\0"+bytes.fromhex("2"*40)
        self.assertEqual(C.tree_raw(rows),expected)
        self.assertEqual(C.tree_raw(list(reversed(rows))),expected)
        for node in NODES:
            self.assertEqual(C.object_id("tree",C.tree_raw(node["after_entries"])),node["after"])
        for rows in ([rows[0],rows[0]],[{"path":"../bad","mode":"100644","type":"blob","sha":"1"*40}],
                     [{"path":"bad","mode":"120000","type":"blob","sha":"1"*40}]):
            with self.assertRaises(C.Stop):
                C.tree_raw(rows)

    def test_05_owned_payload_hash_bytes_and_no_extra_file(self):
        (self.root/"payloads").mkdir()
        raw=b"owned payload\n";identity=C.identity(raw)
        (self.root/"payloads"/identity["git_blob"]).write_bytes(raw)
        op=dict(identity,path="research/orbit196/owned/source.txt",mode="100644",type="blob")
        rows=C.payloads(self.root,[op])
        self.assertEqual(rows[0]["identity"],identity)
        (self.root/"payloads"/identity["git_blob"]).write_bytes(b"changed")
        with self.assertRaises(C.Stop):
            C.payloads(self.root,[op])
        (self.root/"payloads"/identity["git_blob"]).write_bytes(raw)
        (self.root/"payloads"/"unexpected").write_bytes(b"x")
        with self.assertRaises(C.Stop):
            C.payloads(self.root,[op])

        # The new subject contains files larger than the old4388929-byte selection.
        (self.root/"payloads"/"unexpected").unlink()
        (self.root/"payloads"/identity["git_blob"]).unlink()
        larger=b"x"*4388930
        large_pin=C.identity(larger)
        large_path=self.root/"payloads"/large_pin["git_blob"]
        large_path.write_bytes(larger)
        large_op=dict(large_pin,path="research/orbit196/owned/larger.txt",mode="100644",type="blob")
        self.assertEqual(C.payloads(self.root,[large_op])[0]["identity"],large_pin)
        with large_path.open("r+b") as stream:
            stream.truncate(C.MAX_PAYLOAD_BYTES+1)
        with self.assertRaises(C.Stop):
            C.payloads(self.root,[large_op])

    def test_06_regular_file_symlink_hardlink_and_bounds(self):
        p=self.root/"owned";p.write_bytes(b"abc")
        self.assertEqual(C.read_regular(p,3),b"abc")
        with self.assertRaises(C.Stop):
            C.read_regular(p,2)
        linked=self.root/"linked";linked.symlink_to(p)
        with self.assertRaises(C.Stop):
            C.read_regular(linked,3)
        hard=self.root/"hard";os.link(p,hard)
        with self.assertRaises(C.Stop):
            C.read_regular(p,3)

    def test_07_exact_diff_and_modification_deletion_rejection(self):
        raw=self.actual_diff()
        result=C.verify_diff(raw,OPERATIONS)
        self.assertEqual((result["additions"],result["modifications"],result["deletions"]),(2651,0,0))
        for bad in (raw.replace(b" A\0",b" M\0",1),raw.replace(b":000000",b":100644",1),
                    raw[:-1],raw.replace(b"research/orbit196/",b"research/elsewhere/",1)):
            with self.assertRaises((C.Stop,ValueError)):
                C.verify_diff(bad,OPERATIONS)

    def test_08_controller_complete_equality_no_extra_paths(self):
        expected={"controls/a":"1"*40,"payloads/"+"2"*40:"2"*40}
        raw=b"".join(("100644 blob "+sha+"\t"+path+"\0").encode() for path,sha in expected.items())
        self.assertEqual(C.controller_rows(raw,expected),2)
        for bad in (raw+raw.split(b"\0")[0]+b"\0",raw.replace(b"100644",b"100755",1),raw[:-1]):
            with self.assertRaises((C.Stop,ValueError)):
                C.controller_rows(bad,expected)
        with self.assertRaises(C.Stop):
            C.controller_rows(raw,{"controls/a":"1"*40})

        # Exact larger operational carrier, then actual byte-cap acceptance/rejection.
        complete={C.WORKFLOW_PATH:"0"*40,"controls/source-manifest.json":"0"*40,
                  "controls/root-source.json":"0"*40,"controls/authority.json":"0"*40}
        complete.update({"controls/"+name:manifest["files"][name]["git_blob"] for name in C.FIXED_NAMES})
        complete.update({"payloads/"+row["git_blob"]:row["git_blob"] for row in OPERATIONS})
        listing=b"".join(("100644 blob "+sha+"\t"+path+"\0").encode() for path,sha in complete.items())
        self.assertEqual(len(complete),2659)
        self.assertEqual(C.controller_rows(listing,complete),2659)
        missing=dict(complete);missing.pop(next(iter(missing)))
        with self.assertRaises(C.Stop):
            C.controller_rows(listing,missing)
        fixed={"files":{name:{"bytes":0} for name in C.FIXED_NAMES}}
        rendered={name:{"bytes":0} for name in C.PIN_ENV}
        self.assertEqual(C.controller_size(b"",fixed,rendered),413226042)
        self.assertGreater(C.controller_size(b"",fixed,rendered),134217728)
        fixed["files"]["pack_transport.py"]["bytes"]=C.MAX_CONTROLLER_BYTES-413226042
        self.assertEqual(C.controller_size(b"",fixed,rendered),C.MAX_CONTROLLER_BYTES)
        with self.assertRaises(C.Stop):
            C.controller_size(b"x",fixed,rendered)

    def test_09_complete_raw_batch_including_nul_bytes(self):
        expected=[(n["after"],C.tree_raw(n["after_entries"])) for n in NODES[:3]]
        raw=b"".join((sha+" tree "+str(len(body))+"\n").encode()+body+b"\n" for sha,body in expected)
        self.assertEqual(C.batch_trees(raw,expected),3)
        for bad in (raw[:-1],raw+b"x",raw.replace(b" tree ",b" blob ",1)):
            with self.assertRaises(C.Stop):
                C.batch_trees(bad,expected)

    def test_10_commit_exact_tree_and_sole_parent(self):
        raw=("tree "+C.TARGET_TREE+"\nparent "+C.BASE_COMMIT+"\nauthor fixture <f@invalid> 1 +0000\n"
             "committer fixture <f@invalid> 1 +0000\n\nowned fixture\n").encode()
        self.assertEqual(C.commit_parts(raw,C.TARGET_TREE,C.BASE_COMMIT)["parents"],[C.BASE_COMMIT])
        for bad in (raw.replace(b"\nauthor ",("\nparent "+"3"*40+"\nauthor ").encode(),1),
                    raw.replace(C.TARGET_TREE.encode(),b"4"*40),raw.replace(C.BASE_COMMIT.encode(),b"5"*40)):
            with self.assertRaises(C.Stop):
                C.commit_parts(bad,C.TARGET_TREE,C.BASE_COMMIT)

    def test_11_real_runner_captures_complete_success_and_failure_streams(self):
        seen=[]
        def observe(argv,kw):
            seen.append((argv,kw["env"]))
        g=self.runner()
        with mock.patch.object(C.subprocess,"Popen",self.fake_popen(b"raw\0stdout\n",b"warning\n",0,observe)):
            self.assertEqual(g.run(["--version"]),b"raw\0stdout\n")
        self.assertEqual(base64.b64decode(g.calls[0]["stdout"]["complete_base64"]),b"raw\0stdout\n")
        self.assertEqual(base64.b64decode(g.calls[0]["stderr"]["complete_base64"]),b"warning\n")
        self.assertNotIn("GITHUB_TOKEN",seen[0][1])
        self.assertNotIn("GIT_CONFIG_VALUE_0",seen[0][1])
        self.assertIn("--no-lazy-fetch",seen[0][0])
        with mock.patch.object(C.subprocess,"Popen",self.fake_popen(b"partial\n",b"exact failure\n",17)):
            with self.assertRaises(C.Stop):
                g.run(["--version"])
        self.assertEqual(g.calls[-1]["exit_code"],17)
        self.assertEqual(base64.b64decode(g.calls[-1]["stderr"]["complete_base64"]),b"exact failure\n")

    def test_12_overflow_retains_bounded_prefix_and_rejects(self):
        g=self.runner()
        with mock.patch.object(C,"MAX_STREAM",4),mock.patch.object(C.subprocess,"Popen",self.fake_popen(b"123456",b"",0)):
            with self.assertRaises(C.Stop):
                g.run(["--version"])
        self.assertTrue(g.calls[0]["overflow"])
        self.assertFalse(g.calls[0]["stdout"]["complete"])
        self.assertEqual(base64.b64decode(g.calls[0]["stdout"]["complete_base64"]),b"12345")
        self.assertEqual(g.calls[0]["stdout_observed_bytes"],6)

    def test_13_network_scope_single_attempt_and_empty_lease(self):
        g=self.runner()
        fetch=["fetch","--no-tags","--no-recurse-submodules","--depth=2","--filter=blob:none",
               "--no-write-fetch-head",C.URL,self.controller]
        with mock.patch.object(C.subprocess,"Popen",self.fake_popen(b"",b"fetch rejected",1)):
            with self.assertRaises(C.Stop):
                g.run(fetch,kind="fetch")
        self.assertEqual(g.network,{"fetch":1})
        with self.assertRaises(C.Stop):
            g.run(fetch,kind="fetch")
        with self.assertRaises(C.Stop):
            g.allowed(["push","--mirror",C.URL],"local")
        g.push_commit="6"*40
        selected=["push","--porcelain","--no-verify","--thin",
                  "--force-with-lease=refs/heads/"+C.CUSTODY+":",C.URL,
                  g.push_commit+":refs/heads/"+C.CUSTODY]
        g.allowed(selected,"push")
        for bad in (selected[:-1]+[g.push_commit+":refs/heads/main"],
                    [x.replace("--force-with-lease=","--force=") for x in selected]):
            with self.assertRaises(C.Stop):
                g.allowed(bad,"push")

    def test_14_secrets_are_not_retained_or_accepted(self):
        g=self.runner()
        with mock.patch.object(C.subprocess,"Popen",self.fake_popen(
            b"prefix "+self.token.encode()+b" "+g.basic.encode(),b"",0)):
            with self.assertRaises(C.Stop):
                g.run(["--version"])
        raw=(self.root/"out"/"git-journal.jsonl").read_bytes()
        self.assertNotIn(self.token.encode(),raw)
        self.assertNotIn(g.basic.encode(),raw)
        self.assertTrue(g.calls[0]["redacted_secret"])
        self.assertIn(b"[REDACTED_AUTH]",base64.b64decode(g.calls[0]["stdout"]["complete_base64"]))

    def test_15_exact_authority_schema_fences_and_time(self):
        dummy={"bytes":1,"sha256":"1"*64,"git_blob":"1"*40}
        rendered={"ROOT_SOURCE":dummy,"MANIFEST":dummy}
        auth={"schema":"p196.frontier2651.native-git-pack.authority.v1","issuer":"agent301","approved":True,
              "repository":C.REPOSITORY,"control_branch":C.BRANCH,"custody_branch":C.CUSTODY,
              "controller_parent":C.BASE_COMMIT,"source":dummy,"manifest":dummy,"input":C.INPUT_PIN,
              "composition":C.COMPOSITION_PIN,"assembly_fence":20,"transport_fence":22,
              "first_attempt_only":True,"event":"push","max_pushes":1,"max_fetches":1,"max_ls_remote":2,
              "local_tree_objects":455,"max_new_server_tree_subjects":455,"server_tree_presence_before":None,"local_commits":1,"main_updates":0,
              "rest_posts":0,"original_requests":0,"native_lean_calls":0,
              "issued_at":"2020-01-01T00:00:00Z","expires_at":"2020-01-01T00:30:00Z"}
        now=C.iso_time("2020-01-01T00:01:00Z")
        self.assertEqual(C.validate_authority(auth,rendered,now),(
            C.iso_time(auth["issued_at"]),C.iso_time(auth["expires_at"])))
        for key,value in (("approved",None),("issuer","other"),("assembly_fence",19),("transport_fence",21),
                          ("custody_branch","main"),("controller_parent","0"*40),("max_pushes",2),
                          ("rest_posts",1),("original_requests",1),("max_new_server_tree_subjects",456),
                          ("server_tree_presence_before",True)):
            bad=copy.deepcopy(auth);bad[key]=value
            with self.assertRaises(C.Stop):
                C.validate_authority(bad,rendered,now)
        for now in (C.iso_time(auth["issued_at"])-1,C.iso_time(auth["expires_at"])-10):
            with self.assertRaises(C.Stop):
                C.validate_authority(auth,rendered,now)

    def test_16_deadlines_storage_denials_and_command_cap(self):
        g=self.runner();g.started-=C.PROCESS_SECONDS+1
        with self.assertRaises(C.Stop):
            g.run(["--version"])
        g=self.runner();g.calls=[{}]*C.MAX_COMMANDS
        with self.assertRaises(C.Stop):
            g.run(["--version"])
        self.assertEqual(C.MAX_COMMANDS,512)
        self.assertEqual(len(NODES)+14,469)
        g=self.runner();g.calls=[{}]*(C.MAX_COMMANDS-1)
        with mock.patch.object(C.subprocess,"Popen",self.fake_popen(b"",b"",0)):
            self.assertEqual(g.run(["--version"]),b"")
            with self.assertRaises(C.Stop):
                g.run(["--version"])
        self.assertEqual(len(g.calls),512)
        (self.root/".git"/"objects"/"owned").write_bytes(b"12345")
        with mock.patch.object(C,"MAX_GIT_STORAGE",4):
            with self.assertRaises(C.Stop):
                C.storage_size(self.root/".git"/"objects")
        def denied(*args,**kwargs):
            kwargs["onerror"](PermissionError("owned fixture denied"))
            return iter(())
        with mock.patch.object(C.os,"walk",denied):
            with self.assertRaises(PermissionError):
                C.storage_size(self.root/".git"/"objects")
        self.assertEqual(FORBIDDEN,[])


if __name__=="__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(OwnedTests)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    good=(result.wasSuccessful() and result.testsRun==16 and not result.skipped
          and not result.expectedFailures and not result.unexpectedSuccesses and not FORBIDDEN)
    print(json.dumps({"schema":"p196.frontier2651.native-git-pack.tests.v1","tests":result.testsRun,
                      "success":good,"failures":len(result.failures),"errors":len(result.errors),
                      "skips":len(result.skipped),"forbidden_attempts":FORBIDDEN,
                      "actual_git_processes":0,"network_calls":0,"native_calls":0}),flush=True)
    raise SystemExit(0 if good else 1)
