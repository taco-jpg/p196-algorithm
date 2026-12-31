#!/usr/bin/env python3
"""Pure hosted-envelope boundary tests. No archive, API, Lean or subprocess work."""
import argparse
import copy
import importlib.util
import stat
import sys
import unittest
import zipfile

parser=argparse.ArgumentParser()
parser.add_argument("--controller",required=True)
args=parser.parse_args()
spec=importlib.util.spec_from_file_location("reviewed_hosted_envelope",args.controller)
E=importlib.util.module_from_spec(spec)
spec.loader.exec_module(E)

def info(name,size=1,kind=stat.S_IFREG):
    x=zipfile.ZipInfo(name)
    x.file_size=size
    x.external_attr=(kind|0o644)<<16
    return x

def selected(prefix="workspace/scratch/5c8c105226cc/"):
    return [info(prefix+E.READY_REL),info(prefix+"fresh_restore/runtime/item")]


def activation_fixture():
    p={"git_blob":"d"*40,"bytes":1,"sha256":"e"*64}
    expected={"schema":"P196_ROOT972_HOSTED646137_ACTIVATION_V1","status":"ROOT_ACTIVATED",
        "controller":p,"workflow":p,"plan":p,"independent_control_review":p,
        "target":"646137","source":E.SOURCE,"entry_owner":"Root972",
        "execution_scope":"ONE_ARCHIVE_HYDRATION_ONE_REBIND_ONE_SOURCE_ENTRY_NO_RETRY"}
    a={**expected,"stage_commit":"b"*40}
    env={"GITHUB_REPOSITORY":E.REPOSITORY,"GITHUB_EVENT_NAME":"push",
         "GITHUB_REF":"refs/heads/main","GITHUB_RUN_NUMBER":"1","GITHUB_RUN_ATTEMPT":"1",
         "GITHUB_SHA":"a"*40,"GITHUB_RUN_ID":"123","ACTIVATION_GIT_BLOB":"f"*40}
    event={"before":"b"*40,"after":"a"*40,"ref":"refs/heads/main","deleted":False,
           "forced":False,"repository":{"full_name":E.REPOSITORY}}
    commit={"sha":"a"*40,"parents":[{"sha":"b"*40}],
            "files":[{"filename":E.PACKET+"/ACTIVATE.json","status":"added","sha":"f"*40}]}
    run={"id":123,"head_sha":"a"*40,"run_attempt":1,"run_number":1,"event":"push",
         "path":E.WORKFLOW,"repository":{"full_name":E.REPOSITORY}}
    return [expected,a,env,event,commit,run]

class EnvelopeBoundaries(unittest.TestCase):
    def test_common_parent_prefix(self):
        prefix,rows=E.select_zip(selected("common/workspace/scratch/5c8c105226cc/"))
        self.assertEqual(prefix,"common/workspace/scratch/5c8c105226cc/")
        self.assertEqual(set(rows),{E.READY_REL,"fresh_restore/runtime/item"})

    def test_root_relative_archive(self):
        prefix,rows=E.select_zip(selected(""))
        self.assertEqual(prefix,"")
        self.assertEqual(len(rows),2)

    def test_ignore_outside_exact_subtree(self):
        prefix,rows=E.select_zip(selected()+[info("home/runner/evidence/RESULT.json")])
        self.assertEqual(len(rows),2)
        self.assertNotIn("home/runner/evidence/RESULT.json",rows)

    def test_traversal_and_absolute_rejected(self):
        for name in ("../bad","/absolute","a/../bad","a/./bad","a//bad","C:/bad","a\\bad"):
            with self.subTest(name=name),self.assertRaises(E.EnvelopeError):
                E.select_zip(selected()+[info(name)])

    def test_duplicate_member_rejected(self):
        with self.assertRaises(E.EnvelopeError):
            E.select_zip(selected()+[info("workspace/scratch/5c8c105226cc/"+E.READY_REL)])

    def test_symlink_rejected_even_outside(self):
        with self.assertRaises(E.EnvelopeError):
            E.select_zip(selected()+[info("outside/link",kind=stat.S_IFLNK)])

    def test_two_ready_suffixes_rejected(self):
        with self.assertRaises(E.EnvelopeError):
            E.select_zip(selected()+selected("other/workspace/scratch/5c8c105226cc/"))

    def test_file_parent_collision_rejected(self):
        with self.assertRaises(E.EnvelopeError):
            E.select_zip(selected()+[info("workspace/scratch/5c8c105226cc/fresh_restore")])

    def test_member_limit_and_encryption_rejected(self):
        huge=info("outside/huge",E.MAX_MEMBER_BYTES+1)
        encrypted=info("outside/encrypted")
        encrypted.flag_bits=1
        for row in (huge,encrypted):
            with self.subTest(name=row.filename),self.assertRaises(E.EnvelopeError):
                E.select_zip(selected()+[row])

    def test_tokenless_child_environment(self):
        out=E.child_environment({"PATH":"/usr/bin","GITHUB_TOKEN":"hidden","ACTIONS_RUNTIME_TOKEN":"hidden",
                                 "SECRET_VALUE":"hidden","X_PASSWORD":"hidden","CREDENTIAL_FILE":"hidden"})
        self.assertEqual(out["PATH"],"/usr/bin")
        self.assertFalse(any(word in k.upper() for k in out for word in ("TOKEN","SECRET","PASSWORD","CREDENTIAL")))
        self.assertEqual(out["PYTHONDONTWRITEBYTECODE"],"1")

    def test_activation_identity_accepts_only_exact_case(self):
        data=activation_fixture()
        E.check_activation_identity(*data)

    def test_activation_parent_attempt_and_delta_rejected(self):
        base=activation_fixture()
        mutations=[
            lambda x:x[2].__setitem__("GITHUB_RUN_ATTEMPT","2"),
            lambda x:x[2].__setitem__("GITHUB_RUN_NUMBER","2"),
            lambda x:x[3].__setitem__("before","c"*40),
            lambda x:x[4]["parents"].append({"sha":"c"*40}),
            lambda x:x[4]["files"].append({"filename":"unrelated","status":"added","sha":"c"*40}),
            lambda x:x[5].__setitem__("head_sha","c"*40),
        ]
        for i,mutate in enumerate(mutations):
            data=copy.deepcopy(base)
            mutate(data)
            with self.subTest(case=i),self.assertRaises(E.EnvelopeError):
                E.check_activation_identity(*data)

if __name__=="__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(EnvelopeBoundaries)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if result.wasSuccessful() and result.testsRun==12 else 1)
