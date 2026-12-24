"""Verify fresh-main source binding without network, remote refs, Lean or catalog execution."""
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

import a85_source_context as C

class SourceContextTests(unittest.TestCase):
    def test_exact_run_header_and_scope(self):
        env={"GITHUB_SHA":"a"*40,"GITHUB_RUN_ID":"9","GITHUB_RUN_ATTEMPT":"1"}
        row={"status":"PREPARED_IMMUTABLE_SOURCE","workflow_source_commit":"a"*40,
             "checked_source_commit":"b"*40,"checked_tree":"c"*40,
             "expected_main":"d"*40,"expected_main_tree":"e"*40,
             "run_id":"9","run_attempt":"1","refs_changed":False,"lean_calls":0}
        C.validate_header(row,env)
        for key,value in [("status","STARTED"),("workflow_source_commit","f"*40),
                          ("run_id","10"),("run_attempt","2"),("refs_changed",True),
                          ("lean_calls",1),("checked_source_commit","not-a-hash")]:
            bad=copy.deepcopy(row); bad[key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):
                C.validate_header(bad,env)

    def test_default_source_remains_original_workflow(self):
        self.assertEqual(C.checked_source(Path("."),{"GITHUB_SHA":"a"*40}),"a"*40)

    def test_real_git_overlay_and_provenance(self):
        with tempfile.TemporaryDirectory() as directory:
            home=Path(directory); root=home/"repo"; root.mkdir()
            environment=dict(os.environ,GIT_AUTHOR_NAME="Fixture",GIT_AUTHOR_EMAIL="fixture@example.invalid",
                             GIT_COMMITTER_NAME="Fixture",GIT_COMMITTER_EMAIL="fixture@example.invalid")
            def git(*args,input=None):
                return subprocess.check_output(["git",*args],cwd=root,env=environment,
                                               input=input,stderr=subprocess.DEVNULL)
            def write(path,raw):
                dest=root/path; dest.parent.mkdir(parents=True,exist_ok=True)
                dest.write_bytes(raw)
            def commit(message):
                git("add","."); git("commit","-qm",message)
                return git("rev-parse","HEAD").decode().strip()
            git("init","-q")
            write("catalog.txt",b"old")
            write(C.RETIREMENT,b"old retirement")
            base=commit("base")
            original={"expected_main":base,"expected_main_tree":git("rev-parse",base+"^{tree}").decode().strip(),
                      "owned_paths":["owned.txt",C.PLAN],"checked_input_sha256":{}}
            write("owned.txt",b"frozen source")
            write(C.PLAN,(json.dumps(original,sort_keys=True)+"\n").encode())
            workflow=commit("frozen overlay")
            git("checkout","--detach","-q",base)
            write("catalog.txt",b"current canonical history")
            write(C.RETIREMENT,b"reviewed queue max")
            current=commit("concurrent disjoint change")
            main_tree=git("rev-parse",current+"^{tree}").decode().strip()
            retirement_blob=git("rev-parse",current+":"+C.RETIREMENT).decode().strip()
            intervening={"catalog.txt",C.RETIREMENT}
            plan=C.expected_plan(original,workflow,current,main_tree,intervening)
            plan_raw=(json.dumps(plan,sort_keys=True)+"\n").encode()
            write("owned.txt",b"frozen source"); write(C.PLAN,plan_raw)
            git("add",".")
            tree=git("write-tree").decode().strip()
            def prepared(tree_id=tree,parents=None):
                parents=[current,workflow] if parents is None else parents
                args=["commit-tree",tree_id]
                for parent in parents: args.extend(["-p",parent])
                return git(*args,input=b"prepared\n").decode().strip()
            source=prepared()
            with patch.object(C,"RETIREMENT_QUEUED_BLOB",retirement_blob):
                C.verify_tree_context(root,workflow,source,current,main_tree,original,["catalog.txt"])
                with self.assertRaises(ValueError):
                    C.verify_tree_context(root,workflow,prepared(parents=[current]),current,
                                          main_tree,original,["catalog.txt"])
                for path,raw in [("owned.txt",b"mutated frozen source"),("unowned.txt",b"extra"),
                                 (C.PLAN,b"{}")]:
                    git("read-tree","--reset","-u",tree)
                    write(path,raw); git("add",path)
                    bad=prepared(git("write-tree").decode().strip())
                    with self.subTest(path=path),self.assertRaises(ValueError):
                        C.verify_tree_context(root,workflow,bad,current,main_tree,original,["catalog.txt"])
                git("read-tree","--reset","-u",tree)
                git("checkout","--detach","-q",source)
                receipt={"status":"PREPARED_IMMUTABLE_SOURCE","workflow_source_commit":workflow,
                         "checked_source_commit":source,"checked_tree":tree,
                         "expected_main":current,"expected_main_tree":main_tree,
                         "run_id":"9","run_attempt":"1","refs_changed":False,"lean_calls":0,
                         "prepared_plan_sha256":hashlib.sha256(plan_raw).hexdigest()}
                output=home/"direct196-source-preparation"; output.mkdir()
                raw=(json.dumps(receipt)+"\n").encode()
                (output/"receipt.json").write_bytes(raw)
                env={"GITHUB_SHA":workflow,"GITHUB_RUN_ID":"9","GITHUB_RUN_ATTEMPT":"1",
                     "RUNNER_TEMP":str(home),"P196_PREPARED_SOURCE_RECEIPT":str(output/"receipt.json"),
                     "P196_PREPARED_SOURCE_SHA256":hashlib.sha256(raw).hexdigest()}
                with patch.dict(sys.modules,{"research_catalog":types.SimpleNamespace(OUTPUTS=["catalog.txt"])}):
                    self.assertEqual(C.checked_source(root,env),source)
                    bad=dict(env,P196_PREPARED_SOURCE_SHA256="0"*64)
                    with self.assertRaises(ValueError): C.checked_source(root,bad)
                    bad=dict(env,GITHUB_SHA="f"*40)
                    with self.assertRaises(ValueError): C.checked_source(root,bad)

if __name__=="__main__":
    unittest.main()
