#!/usr/bin/env python3
"""Twelve owned functional cases for the hosted generation boundary; no Lean."""
import argparse
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import sys
import tarfile
import tempfile
import time
import unittest

parser=argparse.ArgumentParser()
parser.add_argument("--runner",required=True)
parser.add_argument("--report",required=True)
args,unittest_args=parser.parse_known_args()
path=Path(args.runner).resolve(strict=True)
spec=importlib.util.spec_from_file_location("owned_generation",path)
G=importlib.util.module_from_spec(spec);spec.loader.exec_module(G)

def selection():
    return {"schema":G.SCHEMA+".selection","enabled":True,
       "candidate":{"commit":"1"*40,"tree":"2"*40,"expected_tracked_files":1},
       "recipe":G.RECIPE_PIN,"supervisor":G.DRIVER_PIN,"limits":dict(G.LIMITS),
       "aggregate_seconds":G.AGGREGATE_SECONDS,"native_commands":0,"remote_ref_writes":0,
       "original_artifact_requests":0,
       "files":{name:G.pin(b"") for name in ("generation_runner.py","test_generation_runner.py",
                                           "outercatalog_driver.py","generation-recipe.json")}}

class GenerationCases(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory(prefix="p196-generation-owned-")
        self.root=Path(self.temp.name)
    def tearDown(self):
        self.temp.cleanup()
    def test_01_paths(self):
        self.assertEqual(G.relative("docs/catalog/files.csv"),"docs/catalog/files.csv")
        for value in ("","../x","/x","a//b","a/./b","a\\b","a/\n","a/.git/x"):
            with self.subTest(value=value),self.assertRaises(G.Refusal):G.relative(value)
    def test_02_json(self):
        self.assertEqual(G.parsed(G.encoded({"a":1})),{"a":1})
        for raw in (b'{"a":1,"a":2}',b'{"a":NaN}'):
            with self.assertRaises(G.Refusal):G.parsed(raw)
    def test_03_selection(self):
        value=selection();self.assertEqual(G.validate_selection(value),value["candidate"])
        for mutate in (lambda x:x.update(enabled=False),
                       lambda x:x["candidate"].update(commit="0"*40),
                       lambda x:x["limits"].update(wall_seconds=1201),
                       lambda x:x.update(native_commands=1),
                       lambda x:x["files"].update(unexpected=G.pin(b""))):
            value=selection();mutate(value)
            with self.assertRaises(G.Refusal):G.validate_selection(value)
    def test_04_index(self):
        line=b"100644 "+b"a"*40+b" 0\tdocs/x.md\0"
        self.assertEqual(G.index_records(line)[0]["path"],"docs/x.md")
        for raw in (line+line,line.replace(b" 0\t",b" 1\t"),line[:-1],
                    line.replace(b"docs/x.md",b"../x")):
            with self.assertRaises(G.Refusal):G.index_records(raw)
    def test_05_owned_regular_reads(self):
        p=self.root/"body";p.write_bytes(b"owned")
        self.assertEqual(G.regular_read(p,5),b"owned")
        with self.assertRaises(G.Refusal):G.regular_read(p,4)
        link=self.root/"link";link.symlink_to(p)
        with self.assertRaises(OSError):G.regular_read(link,5)
        hard=self.root/"hard";os.link(p,hard)
        with self.assertRaises(G.Refusal):G.regular_read(p,5)
    def test_06_source_modes_and_symlinks(self):
        p=self.root/"file";p.write_bytes(b"x");p.chmod(0o644)
        actual=G.source_file(self.root,"file","100644",time.monotonic()+10)
        self.assertEqual(actual["sha256"],G.pin(b"x")["sha256"])
        with self.assertRaises(G.Refusal):G.source_file(self.root,"file","100755",time.monotonic()+10)
        link=self.root/"link";link.symlink_to("file")
        actual=G.source_file(self.root,"link","120000",time.monotonic()+10)
        self.assertEqual(actual["git_blob"],G.pin(b"file")["git_blob"])
        with self.assertRaises(G.Refusal):G.source_file(self.root,"file","160000",time.monotonic()+10)
    def test_07_inventory_fail_closed(self):
        p=self.root/"file";p.write_bytes(b"x");p.chmod(0o644)
        entries=[{"path":"file","mode":"100644","index_git_blob":G.pin(b"x")["git_blob"]}]
        rows,result=G.inventory(self.root,entries,self.root/"inventory",time.monotonic()+10,True)
        self.assertTrue(result["complete"]);self.assertEqual(len(rows),1)
        entries[0]["index_git_blob"]="0"*40
        with self.assertRaises(G.Refusal):
            G.inventory(self.root,entries,self.root/"bad",time.monotonic()+10,True)
        with self.assertRaises(G.Refusal):
            G.inventory(self.root,entries,self.root/"late",time.monotonic()-1,False)
    def _tests(self,name,body):
        repo=self.root/name;(repo/"tools").mkdir(parents=True)
        module="test_"+name
        support=module+"_root_support"
        (repo/(support+".py")).write_text("VALUE = 73\n")
        (repo/"tools"/(module+".py")).write_text("from "+support+" import VALUE\n"+body)
        out=self.root/(name+"-results")
        try:
            with contextlib.redirect_stdout(io.StringIO()),contextlib.redirect_stderr(io.StringIO()):
                code=G.run_unittests(repo,out)
            return code,G.parsed((out/"result.json").read_bytes()),G.parsed((out/"collection.json").read_bytes())
        finally:
            sys.modules.pop(module,None)
            sys.modules.pop(support,None)
    def test_08_unittest_positive_collection(self):
        body="import unittest\nclass Owned(unittest.TestCase):\n def test_a(self):\n  for i in range(2):\n   with self.subTest(i=i): self.assertLess(i,2)\n def test_b(self): self.assertEqual(VALUE,73)\n"
        code,result,collected=self._tests("owned_positive",body)
        self.assertEqual(code,0);self.assertEqual(result["tests_run"],2)
        self.assertTrue(result["complete"]);self.assertTrue(result["all_tests_passed_without_skips"])
        self.assertEqual(len(collected["tests"]),2)
        self.assertEqual(sum(r["outcome"]=="subtest_success" for r in result["observations"]),2)
    def test_09_unittest_fail_skip_fixture(self):
        body="import unittest\nclass A(unittest.TestCase):\n def test_fail(self): self.fail('owned failure')\n @unittest.skip('owned skip')\n def test_skip(self): pass\nclass B(unittest.TestCase):\n @classmethod\n def setUpClass(cls): raise RuntimeError('owned fixture')\n def test_unattempted(self): pass\n"
        code,result,collected=self._tests("owned_negative",body)
        self.assertEqual(code,1);self.assertEqual(result["collection_count"],3)
        self.assertEqual(result["failures"],1);self.assertEqual(result["errors"],1)
        self.assertEqual(result["skipped"],1);self.assertFalse(result["complete"])
        self.assertEqual(len(result["fixture_observations"]),1)
        self.assertEqual(len(result["unattempted_indices"]),1)
    def _evidence(self,status="FAILED"):
        root=self.root/"evidence";(root/"generation").mkdir(parents=True)
        (root/"generation"/"result.json").write_bytes(G.encoded({"schema":G.SCHEMA+".run","status":status,
           "candidate":selection()["candidate"],"selection":G.pin(b"selection"),"native_commands":0}))
        (root/"binary").write_bytes(bytes(range(256)))
        context={"candidate":selection()["candidate"],"selection":G.pin(b"selection"),
                 "event":{"run_id":1,"attempt":1}}
        return root,context
    def test_10_complete_failed_artifact(self):
        root,context=self._evidence()
        receipt=G.seal_output(root,self.root/"sealed",context,"failure")
        self.assertTrue(receipt["complete_custody"]);self.assertEqual(receipt["generation_status"],"FAILED")
        with tarfile.open(self.root/"sealed"/"complete-evidence.tar.gz","r:gz") as tar:
            self.assertEqual(tar.extractfile("evidence/binary").read(),bytes(range(256)))
            manifest=G.parsed(tar.extractfile("manifest.json").read())
            self.assertFalse(manifest["successful_generation"])
            for row in manifest["files"]:
                self.assertEqual(G.pin(tar.extractfile("evidence/"+row["path"]).read()),row["identity"])
    def test_11_publication_refusals(self):
        root,context=self._evidence()
        link=root/"bad";link.symlink_to(root/"binary")
        with self.assertRaises((OSError,G.Refusal)):G.seal_output(root,self.root/"seal1",context,"failure")
        link.unlink()
        phases=root/"generation"/"phases";phases.mkdir()
        (phases/"x.started.json").write_bytes(b"{}\n")
        with self.assertRaises(G.Refusal):G.seal_output(root,self.root/"seal2",context,"failure")
        (phases/"x.result.json").write_bytes(G.encoded({"cleanup":{"complete":False}}))
        with self.assertRaises(G.Refusal):G.seal_output(root,self.root/"seal3",context,"failure")
        (phases/"x.result.json").write_bytes(G.encoded({"cleanup":{"complete":True}}))
        with self.assertRaises(G.Refusal):G.seal_output(root,self.root/"seal4",context,"success")
        stdout=phases/"x.stdout";stderr=phases/"x.stderr"
        stdout.write_bytes(b"saved");stderr.write_bytes(b"")
        (phases/"x.result.json").write_bytes(G.encoded({"status":"FAILED","cleanup":{"complete":True},
          "streams":{"stdout":{"path":str(stdout),"identity":G.pin(b"saved")},
                     "stderr":{"path":str(stderr),"identity":G.pin(b"")}}}))
        stdout.write_bytes(b"saveX")
        with self.assertRaises(G.Refusal):G.seal_output(root,self.root/"seal5",context,"failure")
        original=G.MAX_OUTPUT_TOTAL
        try:
            G.MAX_OUTPUT_TOTAL=8
            with self.assertRaises(G.Refusal):G.output_inventory(root)
        finally:G.MAX_OUTPUT_TOTAL=original
    def test_12_literal_supervisor_python(self):
        driver=G.load_driver(path.parent/"outercatalog_driver.py");driver.enable_subreaper()
        folder=self.root/"phase";folder.mkdir()
        limits=dict(G.LIMITS);limits.update(wall_seconds=15,stream_bytes_combined=1024)
        record=driver.run_process("owned",[sys.executable,"-I","-B","-c",
             "import sys; print('owned'); sys.stderr.write('error-stream\\n')"],
             self.root,G.clean_environment(self.root,self.root),folder,limits,
             min(os.sched_getaffinity(0)),time.monotonic()+15)
        self.assertEqual(record["status"],"PASS");self.assertEqual(record["exit_code"],0)
        self.assertTrue(record["stream_complete"]);self.assertTrue(record["cleanup"]["complete"])
        self.assertEqual(Path(record["streams"]["stdout"]["path"]).read_bytes(),b"owned\n")
        folder2=self.root/"phase2";folder2.mkdir()
        limits["stream_bytes_combined"]=8
        record=driver.run_process("overflow",[sys.executable,"-I","-B","-c","print('x'*64)"],
             self.root,G.clean_environment(self.root,self.root),folder2,limits,
             min(os.sched_getaffinity(0)),time.monotonic()+15)
        self.assertEqual(record["status"],"FAILED");self.assertTrue(record["overflow"])
        self.assertFalse(record["stream_complete"]);self.assertTrue(record["cleanup"]["complete"])

if __name__=="__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(GenerationCases)
    names=[test.id() for test in suite];observations=[]
    class Result(unittest.TextTestResult):
        def addSuccess(self,test):
            super().addSuccess(test);observations.append({"id":test.id(),"status":"PASS"})
        def addFailure(self,test,err):
            super().addFailure(test,err);observations.append({"id":test.id(),"status":"FAILURE"})
        def addError(self,test,err):
            super().addError(test,err);observations.append({"id":test.id(),"status":"ERROR"})
        def addSkip(self,test,why):
            super().addSkip(test,why);observations.append({"id":test.id(),"status":"SKIP","reason":why})
    result=unittest.TextTestRunner(verbosity=2,resultclass=Result).run(suite)
    receipt={"schema":G.SCHEMA+".case-report","names":names,"observations":observations,
             "count":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
             "skips":len(result.skipped),"was_successful":result.wasSuccessful(),
             "complete":result.testsRun==12 and len(names)==12 and len(observations)==12,
             "native_commands":0}
    G.write_new(Path(args.report),G.encoded(receipt),1048576)
    sys.exit(0 if result.wasSuccessful() and receipt["complete"] else 1)
