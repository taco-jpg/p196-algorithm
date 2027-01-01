#!/usr/bin/env python3
"""Offline exact collector transport cases; no repository or native execution."""
import argparse
import ast
import base64
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import sys
import types
import unittest

EXPECTED_COLLECTOR = {"bytes":35562,"sha256":"c9b645d91d558c1118c331459c0b0c486204ab4bc42ac4287f6197ebf6e5857c","git_blob":"b5ae39e11957cc1794ca1c9994bbd49451ed33fb"}
COLLECTOR_RAW = None

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

class Sink(io.BytesIO):
    def __init__(self):
        super().__init__()
        self.events = []
    def write(self, raw):
        self.events.append(("write",bytes(raw)))
        return super().write(raw)
    def flush(self):
        self.events.append(("flush",None))
        return super().flush()

def actual(sink):
    names = {"need","pin","relative","emit_record","emit_body","capture"}
    tree = ast.parse(COLLECTOR_RAW.decode("utf-8"))
    nodes = [n for n in tree.body if (isinstance(n,ast.FunctionDef) and n.name in names)
             or (isinstance(n,ast.Assign) and len(n.targets)==1
                 and isinstance(n.targets[0],ast.Name)
                 and n.targets[0].id in ("LOG_PART_BYTES","LOG_RECORD_BYTES"))]
    if {n.name for n in nodes if isinstance(n,ast.FunctionDef)} != names:
        raise ValueError("exact actual transport functions")
    scope = {"base64":base64,"hashlib":hashlib,"json":json,"files":[],
             "sys":types.SimpleNamespace(stdout=types.SimpleNamespace(buffer=sink))}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),"<exact-collector-transport>","exec"),scope)
    scope["R"] = types.SimpleNamespace(pin=scope["pin"])
    return scope

def records(raw):
    if not raw.endswith(b"\n"):
        raise ValueError("complete record newline")
    out = []
    for line in raw.splitlines(keepends=True):
        if not line.endswith(b"\n") or b"\r" in line or len(line)>32768:
            raise ValueError("bounded single line")
        marker,value = line[:-1].decode("ascii").split(" ",1)
        row = json.loads(value)
        if type(row) is not dict:
            raise ValueError("record object")
        out.append((marker,row))
    return out

def encoded(rows):
    return b"".join((m+" "+json.dumps(r,sort_keys=True)+"\n").encode("ascii") for m,r in rows)

def reconstruct(raw):
    rows = records(raw)
    def need(x):
        if not x:
            raise ValueError("invalid complete transport")
    if len(rows)==1:
        marker,row = rows[0]
        need(marker=="P196_PREFLIGHT_WHOLE" and set(row)=={"path","identity","encoding","data"}
             and row["encoding"]=="base64")
        out = base64.b64decode(row["data"],validate=True)
        need(base64.b64encode(out).decode("ascii")==row["data"]
             and len(out)<=16384 and identity(out)==row["identity"])
        return row["path"],out
    marker,first = rows[0]
    need(marker=="P196_PREFLIGHT_PARTS"
         and set(first)=={"path","identity","encoding","part_bytes","part_count"}
         and first["encoding"]=="base64-parts" and type(first["part_bytes"]) is int
         and first["part_bytes"]==16384 and type(first["part_count"]) is int)
    count,total = first["part_count"],first["identity"]["bytes"]
    need(type(total) is int and 16384<total<=1048576 and 2<=count<=64
         and count==(total+16383)//16384 and len(rows)==count+2)
    chunks = []
    for i,(marker,row) in enumerate(rows[1:-1]):
        need(marker=="P196_PREFLIGHT_PART"
             and set(row)=={"path","whole","index","offset","identity","encoding","data"}
             and row["path"]==first["path"] and row["whole"]==first["identity"]
             and type(row["index"]) is int and row["index"]==i
             and type(row["offset"]) is int and row["offset"]==i*16384
             and row["encoding"]=="base64")
        part = base64.b64decode(row["data"],validate=True)
        need(base64.b64encode(part).decode("ascii")==row["data"]
             and len(part)==min(16384,total-i*16384) and identity(part)==row["identity"])
        chunks.append(part)
    marker,last = rows[-1]
    need(marker=="P196_PREFLIGHT_PARTS_END" and set(last)=={"path","identity","part_count"}
         and last["path"]==first["path"] and last["identity"]==first["identity"]
         and type(last["part_count"]) is int and last["part_count"]==count)
    out = b"".join(chunks)
    need(identity(out)==first["identity"])
    return first["path"],out

class BoundedCollectorOutputTests(unittest.TestCase):
    def setUp(self):
        self.sink = Sink()
        self.m = actual(self.sink)
    def emit(self, raw):
        self.m["emit_body"]("phases/evidence.stdout",raw,identity(raw))
        output = self.sink.getvalue()
        self.assertEqual(reconstruct(output),("phases/evidence.stdout",raw))
        self.assertTrue(all(len(x)<=32768 for x in output.splitlines(keepends=True)))
        return output

    def test01_empty_body_retains_whole_identity(self):
        self.assertEqual(records(self.emit(b""))[0][0],"P196_PREFLIGHT_WHOLE")
        self.assertEqual([x[0] for x in self.sink.events],["write","flush"])

    def test02_binary_and_multibyte_utf8_are_lossless(self):
        self.emit(bytes(range(256))*71+("π𐐀\n".encode("utf-8")*127))

    def test03_part_boundary_and_one_over(self):
        for size,count in ((16384,1),(16385,4)):
            with self.subTest(size=size):
                self.setUp()
                self.assertEqual(len(records(self.emit(b"A"*size))),count)

    def test04_recorded_large_payload_sizes_fit_bounded_lines(self):
        for size in (294372,681116):
            with self.subTest(size=size):
                self.setUp()
                raw=(bytes(range(256))*((size+255)//256))[:size]
                output=self.emit(raw)
                self.assertLess(max(map(len,output.splitlines(keepends=True))),24000)

    def test05_exact_export_ceiling_and_one_over_refusal(self):
        self.assertEqual(len(records(self.emit(b"z"*1048576))),66)
        self.setUp()
        with self.assertRaisesRegex(ValueError,"exact bounded log body"):
            self.m["emit_body"]("evidence.bin",b"x"*1048577,identity(b"x"*1048577))
        self.assertEqual(self.sink.getvalue(),b"")

    def test06_capture_keeps_artifact_only_and_export_false(self):
        for raw,export in ((b"x"*1048577,True),(b"private",False)):
            with self.subTest(size=len(raw),export=export):
                self.setUp()
                self.m["capture"]("evidence.bin",raw,export)
                self.assertEqual(self.sink.getvalue(),b"")
                self.assertEqual(self.m["files"],[{
                    "path":"evidence.bin","identity":identity(raw),
                    "complete_CI_read":True,"Root_log_body_available":False}])

    def test07_missing_duplicate_reordered_truncated_parts_refuse(self):
        rows=records(self.emit(b"q"*50000))
        cases={"missing":rows[:2]+rows[3:],
               "duplicate":rows[:2]+[copy.deepcopy(rows[1])]+rows[2:],
               "reordered":rows[:1]+[rows[2],rows[1]]+rows[3:],
               "truncated":rows[:-1]}
        for name,value in cases.items():
            with self.subTest(name=name),self.assertRaises(ValueError):
                reconstruct(encoded(value))

    def test08_tampered_bytes_hash_offsets_whole_and_end_refuse(self):
        rows=records(self.emit(b"q"*50000))
        cases=[]
        for field,value in (("data",base64.b64encode(b"X"*16384).decode("ascii")),
                            ("offset",1),("index",True),("path","other.bin"),
                            ("identity",identity(b"wrong")),("whole",identity(b"wrong"))):
            changed=copy.deepcopy(rows)
            changed[1][1][field]=value
            cases.append((field,changed))
        changed=copy.deepcopy(rows)
        changed[-1][1]["part_count"]=True
        cases.append(("end",changed))
        changed=copy.deepcopy(rows)
        changed[0][1]["extra"]=None
        cases.append(("extra",changed))
        for name,value in cases:
            with self.subTest(name=name),self.assertRaises(ValueError):
                reconstruct(encoded(value))

    def test09_named_receipts_share_one_flushed_stream(self):
        self.m["emit_body"]("first.bin",b"",identity(b""))
        for marker,value in (("FIXED210_ACTUAL48",{"count":48}),
                             ("FIXED132_ACTUAL40",{"count":40}),
                             ("P196_PREFLIGHT_CLOSED",{"phases":12})):
            self.m["emit_record"](marker,value)
        self.assertEqual([x[0] for x in records(self.sink.getvalue())],[
            "P196_PREFLIGHT_WHOLE","FIXED210_ACTUAL48","FIXED132_ACTUAL40","P196_PREFLIGHT_CLOSED"])
        self.assertEqual([x[0] for x in self.sink.events],["write","flush"]*4)
        self.assertTrue(all(x[1].count(b"\n")==1 for x in self.sink.events if x[0]=="write"))

    def test10_bad_identity_path_marker_and_header_refuse(self):
        calls=[lambda:self.m["emit_body"]("body.bin",b"body",identity(b"other")),
               lambda:self.m["emit_body"]("../body.bin",b"body",identity(b"body")),
               lambda:self.m["emit_record"]("UNSELECTED",{}),
               lambda:self.m["emit_record"]("P196_PREFLIGHT_CLOSED",{"x":"x"*32768})]
        for i,call in enumerate(calls):
            with self.subTest(index=i),self.assertRaises(ValueError):
                call()
        self.assertEqual(self.sink.getvalue(),b"")

    def test11_short_write_and_flush_failure_propagate_without_retry(self):
        class Short(Sink):
            def write(self,raw):
                self.events.append(("write",bytes(raw)))
                return len(raw)-1
        sink=Short()
        m=actual(sink)
        with self.assertRaisesRegex(ValueError,"complete bounded log write"):
            m["emit_record"]("P196_PREFLIGHT_CLOSED",{})
        self.assertEqual([x[0] for x in sink.events],["write"])
        class Broken(Sink):
            def flush(self):
                raise BrokenPipeError("closed downstream")
        sink=Broken()
        with self.assertRaises(BrokenPipeError):
            actual(sink)["emit_record"]("P196_PREFLIGHT_CLOSED",{})
        self.assertEqual(len(sink.events),1)

    def test12_complete_case_receipts_and_closure_fields_survive(self):
        for marker,value in (
            ("FIXED210_ACTUAL48",{"count":48,"case_ids":["case"+str(i) for i in range(48)],
                                 "native_acceptance":None}),
            ("FIXED132_ACTUAL40",{"count":40,"case_ids":["case"+str(i) for i in range(40)],
                                 "native_acceptance":None}),
            ("P196_PREFLIGHT_CLOSED",{"phases":12,"standalone_cases":88,
                                     "unfiltered_cases":1692,"main_publication":False})):
            self.m["emit_record"](marker,value)
        rows=records(self.sink.getvalue())
        self.assertEqual(rows[0][1]["case_ids"],["case"+str(i) for i in range(48)])
        self.assertEqual(rows[1][1]["case_ids"],["case"+str(i) for i in range(40)])
        self.assertEqual(rows[2][1]["unfiltered_cases"],1692)
        self.assertIs(rows[2][1]["main_publication"],False)

class Result(unittest.TextTestResult):
    def __init__(self,*args):
        super().__init__(*args)
        self.started_ids,self.passed_ids=[],[]
    def startTest(self,test):
        self.started_ids.append(test.id())
        super().startTest(test)
    def addSuccess(self,test):
        self.passed_ids.append(test.id())
        super().addSuccess(test)

def main():
    global COLLECTOR_RAW
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--collector",required=True,type=Path)
    parser.add_argument("--evidence",type=Path)
    args=parser.parse_args()
    path=args.collector.resolve(strict=True)
    before=path.lstat()
    if not stat.S_ISREG(before.st_mode) or before.st_nlink!=1 or before.st_size>1048576:
        raise ValueError("bounded exact collector input")
    COLLECTOR_RAW=path.read_bytes()
    after=path.lstat()
    if (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)!=(
            after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns):
        raise ValueError("collector changed during complete read")
    if identity(COLLECTOR_RAW)!=EXPECTED_COLLECTOR:
        raise ValueError("whole exact collector pin")
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(BoundedCollectorOutputTests)
    expected=[test.id() for test in suite]
    if len(expected)!=12 or len(set(expected))!=12:
        raise ValueError("exact twelve transport cases")
    result=unittest.TextTestRunner(verbosity=2,resultclass=Result,stream=sys.stderr).run(suite)
    passed=(result.wasSuccessful() and result.testsRun==12
            and result.started_ids==result.passed_ids==expected
            and not result.skipped and not result.expectedFailures and not result.unexpectedSuccesses)
    report={"schema":"p196.preflight.bounded-log-transport-tests.v1",
            "status":"PASS" if passed else "FAIL","collector":identity(COLLECTOR_RAW),
            "tests_expected":12,"tests_run":result.testsRun,"expected_ids":expected,
            "started_ids":result.started_ids,"passed_ids":result.passed_ids,
            "failures":[[test.id(),text] for test,text in result.failures],
            "errors":[[test.id(),text] for test,text in result.errors],
            "skipped":[[test.id(),reason] for test,reason in result.skipped],
            "expected_failures":[[test.id(),text] for test,text in result.expectedFailures],
            "unexpected_successes":[test.id() for test in result.unexpectedSuccesses],
            "native_acceptance":None,"original_endpoint_requests":0}
    raw=(json.dumps(report,sort_keys=True,separators=(",",":"))+"\n").encode("utf-8")
    if len(raw)>65536:
        raise ValueError("bounded complete test report")
    if args.evidence is not None:
        output=args.evidence
        if not output.is_absolute() or output.parent.resolve(strict=True)!=output.parent:
            raise ValueError("canonical external test report")
        fd=os.open(output,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
        with os.fdopen(fd,"wb") as handle:
            handle.write(raw)
        if output.read_bytes()!=raw:
            raise ValueError("complete report readback")
    print("P196_COLLECTOR_OUTPUT_TESTS "+raw.decode("utf-8").rstrip("\n"))
    raise SystemExit(0 if passed else 1)

if __name__=="__main__":
    main()
