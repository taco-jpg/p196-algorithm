#!/usr/bin/env python3
"""Execute exactly one unchanged Python fixture suite; no compiler or network entry."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import traceback
import unittest
sys.dont_write_bytecode = True

CONSUMPTION = Path("/workspace/scratch/5c8c105226cc/local_first_entry_consumption")
FRESH_RESTORE = Path("/workspace/scratch/5c8c105226cc/fresh_restore")
EVENTS = []

def identity(raw):
    return {"git_blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest()}

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def json_file(path):
    return json.loads(Path(path).read_bytes())

def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True)+"\n", encoding="utf-8")

def resolved(path):
    if isinstance(path, int):
        return None
    return Path(os.fsdecode(path)).resolve()

def below(path, root):
    return path == root or root in path.parents

def reject(event, detail):
    EVENTS.append({"event":event, "detail":detail})
    raise RuntimeError("Fixture-only boundary rejected "+event)

def install_boundary(protected):
    def audit(event, args):
        if event == "subprocess.Popen" or event == "os.system" or event.startswith("os.exec") or event.startswith("os.spawn") or event.startswith("os.posix_spawn") or event == "pty.spawn":
            reject(event, "Child processes are forbidden inside the fixture worker")
        if event.startswith("socket.") and event not in ("socket.__new__",):
            reject(event, "Network use is forbidden inside the fixture worker")
        if event == "open":
            path, mode, flags = args
            destination = resolved(path)
            writing = bool(flags & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND))
            if destination is not None and writing and (destination in protected or below(destination, CONSUMPTION) or below(destination, FRESH_RESTORE)):
                reject(event, "Write to immutable input or real source-entry/cache path")
        if event in ("os.remove","os.rmdir","os.rename","os.replace","os.chmod","os.mkdir","os.link","os.symlink"):
            for value in args[:2] if event in ("os.rename","os.replace","os.link","os.symlink") else args[:1]:
                destination = resolved(value)
                if destination is not None and (destination in protected or below(destination, CONSUMPTION) or below(destination, FRESH_RESTORE)):
                    reject(event, "Mutation of immutable input or real source-entry/cache path")
    sys.addaudithook(audit)

def test_ids(suite):
    out=[]
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            out.extend(test_ids(item))
        else:
            out.append(item.id())
    return out

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--plan", required=True)
    parser.add_argument("--suite", choices=("fixtures16","regressions17"), required=True)
    parser.add_argument("--report", required=True)
    args=parser.parse_args()
    plan=json_file(args.plan)
    need(plan["schema"]=="P196_ROOT972_FIXTURE33_EXACT_INPUT_PLAN_V1", "Wrong input plan")
    selected=[x for x in plan["tests"] if x["id"]==args.suite]
    need(len(selected)==1, "Wrong exact suite")
    selected=selected[0]
    protected={}
    for row in plan["files"]:
        path=Path(plan["roots"][row["root"]])/row["path"]
        need(path.is_file() and not path.is_symlink(), "Missing regular fixture input")
        need(identity(path.read_bytes())==row["pin"], "Fixture input identity mismatch")
        protected[path.resolve()]=row["pin"]
    need(not CONSUMPTION.exists() and not FRESH_RESTORE.exists(), "Unexpected real cache or consumption state")
    install_boundary(protected)
    source=Path(plan["roots"][selected["root"]])/selected["path"]
    need(identity(source.read_bytes())==selected["pin"], "Test source differs")
    sys.path.insert(0,str(source.parent))
    spec=importlib.util.spec_from_file_location("unchanged_"+args.suite,source)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    suite=unittest.defaultTestLoader.loadTestsFromModule(module)
    names=test_ids(suite)
    need(len(names)==selected["expected_tests"]==suite.countTestCases(), "Changed test count")
    result=unittest.TextTestRunner(stream=sys.stdout,verbosity=2).run(suite)
    integrity=[]
    for path,expected in protected.items():
        if not path.is_file() or path.is_symlink() or identity(path.read_bytes())!=expected:
            integrity.append(str(path))
    complete=(result.testsRun==selected["expected_tests"] and result.wasSuccessful()
              and not result.skipped and not result.expectedFailures and not result.unexpectedSuccesses
              and not integrity and not EVENTS and not CONSUMPTION.exists() and not FRESH_RESTORE.exists())
    report={"schema":"P196_ROOT972_FIXTURE_SUITE_RECEIPT_V1",
            "status":"PASS_FIXTURES_ONLY" if complete else "FAILED_FIXTURES_ONLY",
            "suite":args.suite,"test_source":selected["pin"],"tests":names,
            "tests_run":result.testsRun,"expected_tests":selected["expected_tests"],
            "failures":[{"test":test.id(),"traceback":trace} for test,trace in result.failures],
            "errors":[{"test":test.id(),"traceback":trace} for test,trace in result.errors],
            "skipped":[{"test":test.id(),"reason":reason} for test,reason in result.skipped],
            "expected_failures":len(result.expectedFailures),"unexpected_successes":len(result.unexpectedSuccesses),
            "boundary_rejections":EVENTS,"input_integrity_errors":integrity,
            "real_consumption_exists":CONSUMPTION.exists(),"real_fresh_restore_exists":FRESH_RESTORE.exists(),
            "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,
            "ready_created":False,"canonical_pool_admission":False,
            "qualification":"Python fixture result only; synthetic finalizer success is not actual native verification."}
    write_json(args.report,report)
    return 0 if complete else 1

if __name__=="__main__":
    try:
        sys.exit(main())
    except BaseException as error:
        if isinstance(error,SystemExit):
            raise
        args=sys.argv
        if "--report" in args:
            write_json(args[args.index("--report")+1],{"schema":"P196_ROOT972_FIXTURE_SUITE_RECEIPT_V1",
                "status":"FAILED_FIXTURE_PREPARATION","error":type(error).__name__+": "+str(error),
                "traceback":traceback.format_exc(),"boundary_rejections":EVENTS,
                "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,
                "ready_created":False,"canonical_pool_admission":False})
        raise
