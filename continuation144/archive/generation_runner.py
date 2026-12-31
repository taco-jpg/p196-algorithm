#!/usr/bin/env python3
"""Hosted, source-only generation on one immutable candidate; no Lean invocation."""
import argparse
import collections
import datetime as dt
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import stat
import sys
import tarfile
import time
import unittest

SCHEMA = "p196.hosted-generation.v1"
DRIVER_PIN = {"git_blob":"cce6969b18d8f4926751d9afee9deb9bb56573f1","bytes":51755,
              "sha256":"e8c62a91f2fbb27c6c932895de57dee43a21797e79523d173dbca0323ada2a28"}
RECIPE_PIN = {"git_blob":"bdd09d36dd05585f523b9d937e8e08e47bb07dc8","bytes":5012,
              "sha256":"9856d6ba5db668a1508f1509b5c17b03fa78d46758d71a339b511326b30d4b81"}
LIMITS = {"cpu_seconds":1200,"wall_seconds":1200,"address_space_bytes":8589934592,
          "stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":67108864,
          "object_bytes":536870912,"cleanup_seconds":5,"max_descendants":128,
          "max_tracked_processes":1024,"max_proc_entries":65536}
AGGREGATE_SECONDS = 6600
MAX_PATHS = 100000
MAX_SOURCE_FILE = 2147483648
MAX_SOURCE_TOTAL = 68719476736
MAX_INVENTORY = 67108864
MAX_OUTPUT_FILE = 536870912
MAX_OUTPUT_TOTAL = 2147483648
MAX_OUTPUT_FILES = 256
MAX_TESTS = 100000
MAX_TEST_REPORT = 33554432
GENERATED = (
 "docs/catalog/files.csv","docs/catalog/sources.json","docs/catalog/projects.json",
 "docs/catalog/archives.csv.gz","docs/catalog/duplicates.json","docs/catalog/summary.json",
 "docs/catalog/audits.json","docs/catalog/endpoints.csv","docs/RESEARCH_INDEX.md",
 "docs/DRAFT_INDEX.md","docs/FORMALIZATION_BACKLOG.md","docs/FILE_INDEX.md",
 "docs/ARCHIVE_CONTENTS.md","docs/COMPUTATION_INDEX.md",
 "docs/audit/reference_audit.json","docs/audit/external_links.tsv",
 "docs/audit/checkpoint_inventory.tsv","docs/audit/checkpoint_audit.json",
 "docs/audit/frozen_source_map.tsv")
OBSOLETE = ("docs/catalog/archives.csv",)
NOFOLLOW = getattr(os, "O_NOFOLLOW", 0)
CLOEXEC = getattr(os, "O_CLOEXEC", 0)

class Refusal(Exception):
    pass

def need(value, code):
    if not value:
        raise Refusal(code)

def encoded(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, allow_nan=False,
                       separators=(",", ":")) + "\n").encode("ascii")

def parsed(raw):
    def pairs(rows):
        out = {}
        for key, value in rows:
            need(key not in out, "DUPLICATE_JSON")
            out[key] = value
        return out
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda _: (_ for _ in ()).throw(Refusal("NONFINITE_JSON")))

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def relative(name):
    need(isinstance(name,str) and name and "\\" not in name
         and not any(ord(c)<32 or ord(c)==127 for c in name), "UNSAFE_PATH")
    p = PurePosixPath(name)
    need(not p.is_absolute() and p.as_posix()==name
         and all(x not in ("",".","..") and x.casefold()!=".git" for x in name.split("/")),
         "UNSAFE_PATH")
    return name

def regular_read(path, cap):
    fd = os.open(path, os.O_RDONLY|NOFOLLOW|os.O_NONBLOCK|CLOEXEC)
    try:
        st = os.fstat(fd)
        need(stat.S_ISREG(st.st_mode) and st.st_uid==os.getuid() and st.st_nlink==1
             and st.st_size<=cap, "READ_FILE")
        data, size = [], 0
        while True:
            block = os.read(fd, min(1048576, cap+1-size))
            if not block:
                break
            size += len(block)
            need(size<=cap,"READ_CAP")
            data.append(block)
        end = os.fstat(fd)
        need((st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns)==
             (end.st_dev,end.st_ino,end.st_size,end.st_mtime_ns,end.st_ctime_ns)
             and size==st.st_size,"READ_CHANGED")
        return b"".join(data)
    finally:
        os.close(fd)

def write_new(path, raw, cap=MAX_OUTPUT_FILE):
    need(len(raw)<=cap,"WRITE_CAP")
    path.parent.mkdir(parents=True,exist_ok=True)
    fd = os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|NOFOLLOW|CLOEXEC,0o600)
    try:
        view=memoryview(raw)
        while view:
            n=os.write(fd,view);need(n>0,"SHORT_WRITE");view=view[n:]
        os.fsync(fd)
    finally:
        os.close(fd)

def checkpoint(path, value, cap=MAX_TEST_REPORT):
    raw=encoded(value);need(len(raw)<=cap,"CHECKPOINT_CAP")
    tmp=path.with_name(path.name+".next")
    write_new(tmp,raw,cap)
    os.replace(tmp,path)

def stamp():
    return dt.datetime.now(dt.timezone.utc).isoformat().replace("+00:00","Z")

def load_driver(path):
    raw=regular_read(path,DRIVER_PIN["bytes"])
    need(pin(raw)==DRIVER_PIN,"DRIVER_PIN")
    spec=importlib.util.spec_from_file_location("p196_owned_process_custody",path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def alarm(_signum,_frame):
    raise Refusal("AGGREGATE_DEADLINE")

def clean_environment(repo, output):
    keep=("PATH","HOME","LANG","LC_ALL","TZ","TMPDIR","SYSTEMROOT","CI","GITHUB_ACTIONS")
    env={k:os.environ[k] for k in keep if k in os.environ}
    env.update({"PYTHONDONTWRITEBYTECODE":"1",
                "PYTHONNOUSERSITE":"1","GIT_TERMINAL_PROMPT":"0","GIT_CONFIG_NOSYSTEM":"1",
                "GIT_CONFIG_GLOBAL":"/dev/null","GIT_NO_REPLACE_OBJECTS":"1",
                "GIT_OPTIONAL_LOCKS":"0","P196_GENERATION_REPOSITORY":str(repo)})
    return env

def source_file(repo, name, mode, deadline):
    relative(name)
    need(time.monotonic()<deadline,"INVENTORY_DEADLINE")
    parts=name.split("/");base=repo
    for part in parts[:-1]:
        base=base/part
        st=base.lstat()
        need(stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode),"SOURCE_PARENT")
    path=repo/name
    if mode=="120000":
        st=path.lstat();need(stat.S_ISLNK(st.st_mode),"SYMLINK_MODE")
        raw=os.fsencode(os.readlink(path))
        need(len(raw)<=65536,"SYMLINK_TARGET_CAP")
        end=path.lstat()
        need((st.st_dev,st.st_ino,st.st_mtime_ns,st.st_ctime_ns)==
             (end.st_dev,end.st_ino,end.st_mtime_ns,end.st_ctime_ns),"SYMLINK_CHANGED")
        return {"path":name,"mode":mode,"kind":"symlink-target-bytes",**pin(raw)}
    need(mode in ("100644","100755"),"UNSUPPORTED_TRACKED_MODE")
    fd=os.open(path,os.O_RDONLY|NOFOLLOW|os.O_NONBLOCK|CLOEXEC)
    try:
        st=os.fstat(fd)
        need(stat.S_ISREG(st.st_mode) and st.st_uid==os.getuid() and st.st_nlink==1
             and st.st_size<=MAX_SOURCE_FILE
             and bool(st.st_mode&0o111)==(mode=="100755"),"SOURCE_FILE")
        sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(st.st_size).encode("ascii")+b"\0")
        size=0
        while True:
            need(time.monotonic()<deadline,"INVENTORY_DEADLINE")
            block=os.read(fd,1048576)
            if not block:break
            size+=len(block);need(size<=st.st_size,"SOURCE_GROWTH")
            sha.update(block);git.update(block)
        end=os.fstat(fd)
        need(size==st.st_size and
             (st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns)==
             (end.st_dev,end.st_ino,end.st_size,end.st_mtime_ns,end.st_ctime_ns),
             "SOURCE_CHANGED_DURING_HASH")
        return {"path":name,"mode":mode,"kind":"regular","bytes":size,
                "sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
    finally:os.close(fd)

def index_records(raw):
    need(raw.endswith(b"\0") or not raw,"INDEX_TERMINATOR")
    rows=[];seen=set()
    for item in raw.split(b"\0"):
        if not item:continue
        metadata,path=item.split(b"\t",1)
        mode,blob,stage=metadata.decode("ascii").split(" ")
        name=path.decode("utf-8","strict");relative(name)
        need(stage=="0" and re.fullmatch("[0-9a-f]{40}",blob) and name not in seen,
             "INDEX_ENTRY")
        seen.add(name);rows.append({"path":name,"mode":mode,"index_git_blob":blob})
        need(len(rows)<=MAX_PATHS,"INDEX_PATH_CAP")
    return sorted(rows,key=lambda r:r["path"])

def inventory(repo, entries, target, deadline, require_index_match):
    records=[];total=0;size=0
    fd=os.open(target,os.O_WRONLY|os.O_CREAT|os.O_EXCL|NOFOLLOW|CLOEXEC,0o600)
    try:
        for entry in entries:
            row=source_file(repo,entry["path"],entry["mode"],deadline)
            row["index_git_blob"]=entry["index_git_blob"]
            row["matches_index"]=row["git_blob"]==entry["index_git_blob"]
            if require_index_match:need(row["matches_index"],"WORKTREE_INDEX_MISMATCH")
            total+=row["bytes"];need(total<=MAX_SOURCE_TOTAL,"SOURCE_TOTAL_CAP")
            raw=encoded(row);size+=len(raw);need(size<=MAX_INVENTORY,"INVENTORY_CAP")
            view=memoryview(raw)
            while view:
                n=os.write(fd,view);need(n>0,"INVENTORY_SHORT_WRITE");view=view[n:]
            records.append(row)
        os.fsync(fd)
    finally:os.close(fd)
    return records,{"files":len(records),"source_bytes":total,"inventory_bytes":size,
                    "complete":True,"index_match_required":require_index_match}

def copy_body(source, target, expected=None, budget=None):
    raw=regular_read(source,MAX_OUTPUT_FILE)
    if expected is not None:need(pin(raw)==expected,"COPY_IDENTITY")
    if budget is not None:
        budget["bytes"]+=len(raw);budget["files"]+=1
        need(budget["bytes"]<=MAX_OUTPUT_TOTAL and budget["files"]<=MAX_OUTPUT_FILES,
             "BODY_EXPORT_CAP")
    write_new(target,raw)
    need(pin(regular_read(target,len(raw)))==pin(raw),"COPY_READBACK")
    return pin(raw)

def flatten_suite(suite):
    tests=[]
    def visit(item):
        if isinstance(item,unittest.TestSuite):
            for child in item:visit(child)
        else:
            need(isinstance(item,unittest.TestCase),"UNKNOWN_TEST_OBJECT")
            tests.append(item);need(len(tests)<=MAX_TESTS,"TEST_COUNT_CAP")
    visit(suite)
    return tests

def run_unittests(repo, out):
    out.mkdir(mode=0o700,exist_ok=False)
    prior_sys_path=list(sys.path)
    sys.path.insert(0,str(repo.resolve(strict=True)))
    loader=unittest.TestLoader()
    suite=loader.discover(str(repo/"tools"),pattern="test_*.py")
    tests=flatten_suite(suite)
    collection=[{"index":i,"id":test.id(),"class":type(test).__module__+"."+type(test).__qualname__}
                for i,test in enumerate(tests)]
    write_new(out/"collection.json",encoded({"schema":SCHEMA+".collection",
                "complete":True,"tests":collection,"loader_errors":list(loader.errors)}),MAX_TEST_REPORT)
    queues=collections.defaultdict(collections.deque)
    for i,t in enumerate(tests):queues[id(t)].append(i)
    observations=[];fixture_observations=[];active={};started=[]
    class RecordedResult(unittest.TextTestResult):
        def startTest(self,test):
            need(queues[id(test)],"UNDECLARED_RUNTIME_TEST")
            index=queues[id(test)].popleft();active[id(test)]=index;started.append(index)
            super().startTest(test)
        def record(self,test,outcome,detail=None):
            if id(test) not in active:
                need(isinstance(test,unittest.suite._ErrorHolder),"OUTCOME_WITHOUT_START")
                fixture_observations.append({"id":test.id(),"outcome":outcome,"detail":detail})
                return
            observations.append({"index":active[id(test)],"id":test.id(),
                                 "outcome":outcome,"detail":detail})
        def addSuccess(self,test):
            super().addSuccess(test);self.record(test,"success")
        def addError(self,test,err):
            super().addError(test,err);self.record(test,"error",self._exc_info_to_string(err,test))
        def addFailure(self,test,err):
            super().addFailure(test,err);self.record(test,"failure",self._exc_info_to_string(err,test))
        def addSkip(self,test,reason):
            super().addSkip(test,reason);self.record(test,"skipped",reason)
        def addExpectedFailure(self,test,err):
            super().addExpectedFailure(test,err)
            self.record(test,"expected_failure",self._exc_info_to_string(err,test))
        def addUnexpectedSuccess(self,test):
            super().addUnexpectedSuccess(test);self.record(test,"unexpected_success")
        def addSubTest(self,test,subtest,err):
            super().addSubTest(test,subtest,err)
            self.record(test,"subtest_success" if err is None else "subtest_failure",
                        {"id":subtest.id(),"traceback":None if err is None else self._exc_info_to_string(err,test)})
        def stopTest(self,test):
            super().stopTest(test)
            checkpoint(out/"progress.json",{"schema":SCHEMA+".test-progress",
                "started_indices":started,"observations":observations,
                "tests_run":self.testsRun,"complete":False})
            active.pop(id(test),None)
    result=unittest.TextTestRunner(verbosity=2,resultclass=RecordedResult).run(suite)
    missing=sorted(set(range(len(tests)))-set(started))
    receipt={"schema":SCHEMA+".test-result","collection_count":len(tests),
             "tests_run":result.testsRun,"started_indices":started,"unattempted_indices":missing,
             "observations":observations,"fixture_observations":fixture_observations,
             "runner_returned":True,"failures":len(result.failures),"errors":len(result.errors),
             "skipped":len(result.skipped),"expected_failures":len(result.expectedFailures),
             "unexpected_successes":len(result.unexpectedSuccesses),
             "was_successful":result.wasSuccessful(),
             "complete":not missing and not active and len(started)==len(tests),
             "all_tests_passed_without_skips":result.wasSuccessful() and not fixture_observations and not result.skipped
                    and not result.expectedFailures and not missing,
             "native_verification":None}
    write_new(out/"result.json",encoded(receipt),MAX_TEST_REPORT)
    sys.path[:]=prior_sys_path
    return 0 if receipt["complete"] and result.wasSuccessful() else 1

def validate_selection(selection):
    need(isinstance(selection,dict) and selection.get("schema")==SCHEMA+".selection"
         and selection.get("enabled") is True,"INERT_SELECTION")
    c=selection.get("candidate")
    need(isinstance(c,dict) and set(c)=={"commit","tree","expected_tracked_files"}
         and all(isinstance(c[k],str) and re.fullmatch("[0-9a-f]{40}",c[k])
                 and c[k]!="0"*40 for k in ("commit","tree"))
         and isinstance(c["expected_tracked_files"],int)
         and 0<c["expected_tracked_files"]<=MAX_PATHS,"CANDIDATE")
    need(selection.get("recipe")==RECIPE_PIN and selection.get("supervisor")==DRIVER_PIN
         and selection.get("limits")==LIMITS
         and selection.get("aggregate_seconds")==AGGREGATE_SECONDS
         and selection.get("native_commands")==0 and selection.get("remote_ref_writes")==0
         and selection.get("original_artifact_requests")==0,"SCOPE")
    need(set(selection.get("files",{}))=={"generation_runner.py","test_generation_runner.py",
         "outercatalog_driver.py","generation-recipe.json"},"BUNDLE_DOMAIN")
    return c

def bundle_check(bundle, selection):
    for name,identity in selection["files"].items():
        need(pin(regular_read(bundle/name,1048576))==identity,"BUNDLE_IDENTITY_"+name)

def run_generation(args):
    selection_raw=regular_read(Path(args.selection),262144)
    need(hashlib.sha256(selection_raw).hexdigest()==args.selection_sha256,"SELECTION_SHA")
    selection=parsed(selection_raw);candidate=validate_selection(selection)
    bundle=Path(args.bundle).resolve(strict=True);repo=Path(args.repo).resolve(strict=True)
    out=Path(args.out).absolute();private=Path(args.private).absolute()
    need(bundle!=repo and bundle not in repo.parents and repo not in bundle.parents,
         "REPOSITORY_BUNDLE_SEPARATION")
    need(out!=repo and repo not in out.parents and out not in repo.parents
         and private!=repo and repo not in private.parents and private not in repo.parents,
         "EVIDENCE_OUTSIDE_REPOSITORY")
    bundle_check(bundle,selection)
    recipe_raw=regular_read(bundle/"generation-recipe.json",RECIPE_PIN["bytes"])
    need(pin(recipe_raw)==RECIPE_PIN,"RECIPE_IDENTITY")
    recipe=parsed(recipe_raw)
    out.mkdir(mode=0o700,exist_ok=False);(out/"phases").mkdir(mode=0o700)
    private.mkdir(mode=0o700,exist_ok=False)
    driver=load_driver(bundle/"outercatalog_driver.py");driver.enable_subreaper()
    cpu=min(os.sched_getaffinity(0));env=clean_environment(repo,out)
    deadline=time.monotonic()+AGGREGATE_SECONDS
    state={"schema":SCHEMA+".run","candidate":candidate,"selection":pin(selection_raw),
           "started_at":stamp(),"status":"RUNNING","phases":[],"commands":[],
           "failures":[],"native_commands":0,"native_acceptance":None,
           "remote_ref_writes":0,"original_artifact_requests":0,
           "supervisor_field_qualification":
             "native_process_started in the reused phase receipt records a Python or Git process, never native proof verification.",
           "before_inventory":None,"after_inventory":None,"checked_tree":None,
           "python_tests":None,"generated":[],"changed_paths":[],
           "complete_exception_bodies":True,"bundle_after":None}
    budget={"files":0,"bytes":0};processes=0;stop=False;before=[];after=[]
    progress=out/"run-progress.json"
    old_handler=signal.getsignal(signal.SIGALRM)
    old_timer=signal.getitimer(signal.ITIMER_REAL)
    old_deadline=time.monotonic()+old_timer[0] if old_timer[0] else None
    signal.signal(signal.SIGALRM,alarm);signal.setitimer(signal.ITIMER_REAL,AGGREGATE_SECONDS)
    def save():
        checkpoint(progress,state)
    def run(label,argv,custom_env=None,wall=None):
        nonlocal processes,stop
        need(not stop and time.monotonic()<deadline,"NO_REMAINING_EXECUTION")
        need(processes<64,"PROCESS_COUNT_CAP");processes+=1
        lim=dict(LIMITS)
        if wall is not None:lim["wall_seconds"]=wall
        save()
        rec=driver.run_process("%02d-%s"%(processes,label),argv,repo,
             env if custom_env is None else custom_env,out/"phases",lim,cpu,deadline)
        rec["scope"]="source-only-python-or-git"
        state["phases"].append(rec)
        if rec["status"]!="PASS":state["failures"].append({"stage":label,"reason":rec["failure"],
                                                        "exit_code":rec["exit_code"]})
        if not rec["cleanup"]["complete"] or not rec["stream_complete"] or rec.get("overflow"):
            stop=True
        save()
        return rec
    git=shutil.which("git");need(git is not None,"GIT_MISSING")
    python=str(Path(sys.executable).resolve(strict=True))
    def git_read(label,argv,custom_env=None):
        rec=run(label,[git]+argv,custom_env)
        need(rec["status"]=="PASS","GIT_PHASE_"+label)
        return regular_read(Path(rec["streams"]["stdout"]["path"]),LIMITS["stream_bytes_combined"])
    def generated_snapshot(label,records):
        mapping={x["path"]:x for x in records};rows=[]
        for name in GENERATED+OBSOLETE:
            row=mapping.get(name)
            if row is None:
                rows.append({"path":name,"present":False});continue
            need(row["mode"] in ("100644","100755"),"GENERATED_NOT_REGULAR")
            identity={k:row[k] for k in ("bytes","sha256","git_blob")}
            copied=copy_body(repo/name,out/label/name,identity,budget)
            rows.append({"path":name,"present":True,"identity":copied,"body_path":label+"/"+name})
        return rows
    try:
        need(git_read("head",["rev-parse","HEAD"]).decode("ascii").strip()==candidate["commit"],
             "CANDIDATE_HEAD")
        need(git_read("tree",["rev-parse","HEAD^{tree}"]).decode("ascii").strip()==candidate["tree"],
             "CANDIDATE_TREE")
        need(git_read("clean",["status","--porcelain=v1","-z","--untracked-files=all"])==b"",
             "DIRTY_INITIAL_CHECKOUT")
        entries=index_records(git_read("index-before",["ls-files","--stage","-z"]))
        need(len(entries)==candidate["expected_tracked_files"],"TRACKED_COUNT")
        before,state["before_inventory"]=inventory(repo,entries,out/"tracked-before.jsonl",deadline,True)
        state["generated_before"]=generated_snapshot("generated-before",before);save()
        for command in recipe["commands"]:
            item={"stage":command["stage"],"requested_argv":command["argv"],
                  "status":"UNATTEMPTED","phase":None}
            state["commands"].append(item)
            if stop or time.monotonic()>=deadline:
                state["failures"].append({"stage":command["stage"],"reason":"UNATTEMPTED_AFTER_BOUND"})
                continue
            argv=list(command["argv"]);need(argv[0]=="python3" and argv[1]=="-B","RECIPE_COMMAND")
            if command["stage"]=="python-tests":
                need(argv==["python3","-B","-m","unittest","discover","-s","tools","-p","test_*.py","-v"],
                     "UNITTEST_RECIPE")
                argv=[python,"-I","-B",str(bundle/"generation_runner.py"),"--mode","tests",
                      "--repo",str(repo),"--out",str(out/"python-tests")]
                item["adapter_qualification"]="Same standard unittest discover and TextTestRunner, with complete collection and per-case custody."
            else:
                need(argv[2].startswith("tools/") and argv[2].endswith(".py"),"RECIPE_SCRIPT")
                relative(argv[2]);argv[0]=python
                argv=[x.replace("<external-evidence>",str(out)) for x in argv]
            rec=run(command["stage"],argv)
            item.update(status=rec["status"],phase=rec["label"],exit_code=rec["exit_code"],
                        actual_argv=argv)
            if command["stage"]=="python-tests":
                path=out/"python-tests"/"result.json"
                if path.exists():
                    raw=regular_read(path,MAX_TEST_REPORT);test_result=parsed(raw)
                    state["python_tests"]={"identity":pin(raw),"collection_count":test_result["collection_count"],
                         "tests_run":test_result["tests_run"],"complete":test_result["complete"],
                         "was_successful":test_result["was_successful"],
                         "all_tests_passed_without_skips":test_result["all_tests_passed_without_skips"],
                         "failures":test_result["failures"],"errors":test_result["errors"],
                         "skipped":test_result["skipped"],"expected_failures":test_result["expected_failures"],
                         "unexpected_successes":test_result["unexpected_successes"]}
                    if not test_result["complete"] or not test_result["was_successful"]:
                        state["failures"].append({"stage":"python-tests","reason":"TEST_LEDGER_NOT_PASS"})
            save()
        need(not stop and time.monotonic()<deadline,"AFTER_INVENTORY_UNAVAILABLE")
        index_env=dict(env);index_env["GIT_INDEX_FILE"]=str(private/"after.index")
        git_read("private-index",["read-tree",candidate["commit"]],index_env)
        git_read("stage-generated",["add","-A","--","."],index_env)
        checked_tree=git_read("write-tree",["write-tree"],index_env).decode("ascii").strip()
        need(re.fullmatch("[0-9a-f]{40}",checked_tree),"CHECKED_TREE")
        entries=index_records(git_read("index-after",["ls-files","--stage","-z"],index_env))
        after,state["after_inventory"]=inventory(repo,entries,out/"tracked-after.jsonl",deadline,True)
        state["checked_tree"]=checked_tree
        state["generated_after"]=generated_snapshot("generated-after",after)
        old={r["path"]:r for r in before};new={r["path"]:r for r in after}
        for name in sorted(set(old)|set(new)):
            b=old.get(name);a=new.get(name)
            if b is not None and a is not None and b["mode"]==a["mode"] and b["git_blob"]==a["git_blob"]:
                continue
            allowed=name in GENERATED or (name in OBSOLETE and a is None)
            change={"path":name,"kind":"ADD" if b is None else "DELETE" if a is None else "MODIFY",
                    "before":b,"after":a,"declared_generated_path":allowed}
            if not allowed:
                state["failures"].append({"stage":"after-inventory","reason":"UNEXPECTED_CHANGED_PATH","path":name})
                if a is not None and a["kind"]=="regular":
                    change["after_body"]=copy_body(repo/name,out/"unexpected-after"/name,
                                                  {k:a[k] for k in ("bytes","sha256","git_blob")},budget)
                if b is not None:
                    if processes>=63:
                        change["before_body_unavailable"]="PROCESS_COUNT_CAP"
                        state["complete_exception_bodies"]=False
                    else:
                        body=git_read("unexpected-before",["cat-file","blob",b["git_blob"]])
                        if pin(body)!={k:b[k] for k in ("bytes","sha256","git_blob")}:
                            state["complete_exception_bodies"]=False
                            change["before_body_unavailable"]="PIN_MISMATCH"
                        else:
                            write_new(out/"unexpected-before"/name,body)
                            change["before_body"]=pin(body)
            state["changed_paths"].append(change)
        write_new(out/"changed-paths.json",encoded(state["changed_paths"]),MAX_TEST_REPORT)
        write_new(out/"generated-inventory.json",encoded({"before":state["generated_before"],
                                                         "after":state["generated_after"]}),MAX_TEST_REPORT)
        bundle_check(bundle,selection);state["bundle_after"]="EXACT"
        need(git_read("head-after",["rev-parse","HEAD"]).decode("ascii").strip()==candidate["commit"],
             "HEAD_CHANGED")
        state["status"]="PASS" if not state["failures"] and len(state["commands"])==13 else "FAILED"
    except BaseException as exc:
        state["failures"].append({"stage":"host","reason":str(exc) if isinstance(exc,Refusal)
                                 else "HOST_"+type(exc).__name__.upper()})
        state["status"]="INCOMPLETE"
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        if driver.ACTIVE is not None:
            proc,tracking,seconds=driver.ACTIVE
            try:
                state["emergency_cleanup"]=tracking.cleanup(proc,seconds,kill=True)
            except BaseException:
                state["emergency_cleanup"]={"complete":False,"reason":"CLEANUP_EXCEPTION"}
            driver.ACTIVE=None
            state["status"]="INCOMPLETE"
        signal.signal(signal.SIGALRM,old_handler)
        if old_deadline is not None:
            signal.setitimer(signal.ITIMER_REAL,max(0.001,old_deadline-time.monotonic()))
        state["finished_at"]=stamp();state["process_count"]=processes
        state["remaining_seconds"]=max(0,deadline-time.monotonic())
        checkpoint(out/"result.json",state)
    print(json.dumps({"schema":SCHEMA+".terminal","status":state["status"],
          "result":pin(regular_read(out/"result.json",MAX_TEST_REPORT)),
          "native_commands":0},separators=(",",":")))
    return 0 if state["status"]=="PASS" else 1

def file_identity(path, cap):
    fd=os.open(path,os.O_RDONLY|NOFOLLOW|os.O_NONBLOCK|CLOEXEC)
    try:
        st=os.fstat(fd)
        need(stat.S_ISREG(st.st_mode) and st.st_uid==os.getuid() and st.st_nlink==1
             and st.st_size<=cap,"EVIDENCE_FILE")
        sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(st.st_size).encode("ascii")+b"\0")
        total=0
        while True:
            block=os.read(fd,1048576)
            if not block:break
            total+=len(block);need(total<=st.st_size,"EVIDENCE_GROWTH")
            sha.update(block);git.update(block)
        end=os.fstat(fd)
        key=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
        need(total==st.st_size and key(st)==key(end),"EVIDENCE_CHANGED")
        return {"bytes":total,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()},key(st)
    finally:os.close(fd)

def output_inventory(root):
    records=[];directories=0;total=0
    need(root.is_absolute() and root.resolve(strict=True)==root,"OUTPUT_ROOT")
    for directory,dirs,files in os.walk(root,topdown=True,followlinks=False):
        directories+=1;need(directories<=1024,"OUTPUT_DIRECTORY_CAP")
        st=Path(directory).lstat()
        need(stat.S_ISDIR(st.st_mode) and st.st_uid==os.getuid() and not stat.S_ISLNK(st.st_mode),
             "OUTPUT_DIRECTORY")
        dirs.sort();files.sort()
        for child in dirs:
            st=(Path(directory)/child).lstat()
            need(stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode),"OUTPUT_CHILD_DIRECTORY")
        for name in files:
            path=Path(directory)/name;rel=path.relative_to(root).as_posix();relative(rel)
            identity,observed=file_identity(path,MAX_OUTPUT_FILE)
            total+=identity["bytes"]
            need(total<=MAX_OUTPUT_TOTAL and len(records)<MAX_OUTPUT_FILES,"OUTPUT_DOMAIN_CAP")
            records.append({"path":rel,"identity":identity,"observed":observed})
    return records,total

class CheckedReader:
    def __init__(self,path,identity,observed):
        self.fd=os.open(path,os.O_RDONLY|NOFOLLOW|os.O_NONBLOCK|CLOEXEC)
        st=os.fstat(self.fd)
        need((st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns)==tuple(observed),
             "ARCHIVE_BEFORE_CHANGED")
        self.identity=identity;self.count=0;self.sha=hashlib.sha256()
        self.git=hashlib.sha1(b"blob "+str(st.st_size).encode("ascii")+b"\0")
        self.observed=observed
    def read(self,size=-1):
        need(0<=size<=1048576,"ARCHIVE_READ_SIZE")
        raw=os.read(self.fd,size);self.count+=len(raw)
        self.sha.update(raw);self.git.update(raw)
        return raw
    def close(self):
        try:
            st=os.fstat(self.fd)
            need((st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns)==tuple(self.observed)
                 and {"bytes":self.count,"sha256":self.sha.hexdigest(),
                      "git_blob":self.git.hexdigest()}==self.identity,"ARCHIVE_MEMBER_CHANGED")
        finally:os.close(self.fd)

def seal_output(root, destination, context, phase_outcome):
    import gzip
    root=Path(root).absolute();destination=Path(destination).absolute()
    need(destination!=root and root not in destination.parents,"SEAL_SEPARATE_PATH")
    destination.mkdir(mode=0o700,exist_ok=False)
    records,total=output_inventory(root)
    result_path=root/"generation"/"result.json"
    result=parsed(regular_read(result_path,MAX_TEST_REPORT)) if result_path.exists() else None
    status=result.get("status") if isinstance(result,dict) else "NO_RESULT"
    if result is not None:
        need(result.get("schema")==SCHEMA+".run" and result.get("candidate")==context["candidate"]
             and result.get("selection")==context["selection"] and result.get("native_commands")==0,
             "RESULT_CONTEXT_JOIN")
        if status=="PASS":
            need(result.get("bundle_after")=="EXACT" and len(result.get("commands",[]))==13
                 and all(c.get("status")=="PASS" for c in result["commands"])
                 and result.get("before_inventory",{}).get("complete") is True
                 and result.get("after_inventory",{}).get("complete") is True
                 and result.get("python_tests",{}).get("complete") is True
                 and result["python_tests"].get("was_successful") is True
                 and re.fullmatch("[0-9a-f]{40}",result.get("checked_tree","")),
                 "SUCCESS_COVERAGE")
    need(phase_outcome in ("success","failure","skipped","cancelled"),"PHASE_OUTCOME")
    if phase_outcome=="success":need(status=="PASS","SUCCESS_WITHOUT_RESULT")
    paths={r["path"] for r in records}
    identities={r["path"]:r["identity"] for r in records}
    for row in records:
        if row["path"].endswith(".started.json"):
            need(row["path"][:-13]+".result.json" in paths,"MISSING_PROCESS_RECEIPT")
        if row["path"].endswith(".result.json") and ("/phases/" in row["path"] or row["path"].startswith("owned-cases/")):
            receipt=parsed(regular_read(root/row["path"],MAX_TEST_REPORT))
            need(isinstance(receipt.get("cleanup"),dict) and receipt["cleanup"].get("complete") is True,
                 "PUBLICATION_WITH_LINGERING_PROCESS")
            for stream in receipt.get("streams",{}).values():
                stream_path=Path(stream["path"]).absolute()
                need(root in stream_path.parents,"STREAM_OUTSIDE_OUTPUT")
                need(identities.get(stream_path.relative_to(root).as_posix())==stream["identity"],
                     "STREAM_RECEIPT_CHANGED")
            if receipt.get("status")=="PASS":
                need(receipt.get("exit_code")==0 and receipt.get("stream_complete") is True
                     and set(receipt.get("streams",{}))=={"stdout","stderr"}, "PHASE_FALSE_PASS")
    manifest={"schema":SCHEMA+".sealed-output","candidate":context["candidate"],
              "selection":context["selection"],"event":context["event"],
              "phase_outcome":phase_outcome,"generation_status":status,
              "complete_custody":True,"successful_generation":status=="PASS" and phase_outcome=="success",
              "file_count":len(records),"bytes":total,
              "files":[{"path":r["path"],"identity":r["identity"]} for r in records],
              "native_commands":0,"native_acceptance":None,
              "inventory_qualification":"Tracked paths at the observed private-index checked_tree only; a future native run must freshly materialize and authenticate that exact tree."}
    manifest_raw=encoded(manifest);need(len(manifest_raw)<=1048576,"MANIFEST_CAP")
    archive=destination/"complete-evidence.tar.gz"
    fd=os.open(archive,os.O_WRONLY|os.O_CREAT|os.O_EXCL|NOFOLLOW|CLOEXEC,0o600)
    with os.fdopen(fd,"wb") as output:
        with gzip.GzipFile(filename="",mode="wb",fileobj=output,compresslevel=1,mtime=0) as zipped:
            with tarfile.open(fileobj=zipped,mode="w|",format=tarfile.PAX_FORMAT) as tar:
                for row in records:
                    info=tarfile.TarInfo("evidence/"+row["path"]);info.size=row["identity"]["bytes"]
                    info.mode=0o600;info.mtime=0;info.uid=0;info.gid=0;info.uname="";info.gname=""
                    reader=CheckedReader(root/row["path"],row["identity"],row["observed"])
                    try:tar.addfile(info,reader)
                    finally:reader.close()
                info=tarfile.TarInfo("manifest.json");info.size=len(manifest_raw)
                info.mode=0o600;info.mtime=0;info.uid=0;info.gid=0
                tar.addfile(info,io.BytesIO(manifest_raw))
        output.flush();os.fsync(output.fileno())
    after,after_total=output_inventory(root)
    need(records==after and total==after_total,"OUTPUT_CHANGED_DURING_SEAL")
    archive_pin,_=file_identity(archive,MAX_OUTPUT_TOTAL+33554432)
    receipt={"schema":SCHEMA+".publication","archive":archive_pin,"manifest":pin(manifest_raw),
             "candidate":context["candidate"],"selection":context["selection"],"event":context["event"],
             "source_files":len(records),"source_bytes":total,"generation_status":status,
             "phase_outcome":phase_outcome,"complete_custody":True,"native_acceptance":None}
    write_new(destination/"manifest.json",manifest_raw,1048576)
    write_new(destination/"publication.json",encoded(receipt),16384)
    os.chmod(archive,0o400)
    return receipt

def run_cases(args):
    selection_raw=regular_read(Path(args.selection),262144)
    need(hashlib.sha256(selection_raw).hexdigest()==args.selection_sha256,"SELECTION_SHA")
    selection=parsed(selection_raw);validate_selection(selection)
    bundle=Path(args.bundle).resolve(strict=True);bundle_check(bundle,selection)
    out=Path(args.out).absolute();out.mkdir(mode=0o700,exist_ok=False)
    driver=load_driver(bundle/"outercatalog_driver.py");driver.enable_subreaper()
    limits=dict(LIMITS);limits["wall_seconds"]=180;limits["stream_bytes_combined"]=4194304
    phase=driver.run_process("owned-cases",
        [str(Path(sys.executable).resolve(strict=True)),"-I","-B",str(bundle/"test_generation_runner.py"),
         "--runner",str(bundle/"generation_runner.py"),"--report",str(out/"case-report.json"),"-v"],
        bundle,clean_environment(bundle,out),out,limits,min(os.sched_getaffinity(0)),time.monotonic()+180)
    bundle_check(bundle,selection)
    result=parsed(regular_read(out/"case-report.json",1048576)) if (out/"case-report.json").exists() else None
    passed=phase["status"]=="PASS" and result is not None and result.get("complete") is True \
           and result.get("was_successful") is True and result.get("count")==12 \
           and result.get("skips")==0 and result.get("failures")==0 and result.get("errors")==0
    receipt={"schema":SCHEMA+".owned-cases","pass":passed,"phase":phase,"result":result,
             "qualification":"The reused native_process_started field describes one supervised Python case process.",
             "native_commands":0,"native_acceptance":None}
    write_new(out/"custody.json",encoded(receipt),MAX_TEST_REPORT)
    print(json.dumps({"schema":SCHEMA+".owned-case-terminal","pass":passed,
                      "receipt":pin(encoded(receipt))},separators=(",",":")))
    return 0 if passed else 1

def apply_parent_limits(mode):
    if mode=="seal":
        settings=((resource.RLIMIT_CPU,300),(resource.RLIMIT_AS,1073741824),
                  (resource.RLIMIT_STACK,67108864),(resource.RLIMIT_FSIZE,MAX_OUTPUT_TOTAL+33554432))
        signal.signal(signal.SIGALRM,alarm);signal.setitimer(signal.ITIMER_REAL,600)
    else:
        settings=((resource.RLIMIT_CPU,1200),(resource.RLIMIT_AS,8589934592),
                  (resource.RLIMIT_STACK,67108864),(resource.RLIMIT_FSIZE,MAX_OUTPUT_FILE))
    for key,value in settings+((resource.RLIMIT_CORE,0),):
        resource.setrlimit(key,(value,value));need(resource.getrlimit(key)==(value,value),"PARENT_LIMIT")
    if mode!="seal":
        cpu=min(os.sched_getaffinity(0));os.sched_setaffinity(0,{cpu})
        need(os.sched_getaffinity(0)=={cpu},"PARENT_AFFINITY")

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--mode",choices=("run","tests","cases","seal"),required=True)
    parser.add_argument("--bundle");parser.add_argument("--selection");parser.add_argument("--selection-sha256")
    parser.add_argument("--repo");parser.add_argument("--out",required=True);parser.add_argument("--private")
    parser.add_argument("--context");parser.add_argument("--destination");parser.add_argument("--phase-outcome")
    args=parser.parse_args();apply_parent_limits(args.mode)
    if args.mode=="tests":return run_unittests(Path(args.repo).resolve(strict=True),Path(args.out).absolute())
    if args.mode=="cases":return run_cases(args)
    if args.mode=="run":return run_generation(args)
    need(args.context is not None and args.destination is not None,"SEAL_ARGUMENTS")
    context=parsed(regular_read(Path(args.context),262144))
    receipt=seal_output(args.out,args.destination,context,args.phase_outcome)
    print("P196_GENERATION_PUBLICATION "+encoded(receipt).decode("ascii").strip(),flush=True)
    return 0

if __name__=="__main__":
    try:
        result=main()
    except BaseException as exc:
        print("P196_GENERATION_FAILURE "+json.dumps({"type":type(exc).__name__,
              "code":str(exc) if isinstance(exc,Refusal) else "HOST_EXCEPTION",
              "native_acceptance":None},separators=(",",":")),file=sys.stderr)
        result=1
    sys.exit(result)
