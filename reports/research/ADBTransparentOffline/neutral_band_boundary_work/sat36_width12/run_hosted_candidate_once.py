"""Source-bound one-shot transparent36 width12 root0 construction.
Negative solver results are computational only. No process restart is supported.
"""
from pathlib import Path
from datetime import datetime,timezone
import gzip,hashlib,importlib.metadata,json,os,resource,signal,subprocess,sys,threading,time
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent
OUT=Path(os.environ["RUNNER_TEMP"])/"adb-transparent36-w12-query"
sys.path.insert(0,str(HERE))
RAW_SHA="cd331a6a3ce52475da21bdc9db04ff4a5774a63dd907a1f558df4f6d768ff3ce"
SOURCES={"converter_cnf.py":"898f1148b0fabdac26102f5f21cab5e84954bf636535561968991c7d364d10c2",
         "converter12_model.py":"beaf1408479bba5fc52682d9ff88d748ee62ab9d9e303d20a0f7c4d426d6ea54"}
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def save(name,value):
    p=OUT/name
    temporary=p.with_suffix(p.suffix+".tmp")
    with temporary.open("w") as f:
        json.dump(value,f,indent=2)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(temporary,p)
def preflight():
    assert not sys.flags.optimize and sys.version_info[:2]==(3,12)
    assert os.environ["GITHUB_RUN_ATTEMPT"]=="1","No replay of this one-shot query"
    for name,h in SOURCES.items(): assert sha(HERE/name)==h,name
    assert importlib.metadata.version("python-sat")=="1.8.dev24"
    assert importlib.metadata.version("six")=="1.17.0"
    review=json.loads((HERE/"HOSTED_CONTROLLER_REVIEW.json").read_text())
    assert review["status"]=="PASS_INDEPENDENT_HOSTED_CONTROLLER_REVIEW"
    blob=subprocess.check_output(["git","hash-object",str(Path(__file__).resolve())],text=True).strip()
    assert review["controller_git_blob_sha"]==blob
    assert review["raw_formula_sha256"]==RAW_SHA
    assert review["encoder_sha256"]==SOURCES["converter_cnf.py"]
    assert review["requirements_sha256"]==sha(HERE/"requirements-hosted.txt")
    arm=json.loads((HERE/"RUN_SAT_READY.json").read_text())
    assert arm["query_id"]=="ADB-transparent36-W12-root0-once-20261224"
    assert arm["review_sha256"]==sha(HERE/"HOSTED_CONTROLLER_REVIEW.json")
    assert arm["solver_seconds"]==180 and arm["process_restart_permitted"] is False
    control=Path(os.environ["CONTROL_ARTIFACT_DIR"])
    p=control/"INDEPENDENT_ENCODER_CONTROLS.json"
    assert sha(p)=="09133083e04b651f3f2cac075d3668c7d8aa7cdf3522602520d95d2ff825e0d9"
    assert sha(control/"process_receipt.json")=="126574c596e3e9420288dc0163e3a8cbcd3c97400848d9eb091c4588e14c7f25"
    report=json.loads(p.read_text())
    assert report["status"]=="PASS_INDEPENDENT_FINITE_RELATION_AND_WIRING_CONTROLS"
    assert report["raw_clause_body_sha256"]==RAW_SHA
    assert json.loads((control/"process_receipt.json").read_text())["actual_exit_code"]==0
    return {"controller_blob":blob,"controller_sha256":sha(__file__),"review_sha256":sha(HERE/"HOSTED_CONTROLLER_REVIEW.json"),
            "arm_sha256":sha(HERE/"RUN_SAT_READY.json"),"sources":SOURCES,"control_run":51565305547}
def emit(layout):
    digest=hashlib.sha256()
    count=literals=maximum=0
    path=OUT/"formula.gz"
    with path.open("xb") as raw:
        with gzip.GzipFile(fileobj=raw,mode="wb",mtime=0,compresslevel=1) as out:
            for tag,clause in cnf.clauses(layout,root_head_zero=True):
                assert clause and all(type(x) is int and 0<abs(x)<=layout.variables for x in clause)
                line=(" ".join(map(str,clause))+" 0\n").encode()
                out.write(line)
                digest.update(line)
                count+=1
                literals+=len(clause)
                maximum=max(maximum,max(map(abs,clause)))
        raw.flush()
        os.fsync(raw.fileno())
    assert (layout.variables,count,literals,maximum)==(17785,221456,564068,17785)
    assert digest.hexdigest()==RAW_SHA
    save("allocation.json",layout.record())
    save("formula_receipt.json",{"variables":layout.variables,"clauses":count,"literals":literals,
        "raw_sha256":digest.hexdigest(),"gzip_sha256":sha(path),"allocation_sha256":sha(OUT/"allocation.json"),
        "reconstruction_of_checked_formula":True,"all36_rows_independent":True,"closing_edge35_to0":True})
def read_clauses():
    digest=hashlib.sha256()
    count=literals=0
    with gzip.open(OUT/"formula.gz","rb") as f:
        for line in f:
            assert line.endswith(b"\n")
            items=[int(x) for x in line.split()]
            assert items and items[-1]==0
            c=items[:-1]
            assert c and all(0<abs(x)<=17785 for x in c)
            if count==0: assert c==[1]
            digest.update(line)
            count+=1
            literals+=len(c)
            yield c
    assert count==221456 and literals==564068 and digest.hexdigest()==RAW_SHA
def traces(row,t):
    _,e,c=physical.clock(t)
    lc=[e]
    low=[]
    for a in row:
        carry,d=divmod(a+lc[-1],10)
        low.append(d)
        lc.append(carry)
    hc=[0]*(len(row)+1)
    high=[0]*len(row)
    hc[-1]=1-c
    for i in range(len(row)-1,-1,-1):
        hc[i],high[i]=divmod(row[i]+hc[i+1],10)
    return low,high,lc,hc
def validate(assignment,layout,result):
    decoded=cnf.decode(assignment,layout)
    truth=set(assignment)
    for clause in read_clauses(): assert any(x in truth for x in clause)
    assert json.loads((OUT/"allocation.json").read_text())==layout.record()
    rows=decoded["rows"]
    assert rows[0][0]==0
    ok,reason=physical.validate_cycle(rows,12)
    assert ok,reason
    for t,row in enumerate(rows):
        low,high,lc,hc=traces(row,t)
        assert decoded["low_digits"][t]==low and decoded["high_digits"][t]==high
        assert decoded["low_carries"][t]==lc and decoded["high_carries"][t]==hc
    save("candidate.json",{"width":12,"period":36,"rows":rows,"streams":decoded,
        "all_actual_edges_checked":True,"actual_lean_verification_required":True,"p196_decided":False})
    result.update(status="EXACT_TRANSPARENT_CYCLE_CANDIDATE_PENDING_LEAN",
        candidate_sha256=sha(OUT/"candidate.json"),full_recursive_physical_check=True)
    save("result.json",result)
    source=physical.lean_certificate(rows,12)
    path=OUT/"Transparent36Width12Candidate.lean"
    with path.open("x") as f:
        f.write(source)
        f.flush()
        os.fsync(f.fileno())
    result["lean_candidate_source_sha256"]=sha(path)
    save("result.json",result)

def child():
    pins=preflight()
    global cnf,physical
    import converter_cnf as cnf
    import converter12_model as physical
    with (OUT/"child_started.json").open("x") as f:
        json.dump({"pid":os.getpid(),"utc":datetime.now(timezone.utc).isoformat()},f)
        f.flush()
        os.fsync(f.fileno())
    import pysat.solvers,pysolvers,six
    from pysat.solvers import Solver
    runtime={str(p):sha(p) for p in (Path(pysat.solvers.__file__),Path(pysolvers.__file__),Path(six.__file__))}
    save("input.json",{**pins,"runtime_files":runtime,"width":12,"period":36,"root_head_zero":True,
        "restricted_class_only":True,"solver_seconds":180,"loader_seconds":30,"cpu_affinity":sorted(os.sched_getaffinity(0)),
        "address_limit_bytes":resource.getrlimit(resource.RLIMIT_AS)[0],"proof_logging":False,"p196_decided":False})
    layout=cnf.Layout()
    emit(layout)
    def timeout(signum,frame): raise TimeoutError("Clause loading exceeded30seconds")
    signal.signal(signal.SIGALRM,timeout)
    signal.alarm(30)
    answer=None
    assignment=None
    with Solver(name="glucose4",with_proof=False) as solver:
        for clause in read_clauses(): solver.add_clause(clause)
        signal.alarm(0)
        save("solve_invocation.json",{"exactly_one_native_solver":True,"process_restart_permitted":False,
            "conflicts_per_chunk":1000,"solver_seconds":180})
        start=time.monotonic()
        deadline=threading.Timer(180,solver.interrupt)
        deadline.daemon=True
        deadline.start()
        chunks=0
        try:
            with (OUT/"chunks.jsonl").open("x") as history:
                while time.monotonic()-start<180:
                    solver.conf_budget(1000)
                    answer=solver.solve_limited(expect_interrupt=True)
                    chunks+=1
                    record={"chunk":chunks,"seconds":time.monotonic()-start,"answer":answer,"stats":solver.accum_stats()}
                    history.write(json.dumps(record)+"\n")
                    history.flush()
                    os.fsync(history.fileno())
                    save("progress.json",record)
                    print("PROGRESS "+json.dumps(record),flush=True)
                    if answer is not None: break
        finally:
            deadline.cancel()
            deadline.join()
        result={"status":"SAT_PENDING_PHYSICAL_CHECK" if answer is True else
                "COMPUTED_UNSAT_RESTRICTED_CLASS_ONLY" if answer is False else "UNKNOWN_TERMINAL_TIME_LIMIT",
                "sat_result":answer,"solver_seconds":time.monotonic()-start,"chunks":chunks,"stats":solver.accum_stats(),
                "negative_status":"COMPUTED_ONLY","lean_verified":False,"restricted_class_only":True,
                "accepted_cap_pair":False,"p196_decided":False,"process_restart_permitted":False}
        save("result.json",result)
        if answer is True:
            assignment=solver.get_model()
            assert assignment is not None
            with (OUT/"solver_model.json.gz").open("xb") as raw:
                with gzip.GzipFile(fileobj=raw,mode="wb",mtime=0,compresslevel=1) as f:
                    f.write(json.dumps(assignment,separators=(",",":")).encode())
                raw.flush()
                os.fsync(raw.fileno())
            result["raw_model_sha256"]=sha(OUT/"solver_model.json.gz")
            save("result.json",result)
    result["native_solver_released_before_validation"]=True
    save("result.json",result)
    if answer is True: validate(assignment,layout,result)
    print("QUERY_RESULT "+json.dumps(result),flush=True)
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(240,245))
    os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
def launch():
    pins=preflight()
    arm_path=str((HERE/"RUN_SAT_READY.json").relative_to(Path.cwd()))
    status=subprocess.check_output(["git","diff","--name-status","HEAD^","HEAD","--",arm_path],text=True).strip()
    assert status=="A\t"+arm_path,"Only the first creation of the exact arm file can launch"
    assert not OUT.exists(),"Never reuse or overwrite an attempt directory"
    OUT.mkdir(parents=True,exist_ok=False)
    command=[sys.executable,"-B",str(Path(__file__).resolve()),"--child"]
    save("launch_claim.json",{**pins,"command":command,"commit":os.environ["GITHUB_SHA"],
        "run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
        "process_restart_permitted":False,"outer_seconds":300})
    before=resource.getrusage(resource.RUSAGE_CHILDREN)
    start=time.monotonic()
    exit_code,error,watchdog,process=None,None,False,None
    try:
        with (OUT/"stdout.log").open("xb") as stdout,(OUT/"stderr.log").open("xb") as stderr:
            process=subprocess.Popen(command,cwd=Path.cwd(),stdout=stdout,stderr=stderr,preexec_fn=limits)
            try: exit_code=process.wait(timeout=300)
            except subprocess.TimeoutExpired:
                watchdog=True
                process.kill()
                exit_code=process.wait()
    except BaseException as exc:
        error=type(exc).__name__+": "+str(exc)
    finally:
        if process is not None and process.poll() is None:
            process.kill()
            exit_code=process.wait()
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt={"actual_exit_code":exit_code,"outer_error":error,"watchdog":watchdog,
        "seconds":time.monotonic()-start,"cpu_seconds":after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,
        "rss_kib":after.ru_maxrss,"pins":pins,"stdout_sha256":sha(OUT/"stdout.log") if (OUT/"stdout.log").exists() else None,
        "stderr_sha256":sha(OUT/"stderr.log") if (OUT/"stderr.log").exists() else None}
    print("ACTUAL_QUERY_RECEIPT "+json.dumps(receipt),flush=True)
    save("outer_receipt.json",receipt)
    for name in ("stdout.log","stderr.log"):
        if (OUT/name).exists(): print(name+"\n"+(OUT/name).read_text(),flush=True)
    return 0 if exit_code==0 and error is None and not watchdog else 1
if __name__=="__main__":
    if sys.argv[1:]==["--child"]:
        try: child()
        except BaseException as exc:
            save("child_error.json",{"error":type(exc).__name__+": "+str(exc),
                "no_mathematical_negative_conclusion":True})
            raise
    else:
        assert sys.argv[1:]==[]
        sys.exit(launch())
