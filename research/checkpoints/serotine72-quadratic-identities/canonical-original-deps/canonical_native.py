"""Run the unchanged canonical verifier with a bounded process supervisor.
Only the fixed --changed command is launched. Cache ledgers are read, never edited.
"""
from __future__ import annotations
from pathlib import Path
import hashlib, json, os, resource, shutil, signal, subprocess, time
from canonical_guard import need, digest, save
POLL=0.2
def file_sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as stream:
        for b in iter(lambda:stream.read(1024*1024),b""): h.update(b)
    return h.hexdigest()
def limit_child(plan):
    limits=plan["limits"]
    resource.setrlimit(resource.RLIMIT_AS,(limits["address_space_bytes"],)*2)
    resource.setrlimit(resource.RLIMIT_CPU,(limits["cpu_seconds_per_process"],)*2)
    resource.setrlimit(resource.RLIMIT_STACK,(limits["stack_bytes"],)*2)
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
def stop(process):
    if process is None: return
    for sig in (signal.SIGTERM,signal.SIGKILL):
        try:os.killpg(process.pid,sig)
        except ProcessLookupError:pass
        try:process.wait(timeout=2)
        except subprocess.TimeoutExpired:pass
def processes(group):
    rows={}
    for path in Path("/proc").iterdir():
        if not path.name.isdigit():continue
        try:
            raw=(path/"stat").read_text()
            tail=raw[raw.rindex(")")+2:].split()
            if int(tail[2])!=group:continue
            exe=os.readlink(path/"exe")
            args=(path/"cmdline").read_bytes().split(b"\0")
            rows[(int(path.name),int(tail[19]))]={"pid":int(path.name),"start_ticks":int(tail[19]),
                     "exe":exe,"args":[a.decode(errors="replace") for a in args if a],
                     "cwd":os.readlink(path/"cwd")}
        except (OSError,ValueError,IndexError):pass
    return rows
def identity(process,repo,expected,out):
    executable=Path(process["exe"]).name
    if executable not in ("lean","lean4checker"):return None
    args=process["args"]
    if executable=="lean4checker":
        modules=[x for x in args[1:] if x.startswith("P196.")]
        need(len(modules)==1 and modules[0] in expected["build_targets"],"Unexpected checker module scope")
        return modules
    files=[Path(process["cwd"])/x for x in args[1:] if x.endswith(".lean")]
    if not files:return ["tool-query:"+str(process["pid"])]
    need(len(files)==1,"Unexpected multiple Lean source inputs")
    source=files[0].resolve()
    try:
        rel=source.relative_to(repo/"lean").as_posix()
        name=rel[:-5].replace("/",".")
        need(name in expected["import_closure"],"Compiler left the reviewed import closure: "+name)
        return [name]
    except ValueError:
        # The canonical verifier creates temporary imported endpoint audit files.
        need(source.name.startswith("Audit") and source.parent.parent==out/"native_tmp","Unexpected temporary Lean source")
        raw=source.read_bytes()
        destination=out/"imported_audit_sources"/(source.name+".txt")
        destination.parent.mkdir(parents=True,exist_ok=True)
        need(not destination.exists() or destination.read_bytes()==raw,"Imported audit source changed")
        destination.write_bytes(raw)
        imports=[line[7:].strip() for line in raw.decode().splitlines() if line.startswith("import ")]
        need(imports and all(m in expected["build_targets"] for m in imports),"Imported audit leaves the reviewed targets")
        return imports
def retain_objects(repo,out,expected):
    inventory=[]; total=0
    for module in sorted(expected["import_closure"]):
        stem=module.replace(".","/")
        locations=[(repo/"lean/.lake/build/lib/lean"/stem,[".olean",".olean.hash",".ilean",".ilean.hash",".trace"]),
                   (repo/"lean/.lake/build/ir"/stem,[".c",".c.hash"])]
        for prefix,extensions in locations:
            for ext in extensions:
                source=Path(str(prefix)+ext)
                if not source.is_file():continue
                need(not source.is_symlink(),"Symlinked cached proof output")
                size=source.stat().st_size;total+=size
                need(total<=2*1024**3,"Exact closure product retention exceeds the reviewed 2 GiB carrier bound")
                relative=source.relative_to(repo/"lean/.lake")
                destination=out/"exact_products"/relative
                destination.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(source,destination)
                inventory.append({"module":module,"path":relative.as_posix(),"bytes":size,"sha256":file_sha(destination)})
    ledger=repo/"lean/.lake/kernel-replay-ok.json"
    if ledger.is_file():shutil.copyfile(ledger,out/"kernel-replay-ok.after.json")
    save(out/"product_inventory.json",{"files":inventory,"bytes":total,"manufactured_files":0,
                                     "source_scope":"Exact files left by the unchanged canonical verifier"})
def run(repo,output,state,plan,expected):
    receipt_path=Path(os.environ["P196_R72_TOOL_RECEIPT"]).resolve()
    tools=json.loads(receipt_path.read_bytes())
    need(tools["status"]=="PASS" and tools["plan_sha256"]==state["plan_sha256"],"Tool intake does not bind this plan")
    root=Path(tools["lean_root"]);checker=Path(tools["checker_path"])
    pins={str((root/"bin/lean").resolve()):plan["tools"]["compiler_sha256"],
          str((root/"bin/lake").resolve()):tools["lake_sha256"],
          str(checker.resolve()):plan["tools"]["checker_sha256"]}
    for path,pin in pins.items():need(file_sha(path)==pin,"Pinned tool changed")
    need(os.environ["LEAN4CHECKER"]==str(checker),"Checker override changed")
    shutil.copyfile(receipt_path,output/"tool_receipt.json")
    command=["python3","-B","tools/verify.py","--changed",state["expected_main"],
             "--report-json",str(output/"canonical-verification.json")]
    row={"phase":"canonical-changed","command":command,"log":"canonical-changed.log",
         "status":"STARTED","returncode":None,"timeout_seconds":plan["limits"]["canonical_gate_wall_seconds"]}
    state["invocations"].append(row);save(output/"state.json",state)
    env=dict(os.environ)
    for key in ("GITHUB_TOKEN","GH_TOKEN","LEAN_PATH","LEAN_SRC_PATH","LD_PRELOAD","LD_AUDIT",
                "KERNEL_REPLAY_CHUNK_SIZE"):
        env.pop(key,None)
    env.update(PYTHONDONTWRITEBYTECODE="1",LEAN_NUM_THREADS="1",KERNEL_REPLAY_JOBS="1",
               KERNEL_REPLAY_BATCH_SIZE="1",KERNEL_REPLAY_BUDGET_MIN="240",
               OMP_NUM_THREADS="1",OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1",
               PATH=str(root/"bin")+os.pathsep+env.get("PATH",""),TMPDIR=str(output/"native_tmp"))
    (output/"native_tmp").mkdir()
    need(Path(shutil.which("lake",path=env["PATH"])).resolve()==(root/"bin/lake").resolve(),"Lake resolution differs")
    ledger=repo/"lean/.lake/kernel-replay-ok.json"
    if ledger.is_file():shutil.copyfile(ledger,output/"kernel-replay-ok.before.json")
    monitor={"status":"RUNNING","limits":plan["limits"],"processes":[],"cumulative_file_wall_seconds":{},
             "restored_cache_key":env.get("P196_R72_RESTORED_CACHE_KEY"),
             "manual_replay_ledger_updates":0,"command":command}
    process=None;seen={};finished_cost={};started=time.monotonic();ticks=os.sysconf("SC_CLK_TCK")
    try:
        with (output/row["log"]).open("wb") as log:
            process=subprocess.Popen(command,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT,
                                     start_new_session=True,preexec_fn=lambda:limit_child(plan))
            while True:
                now=time.monotonic(); uptime=float(Path("/proc/uptime").read_text().split()[0])
                running=processes(process.pid)
                for key,item in running.items():
                    if key not in seen:
                        labels=identity(item,repo,expected,output)
                        if labels is None:continue
                        exe=str(Path(item["exe"]).resolve())
                        need(exe in pins and file_sha(exe)==pins[exe],"Unpinned native proof process")
                        item.update(labels=labels,wall_seconds=0.0,complete=False)
                        seen[key]=item
                    seen[key]["wall_seconds"]=max(0.0,uptime-item["start_ticks"]/ticks)
                for key,item in seen.items():
                    if key not in running and not item["complete"]:
                        item["wall_seconds"]=max(item["wall_seconds"],uptime-item["start_ticks"]/ticks)
                        item["complete"]=True
                totals={}
                for item in seen.values():
                    for label in item["labels"]:totals[label]=totals.get(label,0.0)+item["wall_seconds"]
                monitor.update(processes=list(seen.values()),cumulative_file_wall_seconds=totals)
                need(all(value<=plan["limits"]["wall_seconds_per_file"] for value in totals.values()),
                     "The cumulative per-file native budget was exhausted")
                need(now-started<=plan["limits"]["canonical_gate_wall_seconds"],"Canonical gate wall budget exhausted")
                need(now < state["deadline_monotonic"],"Overall publication preparation budget exhausted")
                save(output/"native_resource_receipt.json",monitor)
                if process.poll() is not None:break
                time.sleep(POLL)
            row.update(status="COMPLETED",returncode=process.returncode)
            monitor.update(status="PASS" if process.returncode==0 else "FAILED",returncode=process.returncode)
    except BaseException as exc:
        row.update(status="INTERRUPTED_OR_FAILED",returncode=125,error=type(exc).__name__+": "+str(exc))
        monitor.update(status="INTERRUPTED_OR_FAILED",error=row["error"])
        raise
    finally:
        stop(process)
        row.update(seconds=time.monotonic()-started,log_sha256=file_sha(output/row["log"]),
                   log_bytes=(output/row["log"]).stat().st_size)
        monitor["elapsed_seconds"]=row["seconds"]
        save(output/"native_resource_receipt.json",monitor)
        try:retain_objects(repo,output,expected)
        finally:save(output/"state.json",state)
    return row["returncode"]==0
