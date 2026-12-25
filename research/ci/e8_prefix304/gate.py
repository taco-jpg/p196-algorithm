#!/usr/bin/env python3
"""One new interface gate followed by one reserved prefix computation."""
from pathlib import Path
import ast, hashlib, importlib.util, json, os, resource, shutil, signal, subprocess, sys, time, traceback
BRANCH="research/e8-prefix304"
QUERY="issue481/8032077470"
INTAKE_SHA="6453574a456ab3635e9e4cea63a63c8d07a9f448a2d5ac06adc8f930cb8c2fec"
UTILITY_SHA="3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
def sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as s:
        for b in iter(lambda:s.read(1048576),b""): h.update(b)
    return h.hexdigest()
def atomic(path,value):
    path=Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    t=path.with_name(path.name+".tmp")
    t.write_text(json.dumps(value,indent=2)+"\n"); t.replace(path)
def load(name,path):
    s=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
def query(args,cwd):
    return subprocess.check_output(args,cwd=cwd,text=True).strip()
def computation(name,args,out,env,cwd,cpu_limit,wall_limit,stdout_path):
    cpu=min(os.sched_getaffinity(0)); err=out/(name+".stderr.log")
    def limits():
        os.sched_setaffinity(0,{cpu})
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        resource.setrlimit(resource.RLIMIT_CPU,(cpu_limit,cpu_limit))
        resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    before=resource.getrusage(resource.RUSAGE_CHILDREN); start=time.monotonic()
    timeout=False; child=None
    with Path(stdout_path).open("xb") as stdout,err.open("xb") as stderr:
        try:
            child=subprocess.Popen(args,cwd=cwd,env=env,stdout=stdout,stderr=stderr,
              preexec_fn=limits,start_new_session=True)
            try: child.wait(timeout=wall_limit)
            except subprocess.TimeoutExpired:
                timeout=True; os.killpg(child.pid,signal.SIGKILL); child.wait()
        finally:
            if child is not None and child.poll() is None:
                os.killpg(child.pid,signal.SIGKILL); child.wait()
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    r={"status":"passed" if child.returncode==0 and not timeout else "failed",
      "command":args,"exit_code":child.returncode,"wall_timeout":timeout,"seconds":time.monotonic()-start,
      "cpu_user_seconds":after.ru_utime-before.ru_utime,"cpu_system_seconds":after.ru_stime-before.ru_stime,
      "cpu_limit_seconds":cpu_limit,"wall_limit_seconds":wall_limit,"cpu_affinity":[cpu],
      "address_space_limit_bytes":8*1024**3,"stdout":str(stdout_path),"stdout_sha256":sha(stdout_path),
      "stderr":str(err),"stderr_sha256":sha(err)}
    atomic(out/(name+".json"),r); print(json.dumps(r),flush=True); return r
def interrupted(signum,frame):
    raise InterruptedError("Runner interrupted by signal "+str(signum))
def main():
    signal.signal(signal.SIGTERM,interrupted)
    repo=Path.cwd().resolve(); archive=Path(sys.argv[1]).resolve(); out=Path(sys.argv[2]).resolve()
    assert not out.exists(),"Preserve previous execution."
    out.mkdir(parents=True); receipt=out/"execution.json"
    record={"schema":1,"status":"running","query":QUERY,"source_commit":os.environ.get("GITHUB_SHA"),
      "actions":[],"targets":{},"completed_targets":[],"dependency_compilation":False,"dependency_replay":False,
      "workflow_run":os.environ.get("GITHUB_RUN_ID"),"workflow_attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
      "proof_gate_status":"pending","computation_status":"not_started","p196_status":"UNDECIDED",
      "computations":{"export":{"invocation_started":False},"probe":{"invocation_started":False}}}
    atomic(receipt,record)
    try:
        assert os.environ["GITHUB_REF_NAME"]==BRANCH and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
        assert query(["git","rev-parse","HEAD"],repo)==os.environ["GITHUB_SHA"]
        plan_path=repo/"research/ci/e8_prefix304/source_pins.json"
        assert sha(plan_path)==os.environ["PINS_SHA256"]
        plan=json.loads(plan_path.read_text())
        assert plan["branch"]==BRANCH and plan["query"]==QUERY and sha(__file__)==plan["runner_sha256"]
        subprocess.run(["git","merge-base","--is-ancestor",plan["base_commit"],os.environ["GITHUB_SHA"]],cwd=repo,check=True)
        for previous in (repo/"reports/research/EightPrefix304").glob("*/execution.json"):
            old=json.loads(previous.read_text())
            if old.get("query")==QUERY:
                assert not any(v.get("invocation_started") for v in old.get("computations",{}).values()),(
                  "Prior computation invocation: recover it instead of repeating.",str(previous))
        utility=repo/plan["utility_path"]; helper=repo/plan["intake_path"]
        assert sha(utility)==UTILITY_SHA and sha(helper)==INTAKE_SHA
        util=load("verified_gate_util",utility); intake=load("run2_intake",helper)
        shutil.copyfile(plan_path,out/"source_pins.json")
        inputs=out/"inputs"; inputs.mkdir()
        for key in ("interface","exporter","probe","interface_review","producer_review"):
            b=plan[key]; source=repo/b["path"]
            assert sha(source)==b["sha256"]
            target=inputs/source.name; assert not target.exists()
            shutil.copyfile(source,target); target.chmod(0o444)
        ast.parse((repo/plan["probe"]["path"]).read_text())
        imported=intake.verify_and_extract(archive,out/"accepted-run2",util.audit_axioms)
        payload=imported["payload"]; modules=imported["modules"]
        b=plan["interface"]; name=b["module"]
        assert name=="P196.NeutralNineCap.EightBulkTwoColumnGraph" and name not in modules
        assert b["endpoints"]==["NeutralNineCap.EightBulkTwoColumnGraph.actual_prefix_step"]
        assert intake.imports(repo/b["path"])==b["imports"]
        assert all(d in modules for d in b["imports"] if d.startswith("P196."))
        binding={"source":"sources/"+name.replace(".","/")+".lean",
          "object":"lib/"+name.replace(".","/")+".olean","source_sha256":b["sha256"],
          "imports":b["imports"],"endpoints":b["endpoints"]}
        source=payload/binding["source"]; assert not source.exists()
        source.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(repo/b["path"],source); source.chmod(0o444)
        assert not(payload/binding["object"]).exists()
        assert all(d in modules or d==name for d in intake.imports(repo/plan["exporter"]["path"]) if d.startswith("P196."))
        generated={}
        config={"modules":modules,"targets":{name:binding},"target_order":[name]}
        def check_inputs():
            assert sha(plan_path)==os.environ["PINS_SHA256"] and sha(__file__)==plan["runner_sha256"]
            assert sha(utility)==UTILITY_SHA and sha(helper)==INTAKE_SHA
            for key in ("interface","exporter","probe","interface_review","producer_review"):
                item=plan[key]; assert sha(repo/item["path"])==item["sha256"]
                assert sha(inputs/Path(item["path"]).name)==item["sha256"]
            for item in modules.values():
                assert sha(payload/item["source"])==item["source_sha256"]
                assert sha(payload/item["object"])==item["object_sha256"]
            assert sha(source)==binding["source_sha256"]
            obj=payload/binding["object"]
            if name in generated: assert obj.is_file() and sha(obj)==generated[name]
            else: assert not obj.exists()
            expected={x["object"] for x in modules.values()}
            if name in generated: expected.add(binding["object"])
            assert {p.relative_to(payload).as_posix() for p in (payload/"lib").rglob("*.olean")}==expected
        check_inputs()
        record.update(input_artifact_sha256=intake.ARCHIVE_SHA,input_artifact_bytes=intake.ARCHIVE_BYTES,
          input_manifest_sha256=intake.MANIFEST_SHA,reused_base_pairs=116,reused_completed_objects=7,
          verified_import_bindings=modules,interface_binding=b,source_plan_sha256=sha(plan_path))
        atomic(receipt,record)
        env=dict(os.environ,LEAN_NUM_THREADS="1",PYTHONNOUSERSITE="1",PYTHONHASHSEED="0")
        for secret in ("GH_TOKEN","GITHUB_TOKEN"): env.pop(secret,None)
        compiler=Path(query(["elan","which","lean"],repo/"lean"))
        assert sha(compiler)==intake.COMPILER_SHA
        checker_root=repo/"lean/.lake/lean4checker"
        if not(checker_root/".git").exists():
            assert not checker_root.exists(),"Unexpected non-repository checker cache."
            checker_root.parent.mkdir(parents=True,exist_ok=True)
            action=util.run("fetch-official-checker",["git","clone","--depth","1","--branch","v4.19.0",
              "https://github.com/leanprover/lean4checker",str(checker_root)],out,env,repo)
            record["actions"].append(action); atomic(receipt,record); assert action["status"]=="passed"
        assert query(["git","rev-parse","HEAD"],checker_root)==intake.CHECKER_COMMIT
        assert query(["git","remote","get-url","origin"],checker_root).removesuffix(".git")=="https://github.com/leanprover/lean4checker"
        subprocess.run(["git","diff","--exit-code","HEAD","--"],cwd=checker_root,check=True)
        checker=checker_root/".lake/build/bin/lean4checker"
        if not checker.exists():
            action=util.run("build-official-checker-only",["lake","build","lean4checker"],out,env,checker_root)
            record["actions"].append(action); atomic(receipt,record); assert action["status"]=="passed"
        assert sha(checker)==intake.CHECKER_SHA
        subprocess.run(["git","diff","--exit-code","HEAD","--"],cwd=checker_root,check=True)
        env.update(LEAN_PATH=str(payload/"lib"),LEAN_SYSROOT=str(compiler.parent.parent))
        record.update(compiler_sha256=sha(compiler),checker_sha256=sha(checker),
          checker_commit=intake.CHECKER_COMMIT,compiler_version=query([str(compiler),"--version"],repo),
          python_version=sys.version,python_executable=sys.executable,python_sha256=sha(sys.executable))
        atomic(receipt,record)
        util.run_targets(config,out,payload,compiler,checker,env,receipt,record,generated,check_inputs)
        assert record["targets"][name]["status"]=="passed"
        record["proof_gate_status"]="passed"
        record["computation_status"]="export_pending"
        atomic(receipt,record)
        computations=out/"computation"; computations.mkdir()
        frames=computations/"frames.json"
        check_inputs()
        record["computations"]["export"]={"invocation_started":True,
          "source_sha256":plan["exporter"]["sha256"],"cpu_limit_seconds":300,"wall_limit_seconds":360}
        atomic(receipt,record)
        export_result=computation("export",[str(compiler),"-j1","-DwarningAsError=true",
          str(inputs/Path(plan["exporter"]["path"]).name)],computations,env,payload/"sources",300,360,frames)
        record["computations"]["export"]["outcome"]=export_result
        atomic(receipt,record)
        assert export_result["status"]=="passed"
        exported=json.loads(frames.read_bytes())
        assert exported["schema"]==1 and len(exported["clock"])==304
        record["exported_json_sha256"]=sha(frames)
        check_inputs(); atomic(receipt,record)
        graph_out=computations/"graph"
        assert not graph_out.exists()
        record["computations"]["probe"]={"invocation_started":True,
          "source_sha256":plan["probe"]["sha256"],"input_sha256":sha(frames),
          "cpu_limit_seconds":120,"wall_limit_seconds":180}
        record["computation_status"]="probe_started"
        atomic(receipt,record)
        probe_result=computation("probe",[sys.executable,"-B",
          str(inputs/Path(plan["probe"]["path"]).name),str(frames),str(graph_out)],
          computations,env,repo,120,180,computations/"probe.stdout.log")
        record["computations"]["probe"]["outcome"]=probe_result
        atomic(receipt,record)
        assert probe_result["status"]=="passed"
        output_files=json.loads((graph_out/"files.json").read_text())
        assert set(output_files)=={p.name for p in graph_out.iterdir() if p.is_file() and p.name!="files.json"}
        for member,pin in output_files.items():
            assert Path(member).name==member
            path=graph_out/member
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size==pin["bytes"] and sha(path)==pin["sha256"]
        result=json.loads((graph_out/"result.json").read_text())
        assert result["status"]=="COMPUTATIONAL_QUERY_COMPLETE_NOT_LEAN_CENSUS"
        assert result["query"]==QUERY and result["input_sha256"]==sha(frames)==record["exported_json_sha256"]
        check_inputs()
        assert sha(compiler)==intake.COMPILER_SHA and sha(checker)==intake.CHECKER_SHA
        assert sha(archive)==intake.ARCHIVE_SHA
        record.update(status="passed",computation_status="COMPUTATIONAL_QUERY_COMPLETE_NOT_LEAN_CENSUS",
          output_manifest_sha256=sha(graph_out/"files.json"),result_sha256=sha(graph_out/"result.json"),
          old_proofs_rebuilt=False,old_proofs_replayed=False,
          scope="Only actual_prefix_step is Lean-verified here. Exported data and graph results remain computational evidence.")
    except BaseException as error:
        record.update(status="failed",error=repr(error),traceback=traceback.format_exc())
        if any(t.get("status")=="failed" for t in record["targets"].values()):
            record["proof_gate_status"]="failed"
        raise
    finally:
        atomic(receipt,record)
        try:
            atomic(out/"artifact_files.json",{p.relative_to(out).as_posix():sha(p)
              for p in out.rglob("*") if p.is_file()})
        except BaseException as error:
            record["artifact_manifest_error"]=repr(error); atomic(receipt,record)
        print(json.dumps({"status":record["status"],"proof_gate_status":record["proof_gate_status"],
          "computation_status":record["computation_status"],"receipt":str(receipt)}),flush=True)
if __name__=="__main__":
    main()
