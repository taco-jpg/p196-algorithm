#!/usr/bin/env python3
"""Three new proof gates followed by one marked depth-three lift query."""
from pathlib import Path
import ast, re, hashlib, importlib.util, json, os, resource, shutil, signal, subprocess, sys, time, traceback
BRANCH="research/e8-prefix-lift"
QUERY="issue481/8033583321"
INTAKE_SHA="93fa0072034c55e1bd094f90d34cb5166b86eee2c9390b8a8555e9beb7398439"
sys.dont_write_bytecode=True
INTAKE_PINS_SHA="946e156d775b2bc3467f91e791468cfcddb4f2c6c74a5a5db984c72d967319a7"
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
def query(args,cwd,env):
    return subprocess.check_output(args,cwd=cwd,env=env,text=True).strip()
def imports(path):
    return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",Path(path).read_text(),re.M)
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
    if not __debug__: raise RuntimeError("Python optimization is not permitted.")
    signal.signal(signal.SIGTERM,interrupted)
    repo=Path.cwd().resolve(); archive=Path(sys.argv[1]).resolve(); out=Path(sys.argv[2]).resolve()
    assert not out.exists(),"Preserve previous execution."
    out.mkdir(parents=True); receipt=out/"execution.json"
    env=dict(os.environ,LEAN_NUM_THREADS="1",PYTHONNOUSERSITE="1",PYTHONHASHSEED="0",PYTHONDONTWRITEBYTECODE="1")
    for secret in ("GH_TOKEN","GITHUB_TOKEN","ACTIONS_RUNTIME_TOKEN","ACTIONS_ID_TOKEN_REQUEST_TOKEN"):
        env.pop(secret,None)
    record={"schema":1,"status":"running","query":QUERY,"source_commit":os.environ.get("GITHUB_SHA"),
      "actions":[],"targets":{},"completed_targets":[],"dependency_compilation":False,"dependency_replay":False,
      "workflow_run":os.environ.get("GITHUB_RUN_ID"),"workflow_attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
      "proof_gate_status":"pending","computation_status":"not_started","p196_status":"UNDECIDED",
      "computations":{key:{"invocation_started":False} for key in ("prepare","export","probe")}}
    atomic(receipt,record)
    try:
        assert os.environ["GITHUB_REF_NAME"]==BRANCH and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
        assert query(["git","rev-parse","HEAD"],repo,env)==os.environ["GITHUB_SHA"]
        plan_path=repo/"research/ci/e8_prefix_lift/source_pins.json"
        assert sha(plan_path)==os.environ["PINS_SHA256"]
        plan=json.loads(plan_path.read_text())
        assert plan["branch"]==BRANCH and plan["query"]==QUERY and sha(__file__)==plan["runner_sha256"]
        subprocess.run(["git","merge-base","--is-ancestor",plan["base_commit"],os.environ["GITHUB_SHA"]],cwd=repo,env=env,check=True)
        for previous in (repo/"reports/research/EightPrefixLift").glob("*/execution.json"):
            old=json.loads(previous.read_text())
            if old.get("query")==QUERY:
                assert not any(v.get("invocation_started") for v in old.get("computations",{}).values()),(
                  "Prior lift invocation: recover it instead of repeating.",str(previous))
        utility=repo/plan["utility_path"]; helper=repo/plan["intake_path"]
        intake_pins=repo/plan["intake_pins_path"]
        assert sha(utility)==UTILITY_SHA and sha(helper)==INTAKE_SHA and sha(intake_pins)==INTAKE_PINS_SHA
        util=load("verified_gate_util",utility); intake=load("accepted_graph1_intake",helper)
        shutil.copyfile(plan_path,out/"source_pins.json")
        inputs=out/"inputs"; inputs.mkdir()
        items=[plan["modules"][name] for name in plan["target_order"]]
        items += [plan[key] for key in ("prepare","exporter","probe","mathematical_review","producer_review")]
        for b in items:
            source=repo/b["path"]
            assert sha(source)==b["sha256"]
            target=inputs/source.name; assert not target.exists()
            shutil.copyfile(source,target); target.chmod(0o444)
            if source.suffix==".py": ast.parse(source.read_text())
        imported=intake.verify_and_extract(archive,out/"accepted-graph1",repo)
        payload=out/"payload"
        shutil.copytree(imported["payload"],payload)
        modules=imported["modules"]
        assert len(modules)==124
        parent_paths=imported["original_graph"]
        parent_frames=parent_paths["frames"]; parent_graph=parent_paths["manifest"].parent
        parent_hashes={key:sha(path) for key,path in parent_paths.items()}
        assert parent_hashes["frames"]==plan["parent"]["frames_sha256"]
        assert parent_hashes["manifest"]==plan["parent"]["manifest_sha256"]
        assert parent_hashes["result"]==plan["parent"]["result_sha256"]
        ready=set(modules); bindings={}
        assert len(plan["target_order"])==3 and len(set(plan["target_order"]))==3
        assert set(plan["target_order"])==set(plan["modules"])
        for name in plan["target_order"]:
            b=plan["modules"][name]
            assert name not in ready and imports(repo/b["path"])==b["imports"]
            assert all(d in ready for d in b["imports"] if d.startswith("P196."))
            binding={"source":"sources/"+name.replace(".","/")+".lean",
              "object":"lib/"+name.replace(".","/")+".olean","source_sha256":b["sha256"],
              "imports":b["imports"],"endpoints":b["endpoints"]}
            source=payload/binding["source"]; assert not source.exists()
            source.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(repo/b["path"],source); source.chmod(0o444)
            assert not(payload/binding["object"]).exists()
            bindings[name]=binding; ready.add(name)
        assert sum(len(b["endpoints"]) for b in bindings.values())==15
        assert all(d in ready for d in imports(repo/plan["exporter"]["path"]) if d.startswith("P196."))
        generated={}
        config={"modules":modules,"targets":bindings,"target_order":plan["target_order"]}
        def check_inputs():
            assert sha(plan_path)==os.environ["PINS_SHA256"] and sha(__file__)==plan["runner_sha256"]
            assert sha(utility)==UTILITY_SHA and sha(helper)==INTAKE_SHA and sha(intake_pins)==INTAKE_PINS_SHA
            for item in items:
                assert sha(repo/item["path"])==item["sha256"]
                assert sha(inputs/Path(item["path"]).name)==item["sha256"]
            for item in modules.values():
                assert sha(payload/item["source"])==item["source_sha256"]
                assert sha(payload/item["object"])==item["object_sha256"]
            for name,binding in bindings.items():
                assert sha(payload/binding["source"])==binding["source_sha256"]
                obj=payload/binding["object"]
                if name in generated: assert obj.is_file() and sha(obj)==generated[name]
                else: assert not obj.exists()
            expected={x["object"] for x in modules.values()}
            expected.update(bindings[name]["object"] for name in generated)
            assert {p.relative_to(payload).as_posix() for p in (payload/"lib").rglob("*.olean")}==expected
            for key,path in parent_paths.items(): assert sha(path)==parent_hashes[key]
        check_inputs()
        record.update(input_artifact_sha256=plan["artifact"]["sha256"],input_artifact_bytes=plan["artifact"]["bytes"],
          input_intake_receipt_sha256=sha(imported["intake_receipt"]),reused_source_object_pairs=124,
          verified_import_bindings=modules,new_source_bindings=plan["modules"],
          parent_graph_inputs=parent_hashes,source_plan_sha256=sha(plan_path))
        atomic(receipt,record)
        runtime=plan["runtime"]
        compiler=Path(query(["elan","which","lean"],repo/"lean",env))
        assert sha(compiler)==runtime["compiler_sha256"]
        checker_root=repo/"lean/.lake/lean4checker"
        if not(checker_root/".git").exists():
            assert not checker_root.exists(),"Unexpected non-repository checker cache."
            checker_root.parent.mkdir(parents=True,exist_ok=True)
            action=util.run("fetch-official-checker",["git","clone","--depth","1","--branch","v4.19.0",
              "https://github.com/leanprover/lean4checker",str(checker_root)],out,env,repo)
            record["actions"].append(action); atomic(receipt,record); assert action["status"]=="passed"
        assert query(["git","rev-parse","HEAD"],checker_root,env)==runtime["checker_commit"]
        assert query(["git","remote","get-url","origin"],checker_root,env).removesuffix(".git")=="https://github.com/leanprover/lean4checker"
        subprocess.run(["git","diff","--exit-code","HEAD","--"],cwd=checker_root,env=env,check=True)
        checker=checker_root/".lake/build/bin/lean4checker"
        if not checker.exists():
            action=util.run("build-official-checker-only",["lake","build","lean4checker"],out,env,checker_root)
            record["actions"].append(action); atomic(receipt,record); assert action["status"]=="passed"
        assert sha(checker)==runtime["checker_sha256"]
        subprocess.run(["git","diff","--exit-code","HEAD","--"],cwd=checker_root,env=env,check=True)
        env.update(LEAN_PATH=str(payload/"lib"),LEAN_SYSROOT=str(compiler.parent.parent))
        record.update(compiler_sha256=sha(compiler),checker_sha256=sha(checker),
          checker_commit=runtime["checker_commit"],compiler_version=query([str(compiler),"--version"],repo,env),
          python_version=sys.version,python_executable=sys.executable,python_sha256=sha(sys.executable))
        atomic(receipt,record)
        util.run_targets(config,out,payload,compiler,checker,env,receipt,record,generated,check_inputs)
        assert all(record["targets"][name]["status"]=="passed" for name in plan["target_order"])
        record["proof_gate_status"]="passed"; record["computation_status"]="preparation_pending"
        atomic(receipt,record)
        computations=out/"computation"; computations.mkdir()
        preparation_out=computations/"preparation"
        candidates=preparation_out/"candidates.json"
        check_inputs()
        record["computations"]["prepare"]={"invocation_started":True,
          "source_sha256":plan["prepare"]["sha256"],"parent_inputs":parent_hashes,
          "cpu_limit_seconds":120,"wall_limit_seconds":180}
        atomic(receipt,record)
        prep_result=computation("prepare",[sys.executable,"-B",str(inputs/Path(plan["prepare"]["path"]).name),
          str(parent_frames),str(parent_graph),str(preparation_out)],computations,env,repo,120,180,
          computations/"prepare.stdout.log")
        record["computations"]["prepare"]["outcome"]=prep_result
        atomic(receipt,record); assert prep_result["status"]=="passed"
        prep=json.loads((preparation_out/"preparation.json").read_text())
        candidate_data=json.loads(candidates.read_text())
        assert prep["status"]=="SAVED_PARENT_FIBER_PREPARATION_COMPLETE" and prep["query"]==QUERY
        assert prep["candidate_count"]==len(candidate_data["rows"])==78964
        assert candidate_data["depth"]==3 and candidate_data["query"]==QUERY
        assert prep["candidate_sha256"]==sha(candidates)
        assert prep["parent_frames_sha256"]==parent_hashes["frames"]
        assert prep["parent_result_sha256"]==parent_hashes["result"]
        assert prep["parent_manifest_sha256"]==parent_hashes["manifest"]
        for key in ("old_exporter_invoked","old_graph_reconstructed","old_scc_recomputed"):
            assert prep[key] is False
        record["candidate_sha256"]=sha(candidates)
        record["preparation_receipt_sha256"]=sha(preparation_out/"preparation.json")
        check_inputs(); atomic(receipt,record)
        exported_path=computations/"lift_export.json"
        record["computations"]["export"]={"invocation_started":True,
          "source_sha256":plan["exporter"]["sha256"],"candidate_sha256":sha(candidates),
          "cpu_limit_seconds":300,"wall_limit_seconds":360}
        record["computation_status"]="export_started"; atomic(receipt,record)
        export_result=computation("export",[str(compiler),"-j1","-DwarningAsError=true","--run",
          str(inputs/Path(plan["exporter"]["path"]).name),str(candidates)],
          computations,env,payload/"sources",300,360,exported_path)
        record["computations"]["export"]["outcome"]=export_result
        atomic(receipt,record); assert export_result["status"]=="passed"
        exported=json.loads(exported_path.read_text())
        assert exported["schema"]==1 and exported["depth"]==3
        assert exported["input_rows"]==len(exported["rows"])==78964
        assert len(exported["reference"])==304
        assert sha(candidates)==record["candidate_sha256"]
        record["exported_json_sha256"]=sha(exported_path)
        check_inputs(); atomic(receipt,record)
        graph_out=computations/"graph"; assert not graph_out.exists()
        assert sha(candidates)==record["candidate_sha256"]
        assert sha(exported_path)==record["exported_json_sha256"]
        record["computations"]["probe"]={"invocation_started":True,
          "source_sha256":plan["probe"]["sha256"],"candidate_sha256":sha(candidates),
          "export_sha256":sha(exported_path),"parent_inputs":parent_hashes,
          "cpu_limit_seconds":120,"wall_limit_seconds":180}
        record["computation_status"]="probe_started"; atomic(receipt,record)
        probe_result=computation("probe",[sys.executable,"-B",str(inputs/Path(plan["probe"]["path"]).name),
          str(candidates),str(exported_path),str(parent_frames),str(parent_graph),str(graph_out)],
          computations,env,repo,120,180,computations/"probe.stdout.log")
        record["computations"]["probe"]["outcome"]=probe_result
        atomic(receipt,record); assert probe_result["status"]=="passed"
        output_files=json.loads((graph_out/"files.json").read_text())
        assert set(output_files)=={p.name for p in graph_out.iterdir() if p.is_file() and p.name!="files.json"}
        for member,pin in output_files.items():
            assert Path(member).name==member
            path=graph_out/member
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size==pin["bytes"] and sha(path)==pin["sha256"]
        result=json.loads((graph_out/"result.json").read_text())
        assert result["status"]=="COMPUTATIONAL_LIFT_QUERY_COMPLETE_NOT_LEAN_CENSUS"
        assert result["query"]==QUERY and result["depth"]==3 and result["states_before"]==78964
        assert result["candidate_sha256"]==sha(candidates)==record["candidate_sha256"]
        assert result["export_sha256"]==sha(exported_path)==record["exported_json_sha256"]
        assert result["parent_frames_sha256"]==parent_hashes["frames"]
        assert result["parent_result_sha256"]==parent_hashes["result"]
        for key in ("old_exporter_invoked","old_graph_reconstructed","old_scc_recomputed"):
            assert result[key] is False
        check_inputs()
        assert sha(compiler)==runtime["compiler_sha256"] and sha(checker)==runtime["checker_sha256"]
        assert sha(archive)==plan["artifact"]["sha256"]
        record.update(status="passed",computation_status="COMPUTATIONAL_LIFT_QUERY_COMPLETE_NOT_LEAN_CENSUS",
          output_manifest_sha256=sha(graph_out/"files.json"),result_sha256=sha(graph_out/"result.json"),
          old_proofs_rebuilt=False,old_proofs_replayed=False,
          scope="Only the three new proof modules are Lean-verified here. The lifted graph and its saved-parent SCC filter remain computational evidence; no physical cap, universal finite census or P196 verdict is established.")
    except BaseException as error:
        record.update(status="failed",error=repr(error),traceback=traceback.format_exc())
        if any(t.get("status")=="failed" for t in record["targets"].values()):
            record["proof_gate_status"]="failed"
        if any(c.get("invocation_started") for c in record["computations"].values()):
            record["computation_status"]="failed_after_marked_invocation"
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
