#!/usr/bin/env python3
"""Restore 208 exact accepted pairs and invoke one fresh actual196 history group once."""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, os, shutil, stat, subprocess, sys, time, traceback
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
BRANCH="research/2fda-hosted-actual196-a0-history21"
GROUPS={"a0":(11,25),"b":(21,53)}
CS="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
KC="e11f65c651edd58d68ba260015d2bfde5102cd7f"
US="3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
CONTROLLER="44ad2f54257a73a3ed8dff88f8d523e95ae45c91000fd198d9d26d39024c6e5e"
REGISTRY="9ec5e570ae4de5e5d54c5e86499c9bb1b0e8a94c477e4e7c2ccb73fb156b6ce7"
MIN_INITIAL_FREE=4*1024**3

def sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):h.update(b)
    return h.hexdigest()
def safe(value):
    p=PurePosixPath(value)
    assert value and not p.is_absolute() and ".." not in p.parts and "\\" not in value
    assert p.as_posix()==value
    return p
def atomic(path,value):
    path=Path(path);temp=path.with_name(path.name+".tmp")
    temp.write_text(json.dumps(value,indent=2)+"\n");temp.replace(path)
def query(command,cwd):
    return subprocess.check_output(command,cwd=cwd,text=True).strip()
def import_pinned(name,path,wanted):
    assert sha(path)==wanted
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module

def assemble_source_cut(pins,controls,plan):
    """Assemble the complete readonly source-cut dictionary from two physical literal parts."""
    cut_name="SOURCE_CUT.json"
    transport_name="SOURCE_CUT_TRANSPORT.json"
    wanted=plan["source_cut"]
    transport_pin={k:pins["controls"][transport_name][k] for k in ("blob","sha256","bytes")}
    assert cut_name not in pins["controls"]
    assert wanted["bytes"]==2117603 and len(wanted["sha256"])==64
    assert transport_pin=={k:pins["controls"][transport_name][k] for k in ("blob","sha256","bytes")}
    def checked_control(name,pin):
        path=controls/safe(name)
        assert name in pins["controls"]
        assert pin=={k:pins["controls"][name][k] for k in ("blob","sha256","bytes")}
        before=path.lstat()
        assert stat.S_ISREG(before.st_mode) and not path.is_symlink()
        assert stat.S_IMODE(before.st_mode)==0o444 and before.st_nlink==1
        data=path.read_bytes();after=path.lstat()
        assert (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_mode)==(
            after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_mode)
        assert len(data)==pin["bytes"] and hashlib.sha256(data).hexdigest()==pin["sha256"]
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==pin["blob"]
        assert plan["control_hashes"][name]==pin["sha256"]
        return data
    transport_raw=checked_control(transport_name,transport_pin)
    transport=json.loads(transport_raw)
    assert transport["schema"]=="P196_HISTORY21_COMPLETE_SOURCECUT_TEXT_TRANSPORT_V1"
    assert transport["logical_source_cut"]==wanted
    assert transport["logical_source_cut_standalone_git_publication_claimed"] is False
    assert transport["logical_source_cut_not_a_fetch_target"] is True
    assert transport["original_runtime_fetch_bound_unchanged"]==2097152
    assert transport["Python_invocations"]==transport["proof_invocations"]==transport["raw_member_decodes"]==0
    assert type(transport["parts"]) is list and len(transport["parts"])==2
    chunks=[];source_controls=[transport_name];end_utf16=0
    for index,item in enumerate(transport["parts"]):
        assert type(item["ordinal"]) is int and item["ordinal"]==index
        assert item["start_utf16"]==end_utf16 and item["end_utf16_exclusive"]>end_utf16
        name="SOURCE_CUT_PART"+str(index).zfill(2)+".utf8.txt"
        data=checked_control(name,{k:item[k] for k in ("blob","sha256","bytes")})
        assert 0<len(data)<=transport["maximum_part_bytes"]==1200000
        assert len(data.decode("utf-8").encode("utf-16-le"))//2==item["end_utf16_exclusive"]-end_utf16
        end_utf16=item["end_utf16_exclusive"];chunks.append(data);source_controls.append(name)
    raw=b"".join(chunks)
    assert len(raw)==wanted["bytes"] and hashlib.sha256(raw).hexdigest()==wanted["sha256"]
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==wanted["blob"]
    source_cut=json.loads(raw)
    assert type(source_cut) is dict
    assert source_cut["schema"]=="P196_HISTORY21_COMPLETE_SOURCE_CUT_V1"
    assert source_cut["counts"]["input_pairs"]==208 and source_cut["counts"]["input_members"]==416
    assert source_cut["counts"]["input_raw_bytes"]==170583894
    assert source_cut["counts"]["targets"]==32 and source_cut["counts"]["prints"]==78
    assert source_cut["counts"]["source_bytes"]==1641054
    assert source_cut["source_selection"]==plan["current_source_selection"]
    assert source_cut["group_orders"][plan["group"]]==plan["target_order"]
    assert all(source_cut["targets"][name]==plan["targets"][name] for name in plan["target_order"])
    assert plan["control_hashes"][cut_name]==wanted["sha256"]
    target=controls/cut_name
    assert not target.exists() and not target.is_symlink()
    with target.open("xb") as stream:stream.write(raw)
    target.chmod(0o444);current=target.lstat()
    assert stat.S_ISREG(current.st_mode) and not target.is_symlink()
    assert stat.S_IMODE(current.st_mode)==0o444 and current.st_nlink==1
    assert target.read_bytes()==raw and sha(target)==wanted["sha256"]
    assert checked_control(transport_name,transport_pin)==transport_raw
    for index,item in enumerate(transport["parts"]):
        assert checked_control(source_controls[index+1],{k:item[k] for k in ("blob","sha256","bytes")})==chunks[index]
    actual={p.relative_to(controls).as_posix() for p in controls.rglob("*") if p.is_file()}
    assert actual==set(pins["controls"])|{cut_name}
    return {"status":"EXACT_READONLY_SOURCECUT_ASSEMBLED_FROM_PHYSICAL_UTF8_CONTROLS",
            "source_cut":wanted,"source_controls":source_controls,"parts":2,
            "member_decodes":0,"proof_invocations":0}

def assemble_restoration_manifest(pins,controls,plan):
    """Assemble the exact readonly UTF8 manifest from its two physical controls."""
    manifest_name="actual196_history208_manifest.json"
    transport_name="actual196_history208_manifest_transport.json"
    wanted=pins["restoration_manifest"]
    transport_pin=pins["restoration_manifest_transport"]
    assert manifest_name not in pins["controls"]
    assert wanted["bytes"]==2395451 and len(wanted["sha256"])==64
    assert transport_pin=={k:pins["controls"][transport_name][k] for k in ("blob","sha256","bytes")}
    def checked_control(name,pin):
        path=controls/safe(name)
        assert name in pins["controls"]
        assert pin=={k:pins["controls"][name][k] for k in ("blob","sha256","bytes")}
        before=path.lstat()
        assert stat.S_ISREG(before.st_mode) and not path.is_symlink()
        assert stat.S_IMODE(before.st_mode)==0o444 and before.st_nlink==1
        data=path.read_bytes();after=path.lstat()
        assert (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_mode)==(
            after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_mode)
        assert len(data)==pin["bytes"] and hashlib.sha256(data).hexdigest()==pin["sha256"]
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==pin["blob"]
        assert plan["control_hashes"][name]==pin["sha256"]
        return data
    transport_raw=checked_control(transport_name,transport_pin)
    transport=json.loads(transport_raw)
    assert transport["schema"]=="P196_HISTORY21_FIXED208_RESTORATION_MANIFEST_TEXT_TRANSPORT_V1"
    assert transport["logical_manifest"]==wanted
    assert transport["logical_manifest_standalone_git_publication_claimed"] is False
    assert transport["logical_manifest_not_a_fetch_target"] is True
    assert transport["original_runtime_fetch_bound_unchanged"]==2097152
    assert transport["Python_invocations"]==transport["hydration_invocations"]==transport["raw_member_decodes"]==0
    assert type(transport["parts"]) is list and len(transport["parts"])==2
    chunks=[];source_controls=[transport_name];end_utf16=0
    for index,item in enumerate(transport["parts"]):
        assert type(item["ordinal"]) is int and item["ordinal"]==index
        assert item["start_utf16"]==end_utf16 and item["end_utf16_exclusive"]>end_utf16
        name="actual196_history208_manifest_part"+str(index).zfill(2)+".utf8.txt"
        data=checked_control(name,{k:item[k] for k in ("blob","sha256","bytes")})
        assert 0<len(data)<=transport["maximum_part_bytes"]==1200000
        assert len(data.decode("utf-8").encode("utf-16-le"))//2==item["end_utf16_exclusive"]-end_utf16
        end_utf16=item["end_utf16_exclusive"];chunks.append(data);source_controls.append(name)
    raw=b"".join(chunks)
    assert len(raw)==wanted["bytes"] and hashlib.sha256(raw).hexdigest()==wanted["sha256"]
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==wanted["blob"]
    manifest=json.loads(raw)
    assert type(manifest) is dict
    assert manifest["schema"]=="p196.actual196-a0-history208.restoration-manifest.v1"
    assert manifest["input_pairs"]==208 and manifest["input_members"]==416
    assert manifest["input_raw_bytes"]==170583894
    assert plan["control_hashes"][manifest_name]==wanted["sha256"]
    target=controls/manifest_name
    assert not target.exists() and not target.is_symlink()
    with target.open("xb") as stream:stream.write(raw)
    target.chmod(0o444);current=target.lstat()
    assert stat.S_ISREG(current.st_mode) and not target.is_symlink()
    assert stat.S_IMODE(current.st_mode)==0o444 and current.st_nlink==1
    assert target.read_bytes()==raw and sha(target)==wanted["sha256"]
    assert checked_control(transport_name,transport_pin)==transport_raw
    for index,item in enumerate(transport["parts"]):
        assert checked_control(source_controls[index+1],{k:item[k] for k in ("blob","sha256","bytes")})==chunks[index]
    actual={p.relative_to(controls).as_posix() for p in controls.rglob("*") if p.is_file()}
    assert actual==set(pins["controls"])|{manifest_name,"SOURCE_CUT.json"}
    return {"status":"EXACT_READONLY_MANIFEST_ASSEMBLED_FROM_PHYSICAL_UTF8_CONTROLS",
            "manifest":wanted,"source_controls":source_controls,"parts":2,
            "member_decodes":0,"proof_invocations":0}

def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    assert len(sys.argv)==2 and sys.argv[1] in GROUPS
    group=sys.argv[1]
    assert os.environ["GITHUB_REF_NAME"]==BRANCH and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
    assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
    repo=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    assert ROOT==repo/"research/ci/2fda_hosted_actual196_a0_history21"
    pins_path=ROOT/"hosted_pins.json"
    assert sha(pins_path)==os.environ["HOSTED_PINS_SHA256"]
    pins=json.loads(pins_path.read_bytes())
    assert pins["schema"]=="p196.hosted-actual196-a0-history21.wrapper-pins.v1"
    assert pins["branch"]==BRANCH and pins["dependency_pairs"]==208
    assert pins["groups"]=={k:list(v) for k,v in GROUPS.items()}
    assert pins["new_targets"]==32 and pins["endpoint_symbols"]==78
    assert pins["controller_sha256"]==CONTROLLER and pins["utility_sha256"]==US
    assert pins["registry_sha256"]==REGISTRY
    assert sha(__file__)==pins["bootstrap_sha256"]
    assert sha(ROOT/"hydrate_actual196_history208.py")==pins["hydrator_sha256"]
    assert sha(ROOT/"collect.py")==pins["collector_sha256"]
    assert os.environ["PINS_SHA256"]==pins["plans"][group]["sha256"]
    report_prefix=safe(pins["report_prefix"])
    assert report_prefix.parts[:2]==("reports","research")
    report_relative=(report_prefix/(os.environ["GITHUB_RUN_ID"]+"_"+os.environ["GITHUB_RUN_ATTEMPT"])/group).as_posix()
    assert os.environ["REPORT_RELATIVE_PATH"]==report_relative
    host=Path(os.environ["RUNNER_TEMP"]).resolve()/"p196-hosted-actual196-a0-history21"
    assert not host.is_relative_to(Path("/dev/shm"))
    assert not host.exists() and not host.is_symlink()
    assert shutil.disk_usage(host.parent).free>=MIN_INITIAL_FREE
    host.mkdir();(host/"outputs").mkdir()
    receipt=host/("bootstrap-result-"+group+".json")
    record={"schema":"p196.hosted-actual196-a0-history21.actual-bootstrap.v1",
            "status":"preparing","group":group,"source_commit":os.environ["GITHUB_SHA"],
            "run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
            "branch":BRANCH,"dependency_pairs":208,"gate_invoked":False,
            "old_native_controller_invoked":False,"accepted_proofs_rebuilt":False,
            "original_native03_outputs_recreated":False,"original_outcomes_changed":False,
            "bootstrap_sha256":sha(__file__),"hosted_pins_sha256":sha(pins_path),
            "initial_free_bytes":shutil.disk_usage(host).free,
            "minimum_initial_free_bytes":MIN_INITIAL_FREE,"actions":[]}
    atomic(receipt,record)
    try:
        controls=host/"controls";controls.mkdir()
        payload_root=ROOT/"control_payload"
        actual={p.relative_to(payload_root).as_posix() for p in payload_root.rglob("*") if p.is_file()}
        assert actual==set(pins["controls"])
        for relative,binding in pins["controls"].items():
            rel=safe(relative);original=payload_root/rel
            assert original.is_file() and not original.is_symlink()
            data=original.read_bytes()
            assert len(data)==binding["bytes"] and hashlib.sha256(data).hexdigest()==binding["sha256"]
            target=controls/rel;target.parent.mkdir(parents=True,exist_ok=True)
            assert not target.exists() and not target.is_symlink()
            with target.open("xb") as f:f.write(data)
            target.chmod(0o444)
            assert target.stat().st_nlink==1 and stat.S_IMODE(target.stat().st_mode)==0o444
            assert sha(target)==binding["sha256"]
        assert sha(controls/"strict_registry_gate.py")==CONTROLLER
        assert sha(controls/"utility.py")==US
        assert sha(controls/"ACCEPTED_PAIR_REGISTRY.json")==REGISTRY
        names=set()
        for key,count in GROUPS.items():
            pp=controls/"plans"/(key+".json")
            assert sha(pp)==pins["plans"][key]["sha256"]
            p=json.loads(pp.read_bytes())
            assert p["group"]==key and len(p["modules"])==208
            assert len(p["target_order"])==len(p["targets"])==count[0]
            assert sum(len(t["endpoints"]) for t in p["targets"].values())==count[1]
            assert not names.intersection(p["targets"]);names.update(p["targets"])
        assert len(names)==32
        plan_path=controls/"plans"/(group+".json");plan=json.loads(plan_path.read_bytes())
        record["source_cut_assembly"]=assemble_source_cut(pins,controls,plan)
        atomic(receipt,record)
        record["manifest_assembly"]=assemble_restoration_manifest(pins,controls,plan)
        atomic(receipt,record)
        hydrator=import_pinned("actual196_history208_data_hydrator",
                              ROOT/"hydrate_actual196_history208.py",pins["hydrator_sha256"])
        assert sha(controls/"actual196_history208_manifest.json")==pins["restoration_manifest"]["sha256"]
        result=hydrator.hydrate(controls/"actual196_history208_manifest.json",
                                controls/"ACCEPTED_PAIR_REGISTRY.json",
                                host/"accepted_inputs",host/"hydration-receipt.json")
        assert result["dependency_pairs"]==208
        assert len(result["members"])==result["member_count"]==416
        assert result["raw_member_bytes"]==170583894
        assert result["manifest_sha256"]==pins["restoration_manifest"]["sha256"]
        assert result["registry_sha256"]==REGISTRY
        assert result["proof_invocations"]==result["accepted_proof_rebuilds"]==0
        assert result["transport_policy"]=="SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_ONLY"
        assert result["transport_retry_elapsed_budget_seconds"]==300 and result["transport_maximum_retries"]==3
        assert type(result["transport_retries_started"]) is int and 0<=result["transport_retries_started"]<=3
        assert type(result["transport_diagnostics"]) is list and len(result["transport_diagnostics"])<=4
        record.update(dependency_transport_policy=result["transport_policy"],
                      dependency_transport_retries_started=result["transport_retries_started"],
                      dependency_transport_diagnostics=result["transport_diagnostics"])
        record.update(status="original_accepted208_dependencies_restored",
                      hydration_receipt_sha256=sha(host/"hydration-receipt.json"),
                      restoration_manifest_sha256=result["manifest_sha256"],
                      restored_original_dependency_pairs=208,
                      restored_input_members=416,restored_raw_bytes=170583894,
                      new_mathematical_admissions=0)
        atomic(receipt,record)
        utility=import_pinned("actual196_a0_history21_unchanged_strict_utility",controls/"utility.py",US)
        cpu=min(os.sched_getaffinity(0));os.sched_setaffinity(0,{cpu})
        env=dict(os.environ,LEAN_NUM_THREADS="1")
        compiler=Path(query(["elan","which","lean"],repo/"lean"));assert sha(compiler)==CS
        checker_root=repo/"lean/.lake/lean4checker"
        if not (checker_root/".git").exists():
            assert not checker_root.exists()
            checker_root.parent.mkdir(parents=True,exist_ok=True)
            action=utility.run("fetch-official-checker",
                ["git","clone","--depth","1","--branch","v4.19.0",
                 "https://github.com/leanprover/lean4checker",str(checker_root)],host,env,repo)
            record["actions"].append(action);atomic(receipt,record)
            assert action["status"]=="passed"
        assert query(["git","rev-parse","HEAD"],checker_root)==KC
        assert query(["git","remote","get-url","origin"],checker_root).removesuffix(".git")==(
            "https://github.com/leanprover/lean4checker")
        subprocess.run(["git","diff","--exit-code","HEAD","--"],cwd=checker_root,check=True)
        checker=checker_root/".lake/build/bin/lean4checker"
        if not checker.exists():
            action=utility.run("build-official-checker-only",
                               ["lake","build","lean4checker"],host,env,checker_root)
            record["actions"].append(action);atomic(receipt,record)
            assert action["status"]=="passed"
        assert sha(checker)==KS
        runtime=host/"runtime";runtime.mkdir()
        (runtime/"lean-4.19.0-linux").symlink_to(compiler.parent.parent,target_is_directory=True)
        (runtime/"lean4checker").symlink_to(checker_root,target_is_directory=True)
        assert sha(host/safe(plan["compiler_path"]))==CS
        assert sha(host/safe(plan["checker_path"]))==KS
        gate_output=host/safe(plan["output_path"])
        assert gate_output.parent==host/"outputs" and not gate_output.exists()
        assert shutil.disk_usage(host).free>=4*170583894+64*1024**2
        env.update(PINS_SHA256=pins["plans"][group]["sha256"],LEAN_NUM_THREADS="1")
        intent=host/("gate-invocation-intent-"+group+".json")
        with intent.open("x") as f:
            json.dump({"group":group,"controller_sha256":CONTROLLER,
                       "plan_sha256":env["PINS_SHA256"],"output_path":str(gate_output),
                       "source_commit":os.environ["GITHUB_SHA"],"fresh_invocation":True},f,indent=2)
            f.write("\n")
        command=[sys.executable,str(controls/"strict_registry_gate.py"),group]
        record.update(status="fresh_group_running",gate_invoked=True,
                      invocation_count=1,source_plan_sha256=env["PINS_SHA256"],
                      controller_sha256=CONTROLLER,compiler_sha256=CS,checker_sha256=KS,
                      checker_commit=KC,command=command,output_path=str(gate_output),
                      cpu_affinity=list(os.sched_getaffinity(0)))
        atomic(receipt,record)
        start=time.monotonic();log_path=host/("driver-"+group+".log")
        with log_path.open("x") as log:
            process=subprocess.run(command,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT)
        driver={"schema":"p196.hosted-actual196-a0-history21.original-process-result.v1",
                "group":group,"returncode":process.returncode,
                "wall_seconds":time.monotonic()-start,"command":command,
                "source_commit":os.environ["GITHUB_SHA"],"controller_sha256":CONTROLLER,
                "source_plan_sha256":env["PINS_SHA256"],"log_sha256":sha(log_path),
                "gate_invocation_count":1,"old_native_attempt_reinvoked":False}
        master=gate_output/"strict-object-verification.json"
        if master.is_file():driver["original_master_sha256"]=sha(master)
        atomic(host/("driver-result-"+group+".json"),driver)
        record.update(status="fresh_group_process_collected",returncode=process.returncode,
                      driver_result_sha256=sha(host/("driver-result-"+group+".json")))
        atomic(receipt,record)
        assert process.returncode==0,"The fresh group did not pass; preserve its original evidence."
        assert master.is_file() and json.loads(master.read_bytes())["status"]=="passed"
        assert sha(__file__)==pins["bootstrap_sha256"] and sha(pins_path)==os.environ["HOSTED_PINS_SHA256"]
        assert sha(controls/"strict_registry_gate.py")==CONTROLLER and sha(controls/"utility.py")==US
        record.update(status="fresh_group_passed_no_root_acceptance",root_acceptance_claimed=False)
    except BaseException as error:
        record.update(status="failed",error=repr(error),traceback=traceback.format_exc())
        raise
    finally:atomic(receipt,record)

if __name__=="__main__":
    main()
