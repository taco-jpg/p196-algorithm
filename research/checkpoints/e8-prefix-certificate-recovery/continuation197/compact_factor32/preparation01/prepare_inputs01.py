#!/usr/bin/env python3
"""One original Factor32 generation and one independent readback; no solver/Lean/map."""
import argparse, hashlib, json, os, pathlib, resource, shutil, signal
import subprocess, sys, time, traceback
CONTROL_PIN=json.loads(r'''{"git_blob":"a6f19a82a0bab2a112d9b0b2d9af9566b5dbd324","bytes":6928,"sha256":"2547e2dabfdc887032019ba9f41e1b806c66d619676182087452fb691f3441d8"}''')
STATIC_INPUTS=json.loads(r'''{"encoder":{"name":"local_factor_cnf.cjs","pin":{"git_blob":"29d6eed0150d687e2a05c0031798ee50e737d0b6","bytes":11072,"sha256":"40714144bcea78f56c7c5444e48fc4ba15d16186d59364e51fd0f69e9d7265c5"}},"validator":{"name":"local_factor_validate.py","pin":{"git_blob":"1fb1e8cd6454e6b00f1c52e57c75a07c77edf35b","bytes":30376,"sha256":"6600b1199add117d13d71a41653bbdc7a64175af0986aace9ee5f6c552258e02"}},"map_checker":{"name":"local_factor_original_map_check.cjs","pin":{"git_blob":"ce2e80d7f3e346e62d25a48f1d36045ddf2bf34a","bytes":5180,"sha256":"b5b695e899e68964834a2177af3bed403fc4e98cd33c4b691dab0d3c12599e7d"}},"renderer":{"name":"local_factor_certificate.py","pin":{"git_blob":"4570613d1c6c594098052ddf7ea68889c77b70a4","bytes":14944,"sha256":"3e48bbb85f014cd062ee55bcc90734671f1d504b08d0aa03bf6e9a2b5738173b"}},"config":{"name":"CONFIG.json","pin":{"git_blob":"e0304e9ea6d54e5c66b8f545cc46a656735257cf","bytes":420,"sha256":"f8060515a730d335610d35f27e2edbdd4e4f569f9917fbc7fb887a816303932f"}},"scope":{"name":"SCOPE.json","pin":{"git_blob":"e30d2f8f43db1837599df1e48be3ba0196ab3387","bytes":35125,"sha256":"60885db9047c315c7f08446d67c9f8330f1102eb1354657416a52c5549d6e596"}},"source_author":{"name":"SOURCE_AUTHOR.json","pin":{"git_blob":"f9ea5fed3e5559d71aa4534adbd361d8d4298644","bytes":278211,"sha256":"355553cd4da0479e2d7ed47882057f3cbf3d7e67f3be4d45132aad49f942c27b"}},"contract_template":{"name":"CONTRACT_TEMPLATE.json","pin":{"git_blob":"1f6fde3400213882fb260e638832e5ea57007883","bytes":7638,"sha256":"797344ce72529ab58c96d8b7960be3fcaa34760d8cafab40e63d7f3f350ddd0d"}},"recurrence_receipt":{"name":"RECURRENCE115_RECEIPT.json","pin":{"git_blob":"de2217a96873cdcf8bd6fd8a9851a219d3c508c7","bytes":34976,"sha256":"c4dd2cccd88fbae35e32d37f4d01d54726a9a8ac8b5974c6548d686ac6909bd4"}},"registry":{"name":"REGISTRY115.json","pin":{"git_blob":"7e31a29a329778d193a6198cf2704e63a601f4a6","bytes":13835,"sha256":"59848c8b12bf9e264949071754ba9935413c910d51b2b6847a131d46be41d025"}}}''')
ATTEMPT="r32-u0-t240-terminal12-family-local-factor-inputs-original01"
LIMITS={"cpus":1,"as_bytes":8589934592,"cpu_seconds":300,"wall_seconds":360,
        "node_heap_mib":2048,"max_cnf_bytes":104857600,"max_encoding_bytes":134217728,
        "max_runtime_binary_bytes":268435456,"runtime_probe_wall_seconds":10}
COUNTS={"maximum_wrapper_calls":1,"maximum_encoder_calls":1,"maximum_validator_calls":1,"maximum_runtime_version_calls":1,
        "maximum_solver_calls":0,"maximum_map_calls":0,"maximum_renderer_calls":0,"maximum_native_proof_calls":0}
def need(ok,message):
    if not ok:raise RuntimeError(message)
def bytes_pin(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
def file_pin(p):
    size=p.stat().st_size;g=hashlib.sha1(b"blob "+str(size).encode()+b"\0");s=hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b=f.read(1048576)
            if not b:break
            g.update(b);s.update(b)
    return {"git_blob":g.hexdigest(),"bytes":size,"sha256":s.hexdigest()}
def save(p,obj,exclusive=True):
    raw=(json.dumps(obj,indent=2,ensure_ascii=False)+"\n").encode()
    with p.open("xb" if exclusive else "wb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    need(p.read_bytes()==raw,"JSON full readback")
    return bytes_pin(raw)
def exact_copy(src,dst,expected):
    need(src.is_file() and not src.is_symlink(),"regular input")
    need(file_pin(src)==expected,"source pin "+str(src))
    dst.parent.mkdir(parents=True,exist_ok=True)
    with src.open("rb") as a,dst.open("xb") as b:shutil.copyfileobj(a,b,1048576);b.flush();os.fsync(b.fileno())
    need(file_pin(dst)==expected,"copied pin "+str(dst))

def valid_pin(p):
    return isinstance(p,dict) and set(p)=={"git_blob","bytes","sha256"} and type(p["bytes"]) is int and p["bytes"]>=0 and isinstance(p["git_blob"],str) and len(p["git_blob"])==40 and all(x in "0123456789abcdef" for x in p["git_blob"]) and isinstance(p["sha256"],str) and len(p["sha256"])==64 and all(x in "0123456789abcdef" for x in p["sha256"])
def sha40(x):
    return isinstance(x,str) and len(x)==40 and all(c in "0123456789abcdef" for c in x)
def restore_contract_template(qualified,template):
    need(qualified["status"]=="QUALIFIED_INPUT_SOURCE","qualified source contract")
    restored=json.loads(json.dumps(qualified));restored["status"]=template["status"]
    for key in ("source_peer","parent_commit","input_control"):restored["binding"][key]=template["binding"][key]
    need(restored==template,"only four allowed source-contract qualification leaves")
def artifact_chunks(path,out,tag):
    wanted=file_pin(path);rows=[];total=0
    g=hashlib.sha1(b"blob "+str(wanted["bytes"]).encode()+b"\0");s=hashlib.sha256()
    target=out/"chunks"/tag;target.mkdir(parents=True,exist_ok=False)
    with path.open("rb") as f:
        number=0
        while True:
            raw=f.read(1048576)
            if not raw:break
            number+=1;p=target/("part%04d.bin"%number)
            with p.open("xb") as h:h.write(raw);h.flush();os.fsync(h.fileno())
            need(p.read_bytes()==raw,"artifact chunk full readback")
            rows.append({"path":str(p.relative_to(out)),"offset":total,"pin":bytes_pin(raw)})
            total+=len(raw);g.update(raw);s.update(raw)
    need({"git_blob":g.hexdigest(),"bytes":total,"sha256":s.hexdigest()}==wanted,"artifact chunk concatenation")
    return {"path":str(path.relative_to(out)),"pin":wanted,"chunks":rows,"concatenation_verified":True}
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--packet",required=True);ap.add_argument("--root",required=True);args=ap.parse_args()
    packet=pathlib.Path(args.packet).resolve();root=pathlib.Path(args.root).resolve();root.mkdir(parents=True,exist_ok=True)
    if (root/"GENERATION_GUARD.json").exists() or (root/"outputs"/"RESULT.json").exists():
        raise SystemExit("Original Factor32 preparation already consumed; existing evidence unchanged")
    outputs=root/"outputs";outputs.mkdir(exist_ok=True);logs=outputs/"logs";logs.mkdir(exist_ok=True)
    result={"schema":"p196.local-factor.hosted-preparation-result.v1","status":"PREENTRY",
            "generation_attempt_id":ATTEMPT,"encoder_process_calls":0,"validator_process_calls":0,
            "runtime_version_process_calls":0,"encoder_calls":0,"validator_calls":0,
            "solver_calls":0,"map_calls":0,"renderer_calls":0,"native_proof_calls":0,"stages":[]}
    proc=None;opened=[];code=2;started_job=time.monotonic()
    def interrupted(signum,frame):raise InterruptedError("external signal "+str(signum))
    signal.signal(signal.SIGTERM,interrupted)
    try:
        need(CONTROL_PIN is not None,"HELD: Root control pin is unbound")
        raw=(packet/"CONTROL01.json").read_bytes();need(bytes_pin(raw)==CONTROL_PIN,"frozen Root control");control=json.loads(raw)
        need(control["schema"]=="p196.local-factor.hosted-input-preparation.v1" and control["status"]=="FROZEN_EXACT_FACTOR32_INPUT_GENERATION","held control status")
        need(control["generation_attempt_id"]==ATTEMPT and control["selected_case"]=={"depth":32,"u":0,"period":240,"initial_width":66,"width_schedule":[66,65,65,66]},"exact Factor32 scope")
        need(control["inputs"]==STATIC_INPUTS and control["generation_limits"]==LIMITS and control["call_limits"]==COUNTS,"source/limit/call bindings")
        need(control["artifact_outputs"]=={"generated_root":"p196-factor32-generated01","cnf":"outputs/data/INPUT.cnf","encoding":"outputs/data/ENCODING.json","encoder_result":"outputs/data/RESULT.json","readback":"outputs/READBACK.json","wrapper_result":"outputs/RESULT.json"},"physical output roles")
        need(control["generated_pins"]=={"cnf":None,"encoding":None,"readback":None,"counts":None,"artifact":None},"no invented generated outputs")
        need(sha40(control["preparation_parent"]) and valid_pin(control["source_peer"]) and valid_pin(control["budget_before"]),"held parent/peer/ledger")
        auth_raw=(root/"ENTRY_AUTHORIZATION.json").read_bytes();auth=json.loads(auth_raw)
        need(auth["schema"]=="p196.local-factor.preparation-entry-authorization.v1" and auth["status"]=="GRANTED_PREPARATION_ONLY" and auth["owner"]=="/root","held Root authorization")
        need(auth["generation_attempt_id"]==ATTEMPT and auth["control"]==CONTROL_PIN and auth["call_limits"]==COUNTS and auth["generation_limits"]==LIMITS,"authorization scope")
        need(auth["preparation_parent"]==control["preparation_parent"] and auth["source_peer"]==control["source_peer"] and auth["budget_before"]==control["budget_before"],"same parent/peer/ledger")
        need(auth["runner"]==file_pin(pathlib.Path(__file__).resolve()),"exact bound generation runner")
        need(valid_pin(auth["qualified_contract"]),"unbound qualified contract")
        budget_raw=(packet/"BUDGET_BEFORE.json").read_bytes();need(bytes_pin(budget_raw)==control["budget_before"],"original ledger bytes");budget=json.loads(budget_raw)
        need(budget["original_seconds"]==19800 and budget["reserved_unmeasured_seconds"]==1281,"original ledger/unknown hold retained")
        need(type(budget["next_remaining_seconds"]) is int and budget["next_remaining_seconds"]>0 and budget["active_original_reservations"]==[],"prior active original hold must be sealed")
        need(control["reserved_seconds"]==auth["reserved_seconds"]==budget["next_remaining_seconds"],"hold the actual remaining original allowance")
        need(control["job_ceiling_seconds"]=={"original":1500,"cleanup":600,"timestamp_quantization":1,"sum_without_queue_gaps":2101},"workflow ceiling binding")
        need(control["reserved_seconds"]>=2101,"remaining original allowance below job ceilings")
        peer_raw=(packet/"SOURCE_PEER.json").read_bytes();need(bytes_pin(peer_raw)==control["source_peer"],"exact closed peer file")
        for key,row in STATIC_INPUTS.items():exact_copy(packet/row["name"],root/"inputs"/row["name"],row["pin"])
        template=json.loads((root/"inputs"/"CONTRACT_TEMPLATE.json").read_text())
        qualified_raw=(packet/"QUALIFIED_CONTRACT.json").read_bytes();need(bytes_pin(qualified_raw)==auth["qualified_contract"],"qualified contract whole bytes")
        qualified=json.loads(qualified_raw);restore_contract_template(qualified,template)
        need(qualified["binding"]=={"scope_receipt":STATIC_INPUTS["scope"]["pin"],"source_peer":control["source_peer"],"parent_commit":control["preparation_parent"],"input_control":CONTROL_PIN},"qualified contract exact four leaves")
        need(qualified["configuration"]==STATIC_INPUTS["config"]["pin"],"qualified configuration")
        need(qualified["sources"]=={k:STATIC_INPUTS[v]["pin"] for k,v in (("encoder","encoder"),("validator","validator"),("renderer","renderer"),("mapChecker","map_checker"))},"qualified four-source set")
        config=json.loads((root/"inputs"/"CONFIG.json").read_text())
        need(config["depth"]==32 and config["u"]==0 and config["period"]==240 and config["attempt_id"]==ATTEMPT and config["scope_receipt"]==STATIC_INPUTS["scope"]["pin"],"selected configuration")
        for name,value in (("CONTROL.json",raw),("QUALIFIED_CONTRACT.json",qualified_raw),("BUDGET_BEFORE.json",budget_raw),("SOURCE_PEER.json",peer_raw)):
            with (root/name).open("xb") as h:h.write(value);h.flush();os.fsync(h.fileno())
            need((root/name).read_bytes()==value,"whole control copy "+name)
        need(shutil.disk_usage(root).free>=1073741824,"one GiB custody disk headroom")
        node=shutil.which("node");need(node is not None,"existing Node missing; no installation")
        node_path=pathlib.Path(node).resolve();python_path=pathlib.Path(sys.executable).resolve()
        for p in (node_path,python_path):
            need(p.is_file() and not p.is_symlink() and os.access(p,os.X_OK),"original existing runtime executable")
            need(p.stat().st_size<=LIMITS["max_runtime_binary_bytes"],"bounded runtime executable custody")
        runtime=root/"runtime";runtime.mkdir(exist_ok=False);node_pin=file_pin(node_path);python_pin=file_pin(python_path)
        exact_copy(node_path,runtime/"node.original",node_pin);exact_copy(python_path,runtime/"python.original",python_pin)
        (runtime/"node.original").chmod(0o444);(runtime/"python.original").chmod(0o444)
        cpu=min(os.sched_getaffinity(0))
        def child_limits():
            os.setsid();os.sched_setaffinity(0,{cpu})
            resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
            resource.setrlimit(resource.RLIMIT_CPU,(300,300))
            resource.setrlimit(resource.RLIMIT_FSIZE,(134217728,134217728))
        env={"PATH":"/usr/bin:/bin","LANG":"C.UTF-8","TZ":"UTC","UV_THREADPOOL_SIZE":"1"}
        pre={"schema":"p196.local-factor.generation-preentry.v1","generation_attempt_id":ATTEMPT,"control":CONTROL_PIN,
             "authorization":bytes_pin(auth_raw),"qualified_contract":bytes_pin(qualified_raw),"source_peer":control["source_peer"],
             "budget_before":control["budget_before"],"runner":file_pin(pathlib.Path(__file__).resolve()),
             "runtime":{"node":node_pin,"python":python_pin},"cpu":cpu,"environment":env,"credential_variables_forwarded":[],
             "limits":LIMITS,"call_limits":COUNTS,"solver_calls":0,"map_calls":0,"renderer_calls":0,"native_proof_calls":0,"parent_pid":os.getpid()}
        save(root/"PREENTRY.json",pre);save(root/"GENERATION_GUARD.json",{"status":"ALL_DATA_PROCESSES_RESERVED_ONCE_NO_RETRY","preentry":pre})
        def stage(name,command,wall,counter):
            nonlocal proc
            need(not (outputs/(name+"_PROCESS_RESERVED.json")).exists(),"stage already consumed")
            need(file_pin(node_path)==node_pin and file_pin(python_path)==python_pin,"runtime executable identity before stage")
            stdout_path=logs/(name+".stdout");stderr_path=logs/(name+".stderr")
            stdout=stdout_path.open("xb");stderr=stderr_path.open("xb");opened.extend([stdout,stderr]);start=time.monotonic()
            entry={"stage":name,"command":command,"cwd":str(root),"environment":env,"wall_limit_seconds":wall,
                   "limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":300,"file_size_bytes":134217728},
                   "process_spawn_reserved":True,"actual_function_entry":"UNOBSERVED_UNTIL_SUCCESS_OUTPUT"}
            save(outputs/(name+"_PROCESS_RESERVED.json"),entry)
            proc=subprocess.Popen(command,cwd=root,env=env,stdin=subprocess.DEVNULL,stdout=stdout,stderr=stderr,preexec_fn=child_limits)
            result[counter]+=1
            if name=="ENCODER":result["encoder_calls"]=None
            if name=="READBACK":result["validator_calls"]=None
            save(outputs/(name+"_PROCESS_ENTERED.json"),dict(entry,pid=proc.pid));interrupted_stage=None
            try:
                while proc.poll() is None:
                    if time.monotonic()>=start+wall:raise TimeoutError(name+" process wall limit")
                    time.sleep(0.2)
            except BaseException as error:
                interrupted_stage=error
                if proc.poll() is None:
                    try:os.killpg(proc.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    try:proc.wait(timeout=15)
                    except BaseException as cleanup:result["process_cleanup_error"]=repr(cleanup)
            finally:
                stdout.flush();os.fsync(stdout.fileno());stdout.close();stderr.flush();os.fsync(stderr.fileno());stderr.close()
                opened.remove(stdout);opened.remove(stderr)
                terminal={"stage":name,"command":command,"pid":proc.pid,"returncode":proc.returncode,"wall_seconds":time.monotonic()-start,
                          "stdout":file_pin(stdout_path),"stderr":file_pin(stderr_path),"maxrss_kib":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                          "status":"RETURNED" if interrupted_stage is None else "INTERRUPTED_UNKNOWN_NO_RETRY"}
                if interrupted_stage is not None:terminal["error"]=repr(interrupted_stage)
                save(outputs/(name+"_PROCESS_TERMINAL.json"),terminal);result["stages"].append(terminal)
            if interrupted_stage is not None:raise interrupted_stage
            need(proc.returncode==0,name+" original process failed")
            return terminal
        stage("NODE_VERSION",[str(node_path),"--version"],10,"runtime_version_process_calls")
        node_version=(logs/"NODE_VERSION.stdout").read_bytes();need(node_version.startswith(b"v") and len(node_version)<=4096,"original Node version output")
        save(root/"RUNTIME.json",{"schema":"p196.local-factor.runtime-custody.v1","node":{"path":str(node_path),"pin":node_pin,
             "version_stdout":file_pin(logs/"NODE_VERSION.stdout"),"version_stderr":file_pin(logs/"NODE_VERSION.stderr"),"copied_member":"runtime/node.original"},
             "python":{"path":str(python_path),"pin":python_pin,"version":sys.version,"implementation":sys.implementation.name,"copied_member":"runtime/python.original"},
             "binary_copies_full_readback":True,"runtime_downloads":0,"provider_downloads":0,"provider_calls":0})
        data=outputs/"data"
        encoder_command=[str(node_path),"--max-old-space-size=2048","--max-semi-space-size=16","--v8-pool-size=1",str(root/"inputs"/"local_factor_cnf.cjs"),str(root/"inputs"/"CONFIG.json"),str(data)]
        stage("ENCODER",encoder_command,360,"encoder_process_calls")
        generated=json.loads((data/"RESULT.json").read_text());encoding=json.loads((data/"ENCODING.json").read_text())
        need(generated["schema"]=="p196.local-factor.generation-result.v1" and generated["status"]=="GENERATED_AWAITING_INDEPENDENT_READBACK","original generation result")
        need(generated["attempt_id"]==ATTEMPT and generated["encoder_calls"]==1 and generated["solver_calls"]==0 and generated["native_calls"]==0,"observed successful encoder output");result["encoder_calls"]=1
        need((data/"INPUT.cnf").stat().st_size<=LIMITS["max_cnf_bytes"] and (data/"ENCODING.json").stat().st_size<=LIMITS["max_encoding_bytes"],"generated data byte ceilings")
        pins={"cnf":file_pin(data/"INPUT.cnf"),"encoding":file_pin(data/"ENCODING.json"),"config":file_pin(data/"CONFIG.json")}
        need(generated["files"]==pins and encoding["cnf"]==pins["cnf"] and pins["config"]==STATIC_INPUTS["config"]["pin"],"whole original generation files")
        validator_command=[str(python_path),"-I","-B",str(root/"inputs"/"local_factor_validate.py"),"readback",
            "--cnf",str(data/"INPUT.cnf"),"--encoding",str(data/"ENCODING.json"),"--config",str(data/"CONFIG.json"),
            "--contract",str(root/"QUALIFIED_CONTRACT.json"),"--encoder-source",str(root/"inputs"/"local_factor_cnf.cjs"),
            "--renderer-source",str(root/"inputs"/"local_factor_certificate.py"),"--map-checker-source",str(root/"inputs"/"local_factor_original_map_check.cjs"),
            "--out",str(outputs/"READBACK.json")]
        stage("READBACK",validator_command,360,"validator_process_calls");readback=json.loads((outputs/"READBACK.json").read_text())
        need(readback["schema"]=="p196.local-factor.readback.v1" and readback["status"]=="EXACT_ORIGINAL_STEP_FULL_PROFILE_CNF","independent reader status")
        need(readback["attempt_id"]==ATTEMPT and readback["contract"]==bytes_pin(qualified_raw) and readback["files"]==pins,"same exact original readback input")
        need(readback["counts"]==encoding["counts"]==generated["counts"],"original measured counts")
        need(readback["encoder_calls_in_readback"]==0 and readback["solver_calls"]==0 and readback["native_calls"]==0,"readback scope")
        need(readback["sourceFiles"]==qualified["sources"] and readback["sourcePins"]==qualified["suppliers"],"complete source closure");result["validator_calls"]=1
        need(file_pin(node_path)==node_pin and file_pin(python_path)==python_pin,"unchanged original runtime binaries")
        custody=[artifact_chunks(data/"INPUT.cnf",outputs,"cnf"),artifact_chunks(data/"ENCODING.json",outputs,"encoding")]
        custody_pin=save(outputs/"DATA_CUSTODY.json",{"schema":"p196.local-factor.data-custody.v1",
            "status":"EXACT_ORIGINAL_ARTIFACT_BYTES_NOT_CREATED_AS_ORDINARY_GIT_BLOBS","files":custody,"ordinary_git_creation":False,
            "logical_git_ids_must_not_be_fetched_as_existing_blobs":True,"whole_cnf_readback":True,"whole_encoding_readback":True})
        preparation={"schema":"p196.local-factor.preparation.v1","status":"PREPARED_EXACT_LOCAL_FACTOR_INPUTS_NO_SOLVER",
            "generation_attempt_id":ATTEMPT,"control":CONTROL_PIN,"authorization":bytes_pin(auth_raw),"qualified_contract":bytes_pin(qualified_raw),
            "source_peer":control["source_peer"],"budget_before":control["budget_before"],"configuration":config,"input_files":pins,
            "original_encoder_result":file_pin(data/"RESULT.json"),"readback":file_pin(outputs/"READBACK.json"),"custody":custody_pin,
            "counts":encoding["counts"],"source_files":STATIC_INPUTS,"encoder_calls":1,"validator_calls":1,"runtime_version_process_calls":1,
            "solver_calls":0,"map_calls":0,"renderer_calls":0,"native_proof_calls":0,"runtime":file_pin(root/"RUNTIME.json"),
            "stages":result["stages"],"all_text_exports_required":True}
        prep_pin=save(outputs/"PREPARATION.json",preparation)
        result.update(status="PREPARED_EXACT_LOCAL_FACTOR_INPUTS_NO_SOLVER",preparation=prep_pin,input_files=pins,readback=preparation["readback"],counts=encoding["counts"],custody=custody_pin);code=0
    except BaseException as exc:
        result.update(status="UNKNOWN_PREPARATION_NO_SOLVER_NO_RETRY",error_type=type(exc).__name__,error=str(exc),traceback=traceback.format_exc())
        if proc is not None and proc.poll() is None:
            try:os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            try:proc.wait(timeout=15)
            except BaseException as cleanup:result["cleanup_error"]=repr(cleanup)
        if proc is not None:result["last_process_returncode"]=proc.returncode
        code=2
    finally:
        for f in opened:
            try:f.flush();os.fsync(f.fileno());f.close()
            except BaseException:pass
        result["wrapper_wall_seconds"]=time.monotonic()-started_job
        try:
            save(outputs/"RESULT.json",result)
            manifest={"schema":"p196.local-factor.original-output-manifest.v1","status":"COMPLETE_ORIGINAL_FILES","root":str(root),"files":[],"solver_calls":0,"native_proof_calls":0}
            for p in sorted(root.rglob("*")):
                if p.is_file() and not p.is_symlink() and p.name!="OUTPUT_MANIFEST.json":
                    manifest["files"].append({"path":str(p.relative_to(root)),"pin":file_pin(p)})
            save(outputs/"OUTPUT_MANIFEST.json",manifest)
        except BaseException as exc:
            result.update(status="UNKNOWN_EXPORT_FAILURE_NO_SOLVER_NO_RETRY",export_error=repr(exc))
            try:save(outputs/"RESULT.json",result,False)
            except BaseException:pass
            code=2
        print(json.dumps(result,ensure_ascii=False),flush=True)
    return code
if __name__=="__main__":raise SystemExit(main())
