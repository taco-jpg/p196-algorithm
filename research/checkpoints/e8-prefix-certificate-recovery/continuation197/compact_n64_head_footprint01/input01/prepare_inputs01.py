#!/usr/bin/env python3
"""One distinct hosted n64 exact-head input preparation; no SAT solver or Lean process."""
import argparse, hashlib, json, os, pathlib, resource, shutil, signal
import subprocess, sys, time, traceback
CONTROL_PIN={"git_blob":"1be0c5263abb38cb10aeaa3bd1a0961639409186","bytes":10923,"sha256":"d8507dd4fa4762aec4eed8f95be0a1988a35918456dc9753ea5ebb74aab1c5a8"}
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
def verify_generated(out,control):
    prep_path=out/"PREPARATION.json";prep=json.loads(prep_path.read_text());z=prep["generated_instance"]
    need(prep["schema"]=="p196.n64-exact-head.preparation01.v1","preparation schema")
    need(prep["generation_attempt_id"]==control["generation_attempt_id"] and prep["solver_attempt_id"]==control["solver_attempt_id"],"attempt bindings")
    need(prep["encoder_calls"]==1 and prep["solver_calls"]==0 and prep["native_proof_calls"]==0,"call counts")
    need(prep["selected_call"]=={"n":64,"u":0,"laps":6,"selectMassThreeCycle":False},"selected call")
    need(z["initialHalf"]==[[2+5*i+j for j in range(5)] for i in range(32)],"initial IDs")
    need(len(z["lapHalves"])==7 and all(len(h)==32 and all(len(b)==5 for b in h) for h in z["lapHalves"]),"checkpoint shape")
    need(z["lapHalves"][0]==z["initialHalf"],"initial checkpoint")
    need(z["selectedFilters"]==[] and z["positive_filters"]==control["positive_filters"]==[],"all mass/no selected branch filter")
    need(z["checkpoints"]==[0,80,160,240,320,400,480],"seven checkpoints")
    need(len(z["stageMeta"])==480 and all(s["t"]==i and s["width"]==[63,63,64,64][i%4] for i,s in enumerate(z["stageMeta"])),"widths")
    need(z["closure_kind"]==control["closure"]["kind"]=="selected_return_to_initial_lap_boundary" and z["hard_final_equality"] is False,"closure contract")
    prior=control["original_complete_prefix"];hc=z["head_constraints"]
    spec_raw=(out.parent/"inputs"/control["inputs"]["head_metadata"]["name"]).read_bytes()
    need(bytes_pin(spec_raw)==control["inputs"]["head_metadata"]["pin"],"exact head specification file")
    spec=json.loads(spec_raw)
    need(prep["head_specification"]==hc["specification"]==control["inputs"]["head_metadata"]["pin"],"head specification bindings")
    need(spec["canonical_source_pin"]==control["inputs"]["encoder_selected"]["pin"],"head encoder binding")
    need(hc["canonical_heads"]==spec["canonical_heads"] and hc["allowed_heads"]==spec["allowed_heads"] and len(hc["allowed_heads"])==80,"all80 allowed head rows")
    variables=z["variables"];base_variables=z["transition_variables"];base_count=z["transition_clauses"]
    original_count=prior["clauses"]
    need(variables==prior["variables"]==799139 and original_count==2746358,"exact original complete boundary")
    need(z["original_complete_prefix_variables"]==variables and z["original_complete_prefix_clauses"]==original_count,"original complete boundary fields")
    need(hc["start"]=={"variables":variables,"clauses":original_count} and hc["end"]=={"variables":variables,"clauses":z["clauses"]},"head boundary and no new variables")
    need(hc["extra_sat_variables"]==0 and hc["original_prefix_verified_before_suffix"] is True,"head-only construction")

    need(type(base_variables) is int and base_variables>=161 and variables==base_variables+6,"six fresh selector variables")
    need(type(base_count) is int and 0<base_count<=z["clauses"],"transition clause boundary")
    need(z["stageMeta"][-1]["variables"]==base_variables and z["stageMeta"][-1]["clauses"]==base_count,"last transition boundary")
    selectors=[{"k":k,"selector":base_variables+k} for k in range(1,7)]
    need(z["returnSelectors"]==selectors and z["return_selector_clause"]==[r["selector"] for r in selectors],"return selector identities")
    for group in z["lapHalves"]:
        for bits in group:need(all(type(v) is int and v and abs(v)<=base_variables for v in bits),"signed checkpoint")
    application=[]
    def app_clause(c):
        xs=list(dict.fromkeys(c))
        if 1 in xs or any(-v in xs for v in xs):return
        application.append([v for v in xs if v!=-1])
    for r in selectors:
        for i in range(32):
            for j in range(5):
                a=z["initialHalf"][i][j];b=z["lapHalves"][r["k"]][i][j];v=r["selector"]
                app_clause([-v,-a,b]);app_clause([-v,a,-b])
    app_clause([r["selector"] for r in selectors])
    need(z["application_clauses"]==application and original_count==base_count+len(application),"unchanged complete return-selector suffix")
    need(base_variables==prior["transition_variables"] and base_count==prior["transition_clauses"] and selectors==prior["returnSelectors"],"original prefix variable identities")
    obs=hc["observations"]
    need(len(obs)==480 and all(type(r["t"]) is int and r["t"]==t and len(r["bits"])==5 and all(type(v) is int and v and abs(v)<=base_variables for v in r["bits"]) for t,r in enumerate(obs)),"signed480 pre-step head rows")
    for j in range(6):need(obs[80*j]["bits"]==z["lapHalves"][j][0],"original lap head join")
    head_application=[]
    def head_clause(c):
        xs=list(dict.fromkeys(c))
        if 1 in xs or any(-v in xs for v in xs):return
        head_application.append([v for v in xs if v!=-1])
    offered=0
    for r in obs:
        allowed=spec["allowed_heads"][r["t"]%80];bits=r["bits"]
        need(len(allowed) in (1,2) and all(type(v) is int and 0<=v<=18 for v in allowed),"allowed head domain")
        if len(allowed)==1:
            for j in range(5):
                offered+=1;head_clause([bits[j] if allowed[0]&(1<<j) else -bits[j]])
        else:
            for value in range(32):
                if value in allowed:continue
                offered+=1;head_clause([-lit if value&(1<<j) else lit for j,lit in enumerate(bits)])
    head_raw="".join(" ".join(map(str,row))+" 0\n" for row in head_application).encode("ascii")
    head_pin=bytes_pin(head_raw)
    need(offered==hc["offered_clause_calls"]==3000 and hc["clauses"]==head_application and hc["clause_count"]==len(head_application),"complete observed head clause metadata")
    need(head_pin==hc["clause_body_pin"] and z["clauses"]==original_count+len(head_application),"head-only suffix and body pin")

    source_ports=(out.parent/"inputs"/"PORTS.json").read_bytes()
    need(bytes_pin(source_ports)==control["inputs"]["ports"]["pin"],"port pin")
    need(prep["original_donor_binding"]["selected_ports"]==json.loads(source_ports),"port data")
    need(prep["encoder"]==control["inputs"]["encoder_selected"]["pin"] and prep["encoder_base"]==control["inputs"]["encoder_base"]["pin"],"encoder bindings")
    need(prep["encoder_inverse"]==control["inputs"]["encoder_inverse"]["pin"] and prep["original_map"]==control["inputs"]["original_map"]["pin"],"source bindings")
    cnf=out/"instance.cnf";need(cnf.stat().st_size<=104857600 and file_pin(cnf)==z["cnf_pin"],"whole CNF")
    base_pin=z["transition_only_cnf_pin"];bh=("p cnf %d %d\n"%(base_variables,base_count)).encode()
    bg=hashlib.sha1(b"blob "+str(base_pin["bytes"]).encode()+b"\0");bs=hashlib.sha256();bg.update(bh);bs.update(bh)
    original_pin=z["original_complete_prefix_pin"]
    ph=("p cnf %d %d\n"%(variables,original_count)).encode()
    need(original_pin==prior["cnf_pin"] and z["original_complete_prefix_header"]==ph.decode(),"original header/pin authority")
    og=hashlib.sha1(b"blob "+str(original_pin["bytes"]).encode()+b"\0");os256=hashlib.sha256();og.update(ph);os256.update(ph)
    hg=hashlib.sha1(b"blob "+str(head_pin["bytes"]).encode()+b"\0");hs256=hashlib.sha256()
    original_bytes=len(ph);head_bytes=0
    base_bytes=len(bh);count=literals=maximum=0;hist={};tail=[]
    with cnf.open("rb") as f:
        need(f.readline()==("p cnf %d %d\n"%(variables,z["clauses"])).encode(),"header")
        for raw in f:
            need(raw.endswith(b"\n"),"unterminated clause")
            values=[int(v) for v in raw.split()]
            need(values and values[-1]==0 and all(v and abs(v)<=variables for v in values[:-1]),"clause")
            clause=values[:-1];hist[str(len(clause))]=hist.get(str(len(clause)),0)+1;literals+=len(clause)
            for v in clause:maximum=max(maximum,abs(v))
            if count<base_count:
                need(all(abs(v)<=base_variables for v in clause),"selector in transition prefix")
                bg.update(raw);bs.update(raw);base_bytes+=len(raw)
            if count>=base_count:tail.append(clause)
            if count<original_count:
                og.update(raw);os256.update(raw);original_bytes+=len(raw)
            else:
                hg.update(raw);hs256.update(raw);head_bytes+=len(raw)
            count+=1
    need(count==z["clauses"] and literals==z["literal_count"] and maximum==z["maximum_variable"],"counts")
    need(hist==z["clause_length_histogram"] and tail==application+head_application,"histogram/complete return-and-head suffix")
    need({"git_blob":bg.hexdigest(),"bytes":base_bytes,"sha256":bs.hexdigest()}==base_pin==prior["transition_only_cnf_pin"],"original transition-only prefix hash")
    need({"git_blob":og.hexdigest(),"bytes":original_bytes,"sha256":os256.hexdigest()}==original_pin,"complete original prefix hash with original header")
    need({"git_blob":hg.hexdigest(),"bytes":head_bytes,"sha256":hs256.hexdigest()}==head_pin,"exact observed head suffix raw-byte hash")
    chunks=[];cd=out/"chunks";cd.mkdir();offset=0
    cg=hashlib.sha1(b"blob "+str(z["cnf_pin"]["bytes"]).encode()+b"\0");cs=hashlib.sha256()
    with cnf.open("rb") as f:
        i=0
        while True:
            raw=f.read(1048576)
            if not raw:break
            i+=1;p=cd/("instance.part%03d.txt"%i)
            with p.open("xb") as o:o.write(raw);o.flush();os.fsync(o.fileno())
            need(p.read_bytes()==raw,"chunk readback")
            chunks.append({"path":str(p.relative_to(out)),"offset":offset,"pin":bytes_pin(raw)})
            offset+=len(raw);cg.update(raw);cs.update(raw)
    need({"git_blob":cg.hexdigest(),"bytes":offset,"sha256":cs.hexdigest()}==z["cnf_pin"],"chunk concatenation")
    save(out/"CNF_CUSTODY.json",{"status":"EXACT_ARTIFACT_FILES_NOT_ORDINARY_GIT_OBJECTS","cnf":z["cnf_pin"],"chunks":chunks,"concatenation_verified":True,"whole_cnf_readback":True,"ordinary_git_creation":False,"logical_git_ids_must_not_be_fetched_as_existing_blobs":True})
    verified={"status":"PREPARED_EXACT_INPUTS_NO_SOLVER","preparation_pin":file_pin(prep_path),"cnf_pin":z["cnf_pin"],"variables":variables,"clauses":count,"literals":literals,"returnSelectors":selectors,"return_selector_clause":[r["selector"] for r in selectors],"application_suffix_matches":True,"application_clause_count":len(application),"transition_only_cnf_pin":base_pin,"transition_variables":base_variables,"transition_clauses":base_count,"all_mass":True,"positive_filters":[],"hard_final_equality":False,"checkpoint_count":7,"original_flag_count":480,"encoder_calls":1,"solver_calls":0}
    verified.update(original_complete_prefix_pin=original_pin,original_complete_prefix_variables=variables,original_complete_prefix_clauses=original_count,original_header_reconstructed=True,head_clause_count=len(head_application),head_clause_body_pin=head_pin,head_observation_count=len(obs),head_specification=control["inputs"]["head_metadata"]["pin"],head_suffix_matches=True,extra_head_variables=0)
    save(out/"INPUT_READBACK.json",verified)
    return verified

def main():
    ap=argparse.ArgumentParser();ap.add_argument("--packet",required=True);ap.add_argument("--root",required=True);args=ap.parse_args()
    packet=pathlib.Path(args.packet).resolve();root=pathlib.Path(args.root).resolve();root.mkdir(parents=True,exist_ok=True)
    outputs=root/"outputs";outputs.mkdir(exist_ok=True)
    if (root/"GENERATION_GUARD.json").exists() or (outputs/"RESULT.json").exists():
        raise SystemExit("Preparation root already consumed; existing evidence unchanged")
    result={"schema":"p196.n64-exact-head.preparation-result.v1","status":"PREENTRY","solver_calls":0,"native_proof_calls":0,"process_calls":0,"encoder_entry_observed":False}
    proc=None;code=2;log=None
    def interrupted(signum,frame):raise InterruptedError("external signal "+str(signum))
    signal.signal(signal.SIGTERM,interrupted)
    try:
        raw=(packet/"CONTROL01.json").read_bytes();need(bytes_pin(raw)==CONTROL_PIN,"frozen control");control=json.loads(raw)
        need(control["generation_attempt_id"]=="n64-u0-six-return-exact-head-inputs-original01","attempt")
        need(control["case"]=={"n":64,"u":0,"laps":6,"selectMassThreeCycle":False},"case")
        need(control["positive_filters"]==[] and control["positive_filter_unit_clause_count"]==0,"no mass/selected-branch filters")
        need(control["head_constraints"]["kind"]=="all480_original_pre_step_heads" and control["head_constraints"]["extra_sat_variables"]==0,"exact head application")
        need(control["original_complete_prefix"]["variables"]==799139 and control["original_complete_prefix"]["clauses"]==2746358 and control["original_complete_prefix"]["cnf_pin"]["git_blob"]=="38da33b58c715e91723633a068b34cf2fff82991","exact original complete prefix")
        need(control["closure"]=={"kind":"selected_return_to_initial_lap_boundary","period_choices":[1,2,3,4,5,6],"hard_final_equality":False,"at_most_one_selector":False,"all_original_flags":480},"selected six-return contract")
        need(control["generation_limits"]=={"cpus":1,"as_bytes":8589934592,"cpu_seconds":300,"wall_seconds":360,"node_heap_mib":2048,"max_cnf_bytes":104857600},"limits")
        need(control["max_encoder_invocations"]==1 and control["solver_invocations_allowed"]==0 and control["proof_invocations_allowed"]==0,"scope")
        auth=json.loads((root/"ENTRY_AUTHORIZATION.json").read_text())
        need(auth["status"]=="GRANTED_PREPARATION_ONLY" and auth["generation_attempt_id"]==control["generation_attempt_id"],"held authorization")
        need(auth["control"]==CONTROL_PIN and auth["maximum_encoder_calls"]==1 and auth["maximum_solver_calls"]==0,"authorization scope")
        node=shutil.which("node");need(node is not None,"existing Node unavailable; no installation")
        node_path=pathlib.Path(node).resolve();need(node_path.is_file() and os.access(node_path,os.X_OK),"Node executable")
        need(shutil.disk_usage(root).free>=512*1024*1024,"output disk headroom")
        with (root/"CONTROL.json").open("xb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
        for name,row in control["inputs"].items():exact_copy(packet/row["name"],root/"inputs"/row["name"],row["pin"])
        cpu=min(os.sched_getaffinity(0))
        def child_limits():
            os.setsid();os.sched_setaffinity(0,{cpu})
            resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
            resource.setrlimit(resource.RLIMIT_CPU,(300,300))
            resource.setrlimit(resource.RLIMIT_FSIZE,(134217728,134217728))
        command=[str(node_path),"--max-old-space-size=2048","--max-semi-space-size=16","--v8-pool-size=1",str(root/"inputs"/"generate_inputs01.cjs"),str(root)]
        env={"PATH":"/usr/bin:/bin","LANG":"C.UTF-8","TZ":"UTC","UV_THREADPOOL_SIZE":"1"}
        pre={"generation_attempt_id":control["generation_attempt_id"],"command":command,"cwd":str(root),"environment":env,"node_pin":file_pin(node_path),"control":CONTROL_PIN,"script_pin":file_pin(pathlib.Path(__file__).resolve()),"limits":control["generation_limits"],"solver_calls":0,"native_proof_calls":0,"parent_pid":os.getpid()}
        save(root/"PREENTRY.json",pre);save(root/"GENERATION_GUARD.json",{"status":"PROCESS_ENTRY_RESERVED_ONCE","preentry":pre})
        log=(outputs/"GENERATOR.log").open("xb");started=time.monotonic()
        proc=subprocess.Popen(command,cwd=root,env=env,stdin=subprocess.DEVNULL,stdout=log,stderr=subprocess.STDOUT,preexec_fn=child_limits)
        result["process_calls"]=1;deadline=started+360
        while proc.poll() is None:
            if time.monotonic()>=deadline:raise TimeoutError("360-second preparation wall limit")
            time.sleep(0.2)
        log.flush();os.fsync(log.fileno());log.close();log=None
        result.update(status="PROCESS_EXITED_INPUT_READBACK_PENDING",returncode=proc.returncode,wall_seconds=time.monotonic()-started,encoder_entry_observed=(outputs/"GENERATION_ENTERED.json").is_file(),maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        save(outputs/"GENERATION_TERMINAL.json",dict(result));need(proc.returncode==0,"generator process failed")
        verified=verify_generated(outputs,control);result.update(status="PREPARED_EXACT_INPUTS_NO_SOLVER",verified=verified);code=0
    except BaseException as exc:
        result.update(status="UNKNOWN_PREPARATION_NO_SOLVER",error_type=type(exc).__name__,error=str(exc),traceback=traceback.format_exc(),encoder_entry_observed=(outputs/"GENERATION_ENTERED.json").is_file())
        if proc is not None and proc.poll() is None:
            try:os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            try:proc.wait(timeout=15)
            except BaseException as cleanup:result["cleanup_error"]=repr(cleanup)
        if proc is not None:result["returncode"]=proc.returncode
        code=2
    finally:
        if log is not None:log.close()
        try:
            save(outputs/"RESULT.json",result)
            manifest={"status":"COMPLETE_ORIGINAL_FILES","root":str(root),"files":[]}
            for p in sorted(root.rglob("*")):
                if p.is_file() and not p.is_symlink() and p.name!="OUTPUT_MANIFEST.json":
                    manifest["files"].append({"path":str(p.relative_to(root)),"pin":file_pin(p)})
            save(outputs/"OUTPUT_MANIFEST.json",manifest)
        except BaseException as exc:
            result.update(status="UNKNOWN_EXPORT_FAILURE_NO_SOLVER",export_error=repr(exc))
            try:save(outputs/"RESULT.json",result,False)
            except BaseException:pass
            code=2
        print(json.dumps(result,ensure_ascii=False),flush=True)
    return code
if __name__=="__main__":raise SystemExit(main())
