#!/usr/bin/env python3
"""One hosted n48 distinct-two-lap input preparation; no SAT solver or Lean process."""
import argparse, hashlib, json, os, pathlib, resource, shutil, signal
import subprocess, sys, time, traceback
CONTROL_PIN={"git_blob":"5efafd2b63f7555eba694ac85c574b56d535815d","bytes":7811,"sha256":"d49cf13806998febd660287b1ffd0d8a2d84014079a546a67b655777efe24f31"}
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
    need(prep["schema"]=="p196.n48-two-lap.preparation01.v1","preparation schema")
    need(prep["generation_attempt_id"]==control["generation_attempt_id"] and prep["solver_attempt_id"]==control["solver_attempt_id"],"attempt bindings")
    need(prep["encoder_calls"]==1 and prep["solver_calls"]==0 and prep["native_proof_calls"]==0,"call counts")
    need(prep["selected_call"]=={"n":48,"u":0,"laps":2,"selectMassThreeCycle":False},"selected call")
    need(z["initialHalf"]==[[2+5*i+j for j in range(5)] for i in range(24)],"initial IDs")
    need(len(z["lapHalves"])==3 and all(len(h)==24 and all(len(b)==5 for b in h) for h in z["lapHalves"]),"checkpoint shape")
    need(z["lapHalves"][0]==z["initialHalf"],"initial checkpoint")
    need(z["selectedFilters"]==["C80 differs from C0; actual center otherwise unconstrained"] and z["positive_filters"]==control["positive_filters"]==[],"all mass/no center filter")
    need(z["checkpoints"]==[0,80,160] and z["original_step_widths_period4"]==[47,47,48,48],"three checkpoints")
    need(len(z["stageMeta"])==160 and all(s["t"]==i and s["width"]==[47,47,48,48][i%4] for i,s in enumerate(z["stageMeta"])),"widths")
    app=z["twoLapApplication"];op=app["originalPrefix"];base_variables=op["variables"];base_count=op["clauses"];variables=z["variables"]
    need({k:v for k,v in app.items() if k not in ("originalPrefix","differenceTerms")}=={"schema":"p196.compact-two-lap48.original01","n":48,"u":0,"laps":2,"all_mass":True,"center_filter":None,"hard_final_return":True,"intermediate_return":False,"require_intermediate_distinct":True},"application contract")
    need(z["hard_final_equality"] is True and control["closure"]=={"kind":"distinct_two_lap_return","hard_final_equality":True,"intermediate_distinct":True,"all_original_flags":160},"closure contract")
    need(type(base_variables) is int and base_variables>=121 and base_variables==z["stageMeta"][-1]["variables"],"original prefix variables")
    transition_count=z["stageMeta"][-1]["clauses"]
    need(type(base_count) is int and transition_count<=base_count<=z["clauses"] and type(op["nodes"]) is int and op["nodes"]>=0,"original prefix boundary")
    for group in z["lapHalves"]:
        for bits in group:need(all(type(v) is int and v and abs(v)<=base_variables for v in bits),"signed checkpoint")
    def append(target,c):
        xs=list(dict.fromkeys(c))
        if 1 in xs or any(-v in xs for v in xs):return
        target.append([v for v in xs if v!=-1])
    original_return=[]
    for i in range(24):
        for j in range(5):
            a=z["initialHalf"][i][j];b=z["lapHalves"][2][i][j]
            append(original_return,[-a,b]);append(original_return,[a,-b])
    need(original_return==z["original_return_clauses"] and base_count==transition_count+len(original_return),"original hard return")
    comparison=z["comparison_nodes"];reused=z["reused_comparison_nodes"];memo={};reused_wanted={};seen_z=set()
    for r in reused:
        need(set(r)=={"z","op","a","b","clause_indices"} and r["op"]=="xor","reused shape")
        a,b,v=r["a"],r["b"],r["z"]
        need(all(type(t) is int for t in (a,b,v)) and 1<abs(a)<v<=base_variables and 1<abs(b)<v and a<b and a!=-b and v not in seen_z and (a,b) not in memo,"reused XOR")
        seen_z.add(v);memo[(a,b)]=v
        cs=[[-a,-b,-v],[a,b,-v],[a,-b,v],[-a,b,v]]
        need(len(r["clause_indices"])==4 and all(type(i) is int and 0<=i<transition_count for i in r["clause_indices"]),"reused clause indices")
        for i,c in zip(r["clause_indices"],cs):
            need(i not in reused_wanted or reused_wanted[i]==c,"reused clause conflict");reused_wanted[i]=c
    application=[];fresh=[0];used=set()
    def xor(a,b):
        if a==-1:return b
        if b==-1:return a
        if a==1:return -b
        if b==1:return -a
        if a==b:return -1
        if a==-b:return 1
        if a>b:a,b=b,a
        if (a,b) in memo:
            v=memo[(a,b)]
            if v<=base_variables:used.add(v)
            return v
        need(fresh[0]<len(comparison),"missing comparison node")
        r=comparison[fresh[0]];fresh[0]+=1;v=base_variables+fresh[0]
        need(r=={"z":v,"op":"xor","a":a,"b":b},"new comparison node")
        memo[(a,b)]=v
        for c in ([-a,-b,-v],[a,b,-v],[a,-b,v],[-a,b,v]):append(application,c)
        return v
    differences=[xor(z["initialHalf"][i][j],z["lapHalves"][1][i][j]) for i in range(24) for j in range(5)]
    need(differences==app["differenceTerms"] and fresh[0]==len(comparison) and used==seen_z and variables==base_variables+len(comparison),"complete comparison")
    append(application,differences)
    need(application==z["application_clauses"] and z["clauses"]==base_count+len(application),"complete comparison suffix")
    source_ports=(out.parent/"inputs"/"PORTS.json").read_bytes()
    need(bytes_pin(source_ports)==control["inputs"]["ports"]["pin"],"port pin")
    need(prep["original_donor_binding"]["selected_ports"]==json.loads(source_ports),"port data")
    for field,key in (("encoder","encoder_selected"),("encoder_base","encoder_base"),("encoder_inverse","encoder_inverse"),("original_map","original_map"),("renderer","renderer")):
        need(prep[field]==control["inputs"][key]["pin"],"source binding "+field)
    cnf=out/"instance.cnf";need(cnf.stat().st_size<=104857600 and file_pin(cnf)==z["cnf_pin"],"whole CNF")
    base_pin=z["original_prefix_cnf_pin"];bh=("p cnf %d %d\n"%(base_variables,base_count)).encode()
    bg=hashlib.sha1(b"blob "+str(base_pin["bytes"]).encode()+b"\0");bs=hashlib.sha256();bg.update(bh);bs.update(bh)
    base_bytes=len(bh);count=literals=maximum=0;hist={};tail=[];actual_return=[];reused_seen=set()
    with cnf.open("rb") as f:
        need(f.readline()==("p cnf %d %d\n"%(variables,z["clauses"])).encode(),"header")
        for raw in f:
            need(raw.endswith(b"\n"),"unterminated clause")
            values=[int(v) for v in raw.split()]
            need(values and values[-1]==0 and all(v and abs(v)<=variables for v in values[:-1]),"clause")
            clause=values[:-1];hist[str(len(clause))]=hist.get(str(len(clause)),0)+1;literals+=len(clause)
            for v in clause:maximum=max(maximum,abs(v))
            if count<base_count:
                need(all(abs(v)<=base_variables for v in clause),"new comparison in original prefix")
                bg.update(raw);bs.update(raw);base_bytes+=len(raw)
                if count>=transition_count:actual_return.append(clause)
                if count in reused_wanted:
                    need(clause==reused_wanted[count],"reused original defining clause");reused_seen.add(count)
            else:tail.append(clause)
            count+=1
    need(count==z["clauses"] and literals==z["literal_count"] and maximum==z["maximum_variable"],"counts")
    need(hist==z["clause_length_histogram"] and tail==application and actual_return==original_return and reused_seen==set(reused_wanted),"complete source/suffix readback")
    need({"git_blob":bg.hexdigest(),"bytes":base_bytes,"sha256":bs.hexdigest()}==base_pin,"whole original prefix hash")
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
    verified={"status":"PREPARED_EXACT_INPUTS_NO_SOLVER","preparation_pin":file_pin(prep_path),"cnf_pin":z["cnf_pin"],"variables":variables,"clauses":count,"literals":literals,"original_prefix":op,"differenceTerms":differences,"comparison_node_count":len(comparison),"reused_comparison_node_count":len(reused),"application_clause_count":len(application),"original_prefix_cnf_pin":base_pin,"application_suffix_matches":True,"whole_original_prefix_verified":True,"reused_comparison_clauses_verified":True,"all_mass":True,"center_filter":None,"hard_final_equality":True,"intermediate_distinct":True,"checkpoint_count":3,"original_flag_count":160,"encoder_calls":1,"solver_calls":0}
    save(out/"INPUT_READBACK.json",verified)
    return verified

def main():
    ap=argparse.ArgumentParser();ap.add_argument("--packet",required=True);ap.add_argument("--root",required=True);args=ap.parse_args()
    packet=pathlib.Path(args.packet).resolve();root=pathlib.Path(args.root).resolve();root.mkdir(parents=True,exist_ok=True)
    outputs=root/"outputs";outputs.mkdir(exist_ok=True)
    if (root/"GENERATION_GUARD.json").exists() or (outputs/"RESULT.json").exists():
        raise SystemExit("Preparation root already consumed; existing evidence unchanged")
    result={"schema":"p196.n48-two-lap.preparation-result.v1","status":"PREENTRY","solver_calls":0,"native_proof_calls":0,"process_calls":0,"encoder_entry_observed":False}
    proc=None;code=2;log=None
    def interrupted(signum,frame):raise InterruptedError("external signal "+str(signum))
    signal.signal(signal.SIGTERM,interrupted)
    try:
        raw=(packet/"CONTROL01.json").read_bytes();need(bytes_pin(raw)==CONTROL_PIN,"frozen control");control=json.loads(raw)
        need(control["generation_attempt_id"]=="n48-u0-two-lap-distinct-inputs-original01","attempt")
        need(control["case"]=={"n":48,"u":0,"laps":2,"selectMassThreeCycle":False},"case")
        need(control["positive_filters"]==[] and control["positive_filter_unit_clause_count"]==0,"no mass/head filters")
        need(control["closure"]=={"kind":"distinct_two_lap_return","hard_final_equality":True,"intermediate_distinct":True,"all_original_flags":160},"distinct two-lap return contract")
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
