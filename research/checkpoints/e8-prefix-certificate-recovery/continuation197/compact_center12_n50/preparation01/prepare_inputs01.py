#!/usr/bin/env python3
"""One hosted n50 center12/head6 three-lap input preparation; no SAT solver or Lean process."""
import argparse, hashlib, json, os, pathlib, resource, shutil, signal
import subprocess, sys, time, traceback
CONTROL_PIN={"git_blob":"a47cd4070db70fc284dcbb2c170dae5c96d06a12","bytes":12526,"sha256":"e211497a681a80a45f28d2815e70a2cb910744985db75ababbbebe415ae80e38"}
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
    need(prep["schema"]=="p196.n50-center12-head6.preparation01.v1","preparation schema")
    need(prep["generation_attempt_id"]==control["generation_attempt_id"]=="n50-u0-three-lap-center12-head6-inputs-original01" and prep["solver_attempt_id"]==control["solver_attempt_id"]=="n50-u0-three-lap-center12-head6-cadical-original01","attempt bindings")
    need(prep["encoder_calls"]==1 and prep["solver_calls"]==0 and prep["native_proof_calls"]==0,"call counts")
    need(prep["selected_call"]==control["case"]=={"n":50,"u":0,"laps":3,"selectMassThreeCycle":False},"selected call")
    center_period=[[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]]
    source_widths=[50,49,49,50];output_widths=[49,49,50,50]
    positive_filters=[{"state_time":25,"coefficient_index":0,"value":6}]
    center_filter={"time_start":0,"time_end":240,"middle_start":24,"source_widths_period4":source_widths,"period_values":center_period}
    need(z["initialHalf"]==[[2+5*i+j for j in range(5)] for i in range(25)],"initial IDs")
    need(len(z["lapHalves"])==4 and all(len(h)==25 and all(len(b)==5 and all(type(v) is int and v for v in b) for b in h) for h in z["lapHalves"]),"checkpoint shape")
    need(z["lapHalves"][0]==z["initialHalf"],"initial checkpoint")
    need(z["selectedFilters"]==["actual middle rows at every time0..240 follow exact12-phase center; all mass classes","actual C25[0]=6"],"selected conditions")
    need(z["positive_filters"]==control["positive_filters"]==positive_filters and z["center_filter"]==control["center_filter"]==center_filter,"exact filters")
    need(z["checkpoints"]==[0,80,160,240] and z["original_step_widths_period4"]==output_widths and z["source_state_widths_period4"]==source_widths,"four checkpoints")
    need(len(z["stageMeta"])==240 and all(s["t"]==i and s["width"]==output_widths[i%4] for i,s in enumerate(z["stageMeta"])),"widths")
    app=z["centerApplication"];op=app["originalPrefix"];base_variables=op["variables"];base_count=op["clauses"];variables=z["variables"]
    need({k:v for k,v in app.items() if k not in ("originalPrefix","head_filter")}=={"schema":"p196.compact-center12-head6-cap-parametric.original01","n":50,"u":0,"laps":3,"all_mass":True,"middle_start":24,"time_start":0,"time_end":240,"source_widths_period4":source_widths,"center_period":center_period,"hard_final_return":True},"application contract")
    need(z["hard_final_equality"] is True and control["closure"]=={"kind":"three_lap_center12_head6_return","hard_final_equality":True,"intermediate_distinct":True,"all_original_flags":240},"closure contract")
    need(type(base_variables) is int and base_variables>=126 and base_variables==variables==z["stageMeta"][-1]["variables"],"unchanged original prefix variables")
    transition_count=z["stageMeta"][-1]["clauses"]
    need(type(base_count) is int and transition_count<=base_count<=z["clauses"] and type(op["nodes"]) is int and op["nodes"]==z["original_node_count"]==base_variables-126,"unchanged original node count")
    need(len(z["stateRows"])==241,"all original state rows")
    for t,row in enumerate(z["stateRows"]):
        need(type(row) is list and len(row)==source_widths[t%4] and row==list(reversed(row)),"actual signed row shape")
        for bits in row:need(type(bits) is list and len(bits)==5 and all(type(v) is int and v and abs(v)<=base_variables for v in bits),"signed state bits")
    for k,h in enumerate(z["lapHalves"]):need(z["stateRows"][80*k]==h+list(reversed(h)),"exact checkpoint/state literal join")
    need(app["head_filter"]=={"state_time":25,"coefficient_index":0,"value":6,"signed_bits":z["stateRows"][25][0]},"head metadata row25/index0 join")
    def append(target,c):
        xs=list(dict.fromkeys(c))
        if 1 in xs or any(-v in xs for v in xs):return
        target.append([v for v in xs if v!=-1])
    original_return=[]
    for i in range(25):
        for j in range(5):
            a=z["initialHalf"][i][j];b=z["lapHalves"][3][i][j]
            append(original_return,[-a,b]);append(original_return,[a,-b])
    need(original_return==z["original_return_clauses"] and base_count==transition_count+len(original_return),"original C240 hard return")
    initial_clauses=[[1]]
    for bits in z["initialHalf"]:initial_clauses.extend([[-bits[4],-bits[3]],[-bits[4],-bits[2]],[-bits[4],-bits[1],-bits[0]]])
    need(z["original_initial_clauses"]==initial_clauses,"original initial domain")
    application=[];middle_bindings=[];requested_center=0
    for t,row in enumerate(z["stateRows"]):
        values=center_period[t%12];bit_rows=row[24:24+len(values)]
        need(len(row)-len(values)==48,"actual physical middle offset")
        middle_bindings.append({"state_time":t,"row_width":len(row),"middle_start":24,"values":values,"bit_rows":bit_rows})
        for i,value in enumerate(values):
            for j in range(5):
                append(application,[bit_rows[i][j] if value&(1<<j) else -bit_rows[i][j]])
                requested_center+=1
    center_count=len(application)
    head_binding={"state_time":25,"row_width":49,"coefficient_index":0,"value":6,"bit_values_little_endian":[0,1,1,0,0],"signed_bits":z["stateRows"][25][0]}
    for j,bit in enumerate(head_binding["bit_values_little_endian"]):append(application,[head_binding["signed_bits"][j] if bit else -head_binding["signed_bits"][j]])
    head_count=len(application)-center_count
    need(z["middle_bindings"]==middle_bindings and z["head_binding"]==head_binding and requested_center==1810,"complete signed middle/head bindings")
    requested={"center":1810,"head":5,"total":1815};emitted={"center":center_count,"head":head_count,"total":len(application)}
    need(z["requested_bit_pin_counts"]==control["requested_bit_pin_counts"]==requested and control["positive_filter_unit_clause_count"] is None,"requested pins versus generated clauses")
    need(z["emitted_application_clause_counts"]==emitted and z["application_clauses"]==application and z["clauses"]==base_count+len(application),"complete ordered application suffix")
    def staged(key):
        record=control["inputs"][key];p=out.parent/"inputs"/record["name"]
        need(p.is_file() and not p.is_symlink() and file_pin(p)==record["pin"],"staged source pin "+key)
        return p.read_bytes()
    original=staged("encoder_base").decode("utf-8");selected=staged("encoder_selected").decode("utf-8")
    inverse=json.loads(staged("encoder_inverse"))
    need(inverse["base"]==control["inputs"]["encoder_base"]["pin"] and inverse["selected"]==control["inputs"]["encoder_selected"]["pin"],"source inverse pins")
    reverted=selected
    for edit in reversed(inverse["patches"]):
        need(type(edit["before"]) is str and type(edit["after"]) is str and reverted.count(edit["after"])==1,"unique source inverse region")
        reverted=reverted.replace(edit["after"],edit["before"])
    need(reverted==original and prep["source_inverse_document"]==inverse and prep["whole_source_inverse_verified"] is True,"complete original source inverse")
    source_ports=staged("ports")
    need(prep["original_donor_binding"]["selected_ports"]==json.loads(source_ports) and prep["original_donor_binding"]["ports_pin"]==control["inputs"]["ports"]["pin"],"port data")
    staged("original_map");staged("renderer")
    for field,key in (("encoder","encoder_selected"),("encoder_base","encoder_base"),("encoder_inverse","encoder_inverse"),("original_map","original_map"),("renderer","renderer")):
        need(prep[field]==control["inputs"][key]["pin"],"source binding "+field)
    cnf=out/"instance.cnf";need(cnf.stat().st_size<=104857600 and file_pin(cnf)==z["cnf_pin"],"whole CNF")
    base_pin=z["original_prefix_cnf_pin"];bh=("p cnf %d %d\n"%(base_variables,base_count)).encode()
    bg=hashlib.sha1(b"blob "+str(base_pin["bytes"]).encode()+b"\0");bs=hashlib.sha256();bg.update(bh);bs.update(bh)
    base_bytes=len(bh);count=literals=maximum=0;hist={};tail=[];actual_return=[];actual_initial=[]
    with cnf.open("rb") as f:
        need(f.readline()==("p cnf %d %d\n"%(variables,z["clauses"])).encode(),"header")
        for raw in f:
            need(raw.endswith(b"\n"),"unterminated clause")
            values=[int(v) for v in raw.split()]
            need(values and values[-1]==0 and all(v and abs(v)<=variables for v in values[:-1]),"clause")
            clause=values[:-1]
            need(raw==(" ".join(map(str,clause))+" 0\n").encode(),"canonical original clause bytes")
            hist[str(len(clause))]=hist.get(str(len(clause)),0)+1;literals+=len(clause)
            for v in clause:maximum=max(maximum,abs(v))
            if count<base_count:
                need(all(abs(v)<=base_variables for v in clause),"new variable in original prefix")
                bg.update(raw);bs.update(raw);base_bytes+=len(raw)
                if count<len(initial_clauses):actual_initial.append(clause)
                if count>=transition_count:actual_return.append(clause)
            else:tail.append(clause)
            count+=1
    need(count==z["clauses"] and literals==z["literal_count"] and maximum==z["maximum_variable"]==variables,"counts")
    need(hist==z["clause_length_histogram"] and tail==application and actual_return==original_return and actual_initial==initial_clauses,"complete original prefix/suffix readback")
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
    verified={"status":"PREPARED_EXACT_INPUTS_NO_SOLVER","preparation_pin":file_pin(prep_path),"cnf_pin":z["cnf_pin"],"variables":variables,"clauses":count,"literals":literals,"original_prefix":op,"application_clause_count":len(application),"emitted_application_clause_counts":emitted,"requested_bit_pin_counts":requested,"original_prefix_cnf_pin":base_pin,"application_suffix_matches":True,"whole_original_prefix_verified":True,"original_initial_domain_clauses_verified":True,"original_hard_return_verified":True,"whole_source_inverse_verified":True,"source_inverse_pin":control["inputs"]["encoder_inverse"]["pin"],"all_state_count":241,"middle_binding_count":241,"middle_bindings_verified":True,"head_binding":head_binding,"head_binding_verified":True,"added_variables":0,"added_nodes":0,"all_mass":True,"center_filter":center_filter,"positive_filters":positive_filters,"hard_final_equality":True,"intermediate_distinct":True,"checkpoint_count":4,"original_flag_count":240,"encoder_calls":1,"solver_calls":0}
    save(out/"INPUT_READBACK.json",verified)
    return verified

def main():
    ap=argparse.ArgumentParser();ap.add_argument("--packet",required=True);ap.add_argument("--root",required=True);args=ap.parse_args()
    packet=pathlib.Path(args.packet).resolve();root=pathlib.Path(args.root).resolve();root.mkdir(parents=True,exist_ok=True)
    outputs=root/"outputs";outputs.mkdir(exist_ok=True)
    if (root/"GENERATION_GUARD.json").exists() or (outputs/"RESULT.json").exists():
        raise SystemExit("Preparation root already consumed; existing evidence unchanged")
    result={"schema":"p196.n50-center12-head6.preparation-result.v1","status":"PREENTRY","solver_calls":0,"native_proof_calls":0,"process_calls":0,"encoder_entry_observed":False}
    proc=None;code=2;log=None
    def interrupted(signum,frame):raise InterruptedError("external signal "+str(signum))
    signal.signal(signal.SIGTERM,interrupted)
    try:
        need(CONTROL_PIN is not None,"HELD: exact Root control pin is unbound")
        raw=(packet/"CONTROL01.json").read_bytes();need(bytes_pin(raw)==CONTROL_PIN,"frozen control");control=json.loads(raw)
        need(control["generation_attempt_id"]=="n50-u0-three-lap-center12-head6-inputs-original01" and control["solver_attempt_id"]=="n50-u0-three-lap-center12-head6-cadical-original01","fresh attempts")
        need(control["case"]=={"n":50,"u":0,"laps":3,"selectMassThreeCycle":False},"case")
        need(control["positive_filters"]==[{"state_time":25,"coefficient_index":0,"value":6}],"actual head25 filter")
        need(control["center_filter"]=={"time_start":0,"time_end":240,"middle_start":24,"source_widths_period4":[50,49,49,50],"period_values":[[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]]},"all241 middle filter")
        need(control["requested_bit_pin_counts"]=={"center":1810,"head":5,"total":1815} and control["positive_filter_unit_clause_count"] is None,"requested sites and unknown emitted clauses")
        need(control["closure"]=={"kind":"three_lap_center12_head6_return","hard_final_equality":True,"intermediate_distinct":True,"all_original_flags":240},"three-lap original return contract")
        prereq=control["entry_prerequisites"]
        need(prereq["status"]=="QUALIFIED_DEPTH25_SCOPE_AND_INNER_NATIVE_ACCEPTED","held scope/inner prerequisites")
        for key in ("coverage_scope","inner_native_acceptance"):
            p=prereq[key]
            need(isinstance(p,dict) and set(p)=={"git_blob","bytes","sha256"} and type(p["bytes"]) is int and p["bytes"]>0 and isinstance(p["git_blob"],str) and len(p["git_blob"])==40 and all(c in "0123456789abcdef" for c in p["git_blob"]) and isinstance(p["sha256"],str) and len(p["sha256"])==64 and all(c in "0123456789abcdef" for c in p["sha256"]),"unbound prerequisite receipt "+key)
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
