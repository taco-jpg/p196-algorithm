#!/usr/bin/env python3
"""Strict checking of the same sixteen-nine incoming refinement candidate, followed by official replay and imported axiom audit. No parent proof invocation."""
from pathlib import Path
import hashlib,json,os,re,resource,signal,stat,subprocess,time,traceback
ROOT=Path("/workspace/scratch/p196-manager365-native-recovery/recovered158-cap-sixteen-nine")
WORK=Path("/workspace/scratch/p196-manager365-native-recovery/recovered158-cap-sixteen-nine/native")
PLAN=json.loads((ROOT/"recovery/gate-plan001.json").read_text())
CLOSURE=json.loads((ROOT/"recovery/minimal-closure001.json").read_text())
RUN=WORK/"gate001";LIB=WORK/"lib001";SOURCES=WORK/"sources001"
CPU=min(os.sched_getaffinity(0));LIMIT=PLAN["strict_limits"]
ENV=dict(os.environ,LEAN_PATH=str(LIB),LEAN_NUM_THREADS="1")
ENV.pop("LEAN_SYSROOT",None)
ENV["PATH"]=str(Path(PLAN["compiler"]["path"]).parent)+os.pathsep+os.environ["PATH"]

def pin(b):
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def checked_file(path,expected,readonly=True):
    assert path.is_file() and not path.is_symlink()
    info=path.stat();assert info.st_nlink==1
    if readonly:assert stat.S_IMODE(info.st_mode)==0o444
    actual=pin(path.read_bytes());assert actual==expected
    return actual

def save(name,value):
    dest=RUN/name;temp=dest.with_suffix(dest.suffix+'.tmp')
    temp.write_text(json.dumps(value,indent=2)+'\n');temp.replace(dest)

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS,(LIMIT['address_space_bytes'],LIMIT['address_space_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(LIMIT['cpu_seconds'],LIMIT['cpu_seconds']))
    os.sched_setaffinity(0,{CPU})

def stage(label,command):
    path=RUN/(label+'.log');started=time.monotonic();timed_out=False
    save(label+'.started.json',{'command':command,'limits':LIMIT,'started_monotonic':started,'purpose':'NEW_SIXTEEN_NINE_ONLY'})
    with path.open('xb') as log:
        proc=subprocess.Popen(command,cwd=SOURCES,env=ENV,stdout=log,stderr=subprocess.STDOUT,
                              preexec_fn=child_limits,start_new_session=True)
        save(label+'.pid.json',{'pid':proc.pid,'command':command,'purpose':'NEW_SIXTEEN_NINE_ONLY'})
        try:code=proc.wait(timeout=LIMIT['wall_seconds'])
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(proc.pid,signal.SIGKILL);code=proc.wait()
    result={'name':label,'command':command,'cwd':str(SOURCES),'LEAN_PATH':str(LIB),
            'LEAN_NUM_THREADS':'1','cpu_affinity':[CPU],'limits':LIMIT,'exit_code':code,
            'wall_timeout':timed_out,'elapsed_seconds':time.monotonic()-started,
            'status':'passed' if code==0 and not timed_out else 'failed',
            'log':str(path),'log_pin':pin(path.read_bytes())}
    save(label+'.json',result);return result

def ordered_axiom_map(path,endpoints):
    observed={}
    pattern=r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern,path.read_text(),re.S):
        name=match.group(1);assert name not in observed
        observed[name]=[x.strip() for x in (match.group(2) or '').split(',') if x.strip()]
    assert list(observed)==endpoints,(list(observed),endpoints)
    for value in observed.values():
        assert len(value)==len(set(value)) and set(value)<=set(PLAN['allowed_axioms'])
    return observed

def main():
    assert __debug__ and not RUN.exists()
    assert pin((ROOT/"recovery/minimal-closure001.json").read_bytes())==PLAN["expected_parent_closure"]
    for key in ("compiler","checker"):
        assert hashlib.sha256(Path(PLAN[key]["path"]).read_bytes()).hexdigest()==PLAN[key]["sha256"]
    assert PLAN["required_parent_count"]==130 and len(CLOSURE["rows"])==131
    parents=[r for r in CLOSURE["rows"] if r["module"]!=PLAN["module"]]
    assert len(parents)==130
    snapshot={}
    source_snapshot={}
    for r in CLOSURE["rows"]:
        path=SOURCES/(r["module"].replace(".","/")+".lean")
        checked_file(path,r["source"]);source_snapshot[str(path)]=r["source"]
    for r in parents:
        path=LIB/(r["module"].replace(".","/")+".olean")
        checked_file(path,r["object"]);snapshot[str(path)]=r["object"]
    assert set(str(p) for p in LIB.rglob("*.olean"))==set(snapshot)
    module=PLAN["module"];source=SOURCES/(module.replace(".","/")+".lean")
    checked_file(source,PLAN["source"]);text=source.read_text()
    assert not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b",text,re.M)
    namespaces=re.findall(r"^namespace\s+(\S+)\s*$",text,re.M);assert len(namespaces)==1
    public=re.findall(r"^theorem\s+([A-Za-z0-9_]+)\b",text,re.M)
    endpoints=[namespaces[0]+"."+n for n in public]
    selected=re.findall(r"^#print axioms\s+(\S+)\s*$",text,re.M)
    selected=[n if "." in n else namespaces[0]+"."+n for n in selected]
    assert selected==endpoints and len(endpoints)==16
    imports=re.findall(r"^import\s+(\S+)\s*$",text,re.M)
    assert imports==next(r["imports"] for r in CLOSURE["rows"] if r["module"]==module)
    assert all(m in {r["module"] for r in parents} for m in imports)
    RUN.mkdir()
    state={"schema":"AOneSixteenNine.NativeGate.v1","status":"RUNNING","purpose":PLAN["purpose"],"parent_native_gate":PLAN["parent_native_gate"],"source_only_intake":PLAN["source_only_intake"],"source_only_index":PLAN["source_only_index"],"driver":pin(Path(__file__).read_bytes()),"plan":pin((ROOT/"recovery/gate-plan001.json").read_bytes()),"compiler":PLAN["compiler"],"checker":PLAN["checker"],"limits":LIMIT,"allowed_axioms":PLAN["allowed_axioms"],"module":module,"source":PLAN["source"],"imports":imports,"public_endpoints":endpoints,"parent_object_count":130,"parent_objects":dict(snapshot),"sources":source_snapshot,"stages":[],"new_strict_invocations":0,"target_replay_invocations":0,"target_imported_audit_invocations":0,"parent_proof_invocations":0,"new_candidate_endpoints":16,"independent_source_peer_status":"PENDING","historical_parent_unknown_gate":PLAN["historical_parent_unknown_gate"],"new_admission_claimed":False,"actual196_resolved":False}
    save("result.json",state)
    try:
        obj=RUN/(module.rsplit(".",1)[1]+".olean")
        state["new_strict_invocations"]=1;save("result.json",state)
        strict=stage("strict-build",[PLAN["compiler"]["path"],"-j1","-DwarningAsError=true","-o",str(obj),str(source)])
        state["stages"].append(strict);save("result.json",state)
        if strict["status"]!="passed":state["status"]="FAILED_SIXTEEN_NINE_STRICT";save("result.json",state);return
        obj.chmod(0o444);op=pin(obj.read_bytes());checked_file(obj,op)
        state["object"]=op
        strict_axioms=ordered_axiom_map(Path(strict["log"]),endpoints);state["strict_axioms"]=strict_axioms
        libobj=LIB/(module.replace(".","/")+".olean");assert not libobj.exists();libobj.parent.mkdir(parents=True,exist_ok=True)
        with libobj.open("xb") as f:f.write(obj.read_bytes());f.flush();os.fsync(f.fileno())
        libobj.chmod(0o444);checked_file(libobj,op);snapshot[str(libobj)]=op
        state["recovered_object_path"]=str(libobj)
        state["target_replay_invocations"]=1;save("result.json",state)
        replay=stage("official-replay",[PLAN["checker"]["path"],module]);state["stages"].append(replay);save("result.json",state)
        if replay["status"]!="passed":state["status"]="FAILED_SIXTEEN_NINE_REPLAY";save("result.json",state);return
        audit=RUN/"ImportedAudit.lean";audit.write_text("import "+module+"\n"+"".join("#print axioms "+n+"\n" for n in endpoints));audit.chmod(0o444)
        state["target_imported_audit_invocations"]=1;save("result.json",state)
        check=stage("imported-audit",[PLAN["compiler"]["path"],"-j1","-DwarningAsError=true",str(audit)]);state["stages"].append(check);save("result.json",state)
        if check["status"]!="passed":state["status"]="FAILED_SIXTEEN_NINE_IMPORTED_AUDIT";save("result.json",state);return
        imported=ordered_axiom_map(Path(check["log"]),endpoints);assert imported==strict_axioms
        for p,h in snapshot.items():checked_file(Path(p),h)
        for p,h in source_snapshot.items():checked_file(Path(p),h)
        checked_file(obj,op)
        state.update(status="PASSED_STRICT_REPLAY_IMPORTED16",imported_axioms=imported,all_parent_objects_unchanged=True,all_source_texts_unchanged=True,same_object_replay_and_audit=True,recovered_object_readonly_independent=True)
        save("result.json",state)
        print(json.dumps({"status":state["status"],"module":module,"object":op,"result":str(RUN/"result.json")}),flush=True)
    except BaseException:
        state["status"]="FAILED_SIXTEEN_NINE_DRIVER";state["exception"]=traceback.format_exc();save("result.json",state);raise
if __name__=="__main__":main()
