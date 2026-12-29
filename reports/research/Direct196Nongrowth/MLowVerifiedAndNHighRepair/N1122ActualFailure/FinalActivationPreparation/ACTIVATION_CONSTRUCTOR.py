#!/usr/bin/env python3
"""Construct one activation file from supplied genuine authority; never refreshes or launches anything."""
import hashlib,json,math,os,re,stat,sys,time
from pathlib import Path
def pin(path):
    path=Path(path);size=path.stat().st_size
    sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(size).encode()+b"\0");total=0
    with path.open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):sha.update(b);git.update(b);total+=len(b)
    if total!=size or path.stat().st_size!=size:raise RuntimeError("Changing file: "+str(path))
    return {"path":str(path),"bytes":size,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
def verify(ref):
    if not isinstance(ref,dict):raise RuntimeError("Missing required evidence slot")
    got=pin(ref["path"])
    if any(got[k]!=ref[k] for k in ("bytes","sha256","git_blob")):raise RuntimeError("Evidence identity mismatch")
    return got
def read(ref):
    verify(ref);return json.loads(Path(ref["path"]).read_text())
def require(value,message):
    if not value:raise RuntimeError(message)
def claim_from_evidence(body,pointer):
    value=body
    for part in pointer:
        value=value[part]
    return value
def main():
    require(len(sys.argv)==2,"Usage: ACTIVATION_CONSTRUCTOR.py FILLED_AUTHORITY_INPUT.json")
    ip=Path(sys.argv[1]);x=json.loads(ip.read_text());fixed=x["fixed"];slots=x["slots"]
    required=("manager_activation","manager_evidence","manager_granted_bounds",
              "root_activation","root_evidence","current_claim","claim_evidence",
              "fresh_prelaunch","unknown_old_execution_acknowledged","explicit_one_attempt_authorization")
    require(all(slots.get(k) is not None for k in required),"DISABLED: unfilled grant, claim, approval, or fresh-preflight slot")
    root=Path(fixed["root"]);p=read(fixed["plan"]);verify(fixed["controller"])
    require(p["root"]==str(root) and p["execution_authorized"] is False,"Frozen preparation root/status changed")
    require(p["controller"]["git_blob"]==fixed["controller"]["git_blob"],"Controller/PLAN mismatch")
    require(fixed["controller"]["git_blob"]=="0f10c36ce5dc19682f7197d4b94a76bcd667f9de","Wrong reviewed controller")
    require(fixed["plan"]["git_blob"]=="fcd3231c73b69d5deec6f42276483b7aa9e8e164","Wrong reviewed PLAN")
    for label in ("source","audit"):
        verify(p["selected"][label]);require(p["selected"][label]["git_blob"]==fixed[label]["git_blob"],"Changed selected "+label)
    disp=read(fixed["disposition"])
    require(fixed["disposition"]["git_blob"]==p["disposition"]["git_blob"],"Disposition mismatch")
    require(disp["original"]["disposition"]=="ABANDONED_UNOBSERVED_NO_ACCEPTANCE","Wrong old disposition")
    require(p["old_accounting"]["actual_active_seconds"] is None and p["old_accounting"]["old_reusable_credit"]==0,"Old cost cannot be reset")
    peer=read(fixed["independent_binding"])
    require(peer["status"]=="PASS_SOURCE_CONTROL_REVIEW" and peer["reviewer"]==386,"Independent review absent")
    require(peer["selected"]["controller"]==fixed["controller"]["git_blob"] and peer["selected"]["plan"]==fixed["plan"]["git_blob"],"Independent pair mismatch")
    manager=slots["manager_activation"];ra=slots["root_activation"]
    require(manager.get("agent")==365 and manager.get("approved") is True,"Genuine manager365 approval required")
    require(ra.get("holder")==370 and ra.get("approved") is True,"Genuine Root370 approval required")
    for obj,evidence,label in ((manager,slots["manager_evidence"],"manager"),(ra,slots["root_evidence"],"Root")):
        verify(evidence)
        require(re.fullmatch(r"[0-9a-f]{40}",obj.get("receipt","")) is not None,"Missing "+label+" receipt")
        require(obj["receipt"]==evidence["git_blob"],label+" approval/evidence mismatch")
    require(slots["manager_granted_bounds"]==p["bounds"],"Explicit grant must match every frozen bound")
    require(slots["explicit_one_attempt_authorization"] is True,"Root has not authorized the sole native attempt")
    require(slots["unknown_old_execution_acknowledged"] is True,"Unknown old execution must be explicitly acknowledged")
    claim=slots["current_claim"];ce=read(slots["claim_evidence"])
    require(claim_from_evidence(ce,slots.get("claim_json_path",[]))==claim,"Current claim must be literal genuine evidence")
    require(claim.get("taskId")==p["required_claim_taskId"] and claim.get("agentNumber")==370 and claim.get("status")=="active","Wrong current claim")
    require(type(claim.get("fence")) is int and claim["fence"]>0,"Missing current fence")
    require(type(claim.get("expiresAt")) is int,"Missing claim deadline")
    remaining_ms=math.ceil((p["bounds"]["active_ns"]+p["bounds"]["cleanup_ns"])/1000000)
    require(claim["expiresAt"]>=time.time_ns()//1000000+remaining_ms,"Claim lacks full active/cleanup room")
    pre_ref=slots["fresh_prelaunch"];pre=read(pre_ref)
    require(Path(pre_ref["path"]).parent==root/"preflight","Prelaunch is outside existing recovery root")
    require(pre_ref["git_blob"]!=fixed["expired_prelaunch"]["git_blob"],"Expired d198 observation cannot be reused")
    age=time.time_ns()-pre["created_unix_ns"]
    require(0<=age<=p["prelaunch_freshness_ns"],"Fresh prelaunch required; no automatic refresh")
    require(pre["status"]=="READY_FOR_EXPLICIT_MANAGER_ACTIVATION" and pre["native_processes_created"]==0,"Prelaunch not ready")
    require(pre["plan"]["git_blob"]==fixed["plan"]["git_blob"] and pre["controller"]["git_blob"]==fixed["controller"]["git_blob"],"Prelaunch pair changed")
    require(pre["old_observation"]["decision"]=="UNCHANGED_NONTERMINAL_OBSERVATION_ONLY","Old accepted/changed evidence must be reconciled")
    old_by={v["name"]:v for v in pre["old_observation"]["records"]}
    for name,path in p["original_observation"]["paths"].items():
        q=Path(path);now_exists=os.path.lexists(q);old=old_by[name]
        require(now_exists==old["exists"],"Old evidence existence changed; stop replacement")
        if now_exists:
            require(not q.is_symlink(),"Old evidence is a symlink")
            now=pin(q)
            require(all(now[k]==old["identity"][k] for k in ("bytes","sha256","git_blob")),"Old evidence bytes changed; stop replacement")
    old_result=json.loads(Path(p["original_observation"]["paths"]["result"]).read_text())
    require(old_result.get("status")=="RUNNING","Recovered outcome: stop replacement and ask manager to reconcile")
    require(not any(os.path.lexists(root/n) for n in ("ATTEMPT_STARTED.json","RESULT.json")),"Existing new-attempt evidence; no implicit retry")
    object_inodes=set()
    for dep in p["dependencies"]:
        verify(dep["object"]);q=Path(dep["object"]["path"]);st=q.lstat()
        require(not q.is_symlink() and stat.S_ISREG(st.st_mode),"Accepted object must be a regular file")
        require(st.st_mode&0o222==0,"Accepted local object is not read-only")
        object_inodes.add((st.st_dev,st.st_ino))
    for target in p["new_target_outputs"]:
        require(not os.path.lexists(target),"Target must be absent, including symlinks, so no accepted inode can be overwritten")
        require(Path(target).parent.resolve().is_relative_to((root/"objects").resolve()),"Target escaped object root")
    a={
      "schema":"manager365-N1122-isolated-recovery-final-activation-v1",
      "holder":370,"operator":388,
      "plan_git_blob":fixed["plan"]["git_blob"],"controller_git_blob":fixed["controller"]["git_blob"],
      "prelaunch_path":pre_ref["path"],"prelaunch_git_blob":pre_ref["git_blob"],
      "disposition_git_blob":fixed["disposition"]["git_blob"],
      "source_git_blob":fixed["source"]["git_blob"],"audit_git_blob":fixed["audit"]["git_blob"],
      "manager_activation":{k:manager[k] for k in ("agent","approved","receipt")},
      "root_activation":{k:ra[k] for k in ("holder","approved","receipt")},
      "independent_controller_review":{"status":"PASS","reviewer":386,"receipt":fixed["independent_binding"]["git_blob"],
        "controller_git_blob":fixed["controller"]["git_blob"],"plan_git_blob":fixed["plan"]["git_blob"]},
      "bounds":p["bounds"],"maximum_new_attempts":1,"claim":claim,
      "old_disposition":"ABANDONED_UNOBSERVED_NO_ACCEPTANCE",
      "unknown_old_execution_acknowledged":slots["unknown_old_execution_acknowledged"],
      "cost_model":"UNKNOWN_OLD_PLUS_MEASURED_NEW","combined_family_actual_bound":None,
      "constructor_input":pin(ip),"constructor":pin(__file__),
      "authority_evidence":{"manager":slots["manager_evidence"],"Root":slots["root_evidence"],"claim":slots["claim_evidence"]},
      "object_isolation":{"accepted_local_objects_read_only":True,"target_outputs_absent":True,"accepted_inode_count":len(object_inodes)},
      "authenticity_qualification":"Root370/manager365 must authenticate supplied authority before using this data-only constructor. Pinned bytes and copied approval fields alone do not confer authority.",
      "native_launches_by_constructor":0
    }
    # The writer creates a new file only; it never calls the controller or a native program.
    out=root/"FINAL_ACTIVATION.R1.json";data=(json.dumps(a,indent=2)+"\n").encode()
    with out.open("xb") as f:f.write(data);f.flush();os.fsync(f.fileno())
    fd=os.open(str(root),os.O_RDONLY)
    try:os.fsync(fd)
    finally:os.close(fd)
    print(json.dumps({"status":"ACTIVATION_FILE_CONSTRUCTED_FROM_SUPPLIED_AUTHORITY","activation":pin(out),"native_launches":0}))
if __name__=="__main__":main()
