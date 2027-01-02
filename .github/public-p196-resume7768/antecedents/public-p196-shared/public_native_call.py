#!/usr/bin/env python3
"""Bound one public native call; retain exact output and same-object evidence."""
from pathlib import Path
import fcntl
import hashlib
import importlib.util
import json
import os
import sys

COMMON_PIN = {"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"}

def load_common():
    path = Path(__file__).resolve().with_name("public_common.py")
    raw = path.read_bytes()
    observed = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
                "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if observed != COMMON_PIN:
        raise ValueError("Exact public utility source required")
    spec = importlib.util.spec_from_file_location("public_common",path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module

C = load_common()

def reserve(directory):
    lock_path = directory / "calls.lock"
    with lock_path.open("r+b") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        state_path = directory/"calls.json"
        state = C.strict(state_path.read_bytes())
        C.need(type(state["count"]) is int and state["count"] < C.LIMITS["native_calls"],
               "Finite native call domain exceeded")
        quota = min(C.LIMITS["native_log"],C.LIMITS["evidence_total"]-state["bytes"]-state["reserved"])
        C.need(quota > 0, "Native diagnostic byte budget exhausted")
        state["count"] += 1; state["reserved"] += quota
        C.atomic(state_path,state)
        return state["count"],quota

def release(directory, quota, count):
    with (directory/"calls.lock").open("r+b") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        path = directory/"calls.json"
        state = C.strict(path.read_bytes())
        state["reserved"] -= quota; state["bytes"] += count
        C.need(state["reserved"] >= 0, "Invalid reservation release")
        C.atomic(path,state)

def selected_compilation(context,args,repo):
    """Only the current batch may compile a tracked P196 source; imports are products."""
    domain=context.get("compilation_domain")
    if domain is None:return None
    C.need(isinstance(domain,dict) and set(domain)=={"schema","selection","source","partition","modules"}
           and domain["schema"]=="p196.public-full.fresh-compilation-domain.v1"
           and isinstance(domain["modules"],list) and domain["modules"]==sorted(set(domain["modules"]))
           and all(isinstance(n,str) and C.MODULE.fullmatch(n) for n in domain["modules"]),
           "Exact current compilation domain")
    root=repo/"lean";selected=[]
    for value in args:
        if value.startswith("-") or not value.endswith(".lean"):continue
        candidate=Path(os.path.abspath(value))
        if not candidate.is_relative_to(root/"P196"):continue
        C.need(candidate.resolve()==candidate
               and not any(p.is_symlink() for p in candidate.parents if p.is_relative_to(root)),
               "No substituted current module path")
        module=candidate.relative_to(root).as_posix()[:-5].replace("/",".")
        C.need(module in domain["modules"],"Previously compiled or unselected P196 source cannot be rebuilt")
        selected.append({"module":module,"path":candidate,"identity":C.file_pin(candidate)})
    C.need(len(selected)<=1,"One exact current source per compiler call")
    return selected[0] if selected else None

def main():
    C.need(len(sys.argv)>=7 and sys.argv[1]=="--context" and sys.argv[3]=="--sha256"
           and sys.argv[5]=="--kind" and "--" in sys.argv[7:], "Exact public tool CLI")
    context_path = Path(sys.argv[2]).resolve()
    raw = context_path.read_bytes()
    C.need(len(raw)<=262144 and hashlib.sha256(raw).hexdigest()==sys.argv[4],
           "Immutable same-job tool context")
    context=C.strict(raw)
    C.need(context["schema"]=="p196.public-full.native-context.v1"
           and context["private_restore"] is False and context["inherited_replay_credit"]==0,
           "Public-only context")
    kind=sys.argv[6]; delimiter=sys.argv.index("--",7); args=sys.argv[delimiter+1:]
    C.need(delimiter==7 and kind in ["lean","checker"]+["audit:"+r["name"] for r in context["audits"]],
           "Exact call class")
    repo=Path(context["repo"]).resolve(); evidence=Path(context["evidence"]).resolve()
    C.need(evidence.is_relative_to(Path(context["runner_temp"]).resolve()) and not evidence.is_relative_to(repo),
           "External owned evidence root")
    C.need(str(Path.cwd().resolve()) in context["allowed_working_directories"], "Selected public native working directory")
    C.match(__file__,context["native_call_source"],1048576)
    C.match(Path(__file__).with_name("public_common.py"),COMMON_PIN,1048576)
    target = context["checker"] if kind=="checker" else context["lean"]
    C.match(target["native_path"],target["native_identity"])
    C.match(target["bounded_path"],target["bounded_identity"],1048576)
    effective = list(args)
    audit_row = None
    if kind.startswith("audit:"):
        audit_row=next(r for r in context["audits"] if "audit:"+r["name"]==kind)
        effective=C.audit_arguments(audit_row,repo,args)
        target=context["audit"]
        C.match(target["bounded_path"],target["bounded_identity"],1048576)
        C.match(repo/audit_row["path"],audit_row["identity"],1048576)
    if kind=="checker":
        C.need(len(args)==1 and (args[0]=="Init.Prelude" or C.MODULE.fullmatch(args[0])),
               "One exact official checker target")
    compilation=selected_compilation(context,args,repo) if kind=="lean" else None
    before=C.replay_object(repo,args[0],context["toolchain"]) if kind=="checker" and args[0].startswith("P196.") else None
    C.enable_reaping()
    number,quota=reserve(evidence)
    directory=evidence/"calls"/("call-%05d"%number)
    record=None
    try:
        environment=dict(os.environ)
        for key in list(environment):
            if key.startswith(("GITHUB_","ACTIONS_")) or any(s in key.upper() for s in ("TOKEN","SECRET","PASSWORD","CREDENTIAL")):
                environment.pop(key,None)
        record=C.run([target["bounded_path"],*effective],Path.cwd(),environment,directory,1205,
                     log_cap=quota,forward=True,
                     metadata={"kind":kind,"original_arguments":args,"effective_arguments":effective,
                               "context":C.pin(raw),"native":target["native_identity"],
                               "object_before":before,"object_after":None,
                               "compilation_module":None if compilation is None else compilation["module"],
                               "compilation_source_before":None if compilation is None else compilation["identity"],
                               "compilation_source_after":None,
                               "literal_source":None if audit_row is None else audit_row["identity"],
                               "per_module_wall_seconds":1200,"per_module_address_space":8589934592})
        try:
            C.match(target["native_path"],target["native_identity"])
            C.match(target["bounded_path"],target["bounded_identity"],1048576)
            C.need(context_path.read_bytes()==raw,"Context changed during native call")
            after=C.replay_object(repo,args[0],context["toolchain"]) if before is not None else None
            record["metadata"]["object_after"]=after
            C.need(before==after,"Official replay object or trace changed during call")
            if compilation is not None:
                source_after=C.file_pin(compilation["path"])
                C.need(source_after==compilation["identity"],"Current source changed during compilation")
                record["metadata"]["compilation_source_after"]=source_after
            if audit_row is not None:
                C.match(repo/audit_row["path"],audit_row["identity"],1048576)
        except BaseException as error:
            record["status"]="FAILED_OR_INCOMPLETE"
            record["post_identity_error"]={"type":type(error).__name__,"message":str(error)}
        C.atomic(directory/"receipt.json",record)
        if record["status"]=="PASSED":
            return 0
        result=record.get("returncode")
        return result if type(result) is int and 1<=result<=255 else 1
    finally:
        if record is not None:
            count=sum(r["bytes"] for r in record["streams"].values())
            release(evidence,quota,count)

if __name__=="__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        print("Public native-call refusal: "+type(error).__name__+": "+str(error),file=sys.stderr,flush=True)
        raise
