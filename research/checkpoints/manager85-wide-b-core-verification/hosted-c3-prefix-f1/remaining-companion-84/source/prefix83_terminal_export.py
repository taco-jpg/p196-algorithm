#!/usr/bin/env python3
"""Complete original prefix83 terminal export; no native calls or receipt reconstruction."""
import argparse,base64,hashlib,json,os,re,stat,sys,uuid
from pathlib import Path
CHUNK=3*1024*1024
MAX_FILE=64*1024*1024
MAX_RAW=96*1024*1024
MAX_EXPORT=144*1024*1024
MAX_ROWS=512
MODULES=("P196Research82.BWideCThreeTenEightTerminalExclusion",)
def need(ok,message):
    if not ok:raise ValueError(message)
def canonical(v):return (json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
def sha(raw):return hashlib.sha256(raw).hexdigest()
def regular(path,limit=MAX_FILE):
    need(path.is_absolute() and path.resolve()==path,"Absolute no-link evidence path")
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC)
    with os.fdopen(fd,"rb") as stream:
        before=os.fstat(stream.fileno())
        need(stat.S_ISREG(before.st_mode) and before.st_size<=limit,"Regular bounded evidence")
        chunks=[];count=0
        while True:
            b=stream.read(1048576)
            if not b:break
            count+=len(b);need(count<=limit,"Evidence bound");chunks.append(b)
        after=os.fstat(stream.fileno())
    need(count==before.st_size and (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==
         (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns),"Evidence changed")
    return b"".join(chunks)
def write(path,raw):
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    try:
        view=memoryview(raw)
        while view:
            n=os.write(fd,view[:1048576]);need(n>0,"Export write");view=view[n:]
        os.fsync(fd)
    finally:os.close(fd)
def main():
    p=argparse.ArgumentParser();p.add_argument("--root",type=Path,required=True)
    p.add_argument("--data-output",type=Path,required=True);a=p.parse_args()
    suffix=os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"]
    need(a.root==Path(os.environ["RUNNER_TEMP"])/("manager181-hosted-prefix83-"+suffix)
         and a.root.resolve()==a.root,"Exact actual prefix83 root")
    need(a.data_output==Path(os.environ["RUNNER_TEMP"])/("manager85-data-recovery-"+suffix)/"output",
         "Exact actual DATA root")
    dest=a.root/"terminal-export";dest.mkdir(mode=0o700)
    selected=[];exports=[];errors=[];totals={"raw":0,"export":0}
    def frame(label,raw):
        meta={"label":label,"bytes":len(raw),"sha256":sha(raw)}
        print("@@BEGIN_MANAGER85_TEXT "+json.dumps(meta,sort_keys=True))
        sys.stdout.write(raw.decode("utf-8"))
        if not raw.endswith(b"\n"):sys.stdout.write("\n")
        print("@@END_MANAGER85_TEXT "+json.dumps({"label":label,"sha256":meta["sha256"]},sort_keys=True))
    def expose(label,path,required=False,binary=False):
        row={"label":label,"path":str(path),"required":required};selected.append(row)
        try:
            if not os.path.lexists(path):
                row["status"]="MISSING_REQUIRED" if required else "NOT_PRESENT_OBSERVED"
                if required:errors.append(dict(row))
                return
            raw=regular(path);totals["raw"]+=len(raw)
            need(totals["raw"]<=MAX_RAW,"Selected raw bound")
            row.update(status="COMPLETE_ORIGINAL_BYTES",bytes=len(raw),sha256=sha(raw))
            try:text=None if binary else raw.decode("utf-8")
            except UnicodeDecodeError:text=None
            literal=text is not None and len(raw)<=8*1024*1024
            pieces=[raw] if literal else [raw[i:i+CHUNK] for i in range(0,len(raw),CHUNK)] or [b""]
            for i,piece in enumerate(pieces):
                out=piece if literal else canonical({"schema":"manager85-original-byte-chunk-v1",
                    "original_label":label,"original_path":str(path),"whole_bytes":len(raw),
                    "whole_sha256":sha(raw),"chunk_index":i,"chunk_count":len(pieces),
                    "offset":i*CHUNK,"bytes":len(piece),"sha256":sha(piece),
                    "encoding":"base64","content":base64.b64encode(piece).decode("ascii")})
                totals["export"]+=len(out)
                need(len(exports)<MAX_ROWS and totals["export"]<=MAX_EXPORT,"Complete export bound")
                name=f"{len(exports):04d}.json" if not literal else f"{len(exports):04d}.txt"
                write(dest/name,out)
                item={"path":name,"label":label+(f"/chunk-{i}" if not literal else ""),
                      "bytes":len(out),"sha256":sha(out),"original_complete":True}
                exports.append(item);frame(item["label"],out)
        except BaseException as exc:
            row.update(status="NOT_EXPORTED_COMPLETE",error_type=type(exc).__name__,error=str(exc)[:512])
            errors.append(dict(row))
    stop=uuid.uuid4().hex;print("::stop-commands::"+stop)
    try:
        for name in ("final_result.json","source_inventory.json","compatible_restore_map.json",
                     "old95_evidence/receipt.json","runtime_evidence/materialization-result.json",
                     "runtime_evidence/materialization-journal.jsonl","workspace-bootstrap.json","all_acquisitions.json"):
            expose("DATA/"+name,a.data_output/name,True)
        for name in ("workflow/source-acquisition-result.json","workflow/prefix83-materialization-result.json",
            "host-admission/host-admission.json",
            "workflow/prefix83-preflight-result.json",
            "execution/preflight/guard-result.json","execution/preflight/guard.full.log",
            "workflow/native_outer_prelaunch.json","workflow/native_outer_started.json",
            "workflow/native_outer_terminal.json","workflow/native.full.log",
            "workflow/prepare.outer.json","workflow/wait.outer.json",
            "state/readiness.json","state/readiness-publication.json","state/authorization.template.json",
            "state/authorization.json","state/claim.json","state/independent_review.json",
            "state/independent_source_review.json","state/current_scope.json","state/priority_order.json",
            "state/fresh_census.json","state/serialized_handoff.json","state/final_grant.json",
            "state/root-public-inputs.json","state/actual-grant-delivery.json",
            "state/pre-invocation-local-census.json","state/grant-bridge-result.json",
            "state/transport-config.json","state/bridge-failure.json",
            "original83-host-admission/host-admission.json",
            "workflow/original83-packet-restoration.json",
            "accepted-first/restoration.json"):
            expose("PREFIX83/"+name,a.root/name)
        outer_path=a.root/"workflow/native_outer_terminal.json"
        outer=json.loads(regular(outer_path)) if outer_path.exists() else {}
        auth_path=a.root/"state/authorization.json"
        auth=json.loads(regular(auth_path)) if auth_path.exists() else {}
        label=auth.get("attempt_id")
        if label is not None:
            need(isinstance(label,str) and re.fullmatch(r"prefix83_[A-Za-z0-9][A-Za-z0-9_-]{0,56}",label),
                 "Exact original attempt label")
            if outer.get("controller_invocations")==1:need(outer["attempt_id"]==label,"Outer/authorization attempt mismatch")
            packet=a.root/"execution/packet";attempt=a.root/"execution/attempts"/label
            manifest=json.loads(regular(packet/"input-manifest.json"))
            need(tuple(t["module"] for t in manifest["targets"])==MODULES,"Exact remaining one-module export scope")
            for name in ("gate.py","original_gate.py","intake.py","prefix83_intake_adapter.py",
                         "native_authority_adapter.py","input-manifest.json",
                         "evidence/runtime_fresh_intake.json","evidence/input-contract.json"):
                expose("PACKET/"+name,packet/name,True)
            alloc=manifest["native_allocation_receipt"]["path"]
            expose("PACKET/"+alloc,packet/alloc,True)
            for name in (manifest["native_allocation_event_record"]["path"],
                         manifest["accepted_prefix"]["handoff_record"]["path"],
                         manifest["accepted_prefix"]["checked_acceptance_record"]["path"],
                         manifest["remaining_source_repair"]["independent_review_record"]["path"],
                         manifest["original83_baseline_manifest_record"]["path"],
                         manifest["source_allocation_amendment"]["complete_amendment_record"]["path"],
                         manifest["source_allocation_amendment"]["event_record"]["path"],
                         manifest["source_allocation_amendment"]["resolved_record"]["path"]):
                expose("PACKET/"+name,packet/name,True)
            evidence=attempt/"evidence";inp=attempt/"inputs"
            for name in ("receipt.json","runtime-before.json","runtime-after.json",
                         "activation-authorization.json","claim.json","independent_review.json",
                         "fresh_census.json","serialized_handoff.json","final_grant.json",
                         "input-manifest.json","accepted-input-materialization.json","host_admission.json",
                         "current_scope.json","priority_order.json",
                         "original95-materialization.json"):
                expose("NATIVE/"+name,evidence/name,False)
            expose("INPUT/input-context.json",inp/"input-context.json",attempt.exists())
            first=manifest["accepted_prefix"]["row"]
            expose("INPUT/"+first["source_path"],inp/first["source_path"],attempt.exists())
            expose("INPUT/"+first["object_path"],inp/first["object_path"],attempt.exists(),True)
            aggregate=json.loads(regular(evidence/"receipt.json")) if (evidence/"receipt.json").exists() else {}
            actual={r["module"]:r for r in aggregate.get("modules",[])}
            need(set(actual)<=set(MODULES),"Unexpected actual module")
            for target in manifest["targets"]:
                module=target["module"];row=actual.get(module,{})
                expose("PACKET/"+target["packet_source_path"],packet/target["packet_source_path"],True)
                expose("PACKET/"+target["audit_path"],packet/target["audit_path"],True)
                src=inp/target["source_path"]
                expose("INPUT/"+target["source_path"],src,attempt.exists())
                for ext in (".olean",".ilean",".c"):
                    obj=src.with_suffix(ext)
                    expose("INPUT/"+obj.relative_to(inp).as_posix(),obj,
                           ext==".olean" and row.get("status")=="PASS_SCOPED",ext in (".olean",".ilean"))
                out=evidence/module
                expose("NATIVE/"+module+"/receipt.json",out/"receipt.json",module in actual)
                expose("NATIVE/"+module+"/ImportedAudit.lean",out/"ImportedAudit.lean",row.get("status")=="PASS_SCOPED")
                stages={s["name"] for s in row.get("stages",[])}
                need(stages<={"compile","official-replay","imported-audit"},"Unexpected native stage")
                for stage,post in (("compile","after-compile"),("official-replay","after-replay"),("imported-audit","after-audit")):
                    for ext in (".json",".log"):
                        expose("NATIVE/"+module+"/"+stage+ext,out/(stage+ext),stage in stages)
                    expose("NATIVE/"+module+"/"+post+".json",out/(post+".json"),row.get("status")=="PASS_SCOPED")
        else:
            selected.append({"status":"NO_AUTHORIZED_ATTEMPT_RECORD_OBSERVED","native_stage_count":"UNKNOWN",
                             "historical6851_outcome":"UNKNOWN","acceptance_inferred":False})
    except BaseException as exc:
        errors.append({"error_type":type(exc).__name__,"error":str(exc)[:512]})
    finally:print("::"+stop+"::")
    result={"schema":"manager181-prefix83-complete-original-evidence-export-v1",
            "status":"COMPLETE_SELECTED_ORIGINAL_EVIDENCE_NO_ACCEPTANCE" if not errors else
                     "INCOMPLETE_EXPORT_ORIGINAL_ARTIFACT_RETAINED",
            "native_calls_by_exporter":0,"new_acceptance":False,"reconstructed_receipts":0,
            "bounds":{"max_file":MAX_FILE,"raw_total":MAX_RAW,"export_total":MAX_EXPORT,"max_rows":MAX_ROWS},
            "totals":totals,"original_selection":selected,"files":exports,"errors":errors,
            "historical6851_outcome":"UNKNOWN_UNRECEIPTED_NATIVE_BOUNDARY"}
    raw=canonical(result);write(dest/"export-inventory.json",raw);frame("EXPORT/export-inventory.json",raw)
    return 0 if not errors else 1
if __name__=="__main__":raise SystemExit(main())
