#!/usr/bin/env python3
"""Preserve original2/3 salvage: two original proof products and one new full imported audit."""
import argparse,gzip,hashlib,io,json,os,tarfile
from pathlib import Path
def require(v,msg):
    if not v:raise ValueError(msg)
def ident(raw):return {"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def read(path):
    path=path.absolute();require(path.is_file() and not any(p.is_symlink() for p in [path,*path.parents]),"Ordinary file")
    return path.read_bytes()
def save(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():require(read(path)==raw,"Existing receipts remain exact")
    else:path.write_bytes(raw)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("packet","run","repository"):p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--expected-control",required=True);a=p.parse_args()
    require(os.environ.get("GITHUB_ACTIONS")=="true","Hosted publication preparation")
    require(os.environ.get("GITHUB_REF_NAME")=="research/serotine8-nongrowth-verify","Owned source branch")
    raw=read(a.packet/"control.json");require(ident(raw)["sha256"]==a.expected_control,"Frozen control")
    control=json.loads(raw);require(control["root_review"]["approved"] is True,"Root review")
    for name,pin in control["packet_files"].items():
        require(ident(read(a.packet/name))=={k:pin[k] for k in ("sha256","bytes")},"Packet identity")
    result_raw=read(a.run/"evidence/result.json");result=json.loads(result_raw)
    require(result["status"]=="TWO_SOURCE_THREE_ENDPOINT_ORIGINAL_PRODUCTS_IMPORTED_AUDIT_PASS","Cohort acceptance required")
    require(result["source_commit"]==os.environ["GITHUB_SHA"] and result["control_sha256"]==a.expected_control,"Source/run binding")
    require(result["new_module_count"]==2 and result["new_endpoint_count"]==3 and result["native_processes"]==1,"Exact scope")
    require(result["fresh_module_count"]==0 and result["fresh_compiles"]==0 and result["fresh_replays"]==0 and result["fresh_audits"]==1 and result["partial_reused_module_count"]==2 and result["partial_replays_repeated"] is False and result["partial_bytes_unchanged"] is True,"Fixed partial reuse")
    require(result["partial_target_reuse"]==control["partial_target_reuse"],"Original partial provenance")
    require(result["original_module_count"]==86 and result["old_compiles"]==result["old_replays"]==0,"Original proof reuse")
    require(result["all_original_bytes_unchanged"] and result["all_reused_object_bytes_unchanged_after_audit"],"Full byte preservation")
    require(result["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200} and len(result["cpu_affinity"])==1,"Resources")
    require(result["toolchain"]==control["toolchain"] and result["checker_commit"]==control["checker_commit"] and result["runtime"]==control["runtime"],"Runtime pins")
    for filename,sha in json.loads(read(a.run/"evidence/snapshots.json")).items():
        require(ident(read(Path(filename)))["sha256"]==sha,"Final immutable snapshot")
    require([r["stage"] for r in result["records"]]==["audit"],"Exactly one fresh imported audit stage")
    require(all(r["status"]=="PASS" and r["exit_code"]==0 for r in result["records"]),"Every phase passed")
    require([r["stage"] for r in result["original_partial_records"]]==["compile","replay"]*2 and all(r["status"]=="PASS" and r["exit_code"]==0 for r in result["original_partial_records"]),"Four original successful stages retained")
    eps=[ep for t in control["targets"] for ep in t["endpoints"]]
    require(set(result["axioms"])==set(eps) and len(result["axioms"])==3,"Three complete endpoints")
    require(all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in result["axioms"].values()),"Allowed axioms")
    entries={"ImportedExpandedAudit.lean":read(a.run/"ImportedExpandedAudit.lean"),
             "evidence/control.json":raw,"evidence/result.json":result_raw}
    require(len(result["targets"])==2,"Two original target results")
    for index,(target,accepted) in enumerate(zip(control["targets"],result["targets"])):
        module=target["module"];rel=module.replace(".","/")
        source=read(a.run/"work/new_sources"/(rel+".lean"));obj=read(a.run/"work/new_lib"/(rel+".olean"))
        require(accepted["module"]==module and accepted["source_sha256"]==target["sha256"]==ident(source)["sha256"],"Source binding")
        require(accepted["object_sha256"]==ident(obj)["sha256"] and accepted["object_bytes"]==len(obj),"Object binding")
        require(accepted["endpoints"]==target["endpoints"],"Endpoint binding")
        require(accepted["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_EXPANDED_IMPORTED_AUDIT_PASS","Target acceptance")
        entries["sources/"+rel+".lean"]=source;entries["lib/"+rel+".olean"]=obj
        origin=a.run/"partial_reuse/original_receipts"
        archive_prefix="original_partial_stages/"
        expected_origin="REUSED_ORIGINAL_STRICT_COMPILE_AND_OFFICIAL_REPLAY"
        require(accepted["execution_origin"]==expected_origin,"Accurate execution provenance")
        for stage in ("compile","replay"):
            stem="targets/"+module+"/evidence/"+stage
            for suffix in ("json","log"):
                n=stem+"."+suffix;entries[archive_prefix+n]=read(origin/n)
            rr=json.loads(entries[archive_prefix+stem+".json"])
            require(rr["log_sha256"]==ident(entries[archive_prefix+stem+".log"])["sha256"],"Log binding")
            require(rr["object_sha256"]==ident(obj)["sha256"],"Stage object identity")
    for name in ["evidence/dependency-reuse.json","evidence/dependency_manifest.json","evidence/snapshots.json","evidence/audit-selection.json",
                 "cohort_audit/evidence/audit.json","cohort_audit/evidence/audit.log"]:
        entries[name]=read(a.run/name)
    require(ident(entries["ImportedExpandedAudit.lean"])["sha256"]==control["audit"]["sha256"]==result["audit_source_sha256"],"Expanded audit binding")
    require(result["original_full_audit_sha256"]==control["original_full_audit"]["sha256"]
            and result["original_full_four_cohort_accepted"] is False
            and result["excluded_witness_module"]=="P196.Direct196Nongrowth.Original1110OddBlockWitness",
            "Only the original two products receive this three-type audit acceptance")
    require(ident(entries["evidence/audit-selection.json"])["sha256"]==result["audit_selection_sha256"],
            "Original-to-selected full-type provenance")
    audit_receipt=json.loads(entries["cohort_audit/evidence/audit.json"])
    require(audit_receipt==result["records"][0] and audit_receipt["log_sha256"]==ident(entries["cohort_audit/evidence/audit.log"])["sha256"],
            "Sole fresh audit raw receipt and log binding")
    partial=control["partial_target_reuse"]
    entries["original_partial_proofs/original_partial_two_module_cache.tar.gz"]=read(a.packet/partial["archive_path"])
    entries["original_partial_proofs/manifest.json"]=read(a.packet/partial["manifest_path"])
    require(ident(entries["original_partial_proofs/original_partial_two_module_cache.tar.gz"])=={k:partial["pin"][k] for k in ("sha256","bytes")},"Exact original partial portable archive")
    original_audit=read(a.packet/control["original_full_audit"]["path"])
    require(ident(original_audit)=={k:control["original_full_audit"][k] for k in ("sha256","bytes")},
            "Original full four-type audit remains historical provenance")
    entries["original_partial_proofs/OriginalFourEndpointAudit.lean.txt"]=original_audit
    archive=io.BytesIO()
    with gzip.GzipFile(filename="",mode="wb",compresslevel=9,mtime=0,fileobj=archive) as gz:
      with tarfile.open(fileobj=gz,mode="w|",format=tarfile.USTAR_FORMAT) as tar:
       for name,data in sorted(entries.items()):
        row=tarfile.TarInfo(name);row.size=len(data);row.mtime=row.uid=row.gid=0;row.uname=row.gname="";row.mode=0o644;row.type=tarfile.REGTYPE
        tar.addfile(row,io.BytesIO(data))
    payload=archive.getvalue();require(len(payload)<80*1024**2,"Bounded durable archive")
    dest=a.repository/"reports/research/Direct196OddBlockSalvage/cohorts"/result["source_commit"]
    save(dest/"verification.json",result_raw);save(dest/"accepted_new_module_cache.tar.gz",payload)
    manifest={"schema":"oddblock-two-original-products-three-endpoint-audit-accepted-cache-v1",
      "status":result["status"],"source_commit":result["source_commit"],"run_id":result["run_id"],
      "control_sha256":a.expected_control,"module_count":2,"audited_endpoint_count":3,"targets":result["targets"],
      "original_dependency_count":86,"old_compiles":0,"old_replays":0,"native_processes":1,
      "fresh_module_count":0,"fresh_compiles":0,"fresh_replays":0,"fresh_audits":1,"partial_reused_module_count":2,"partial_replays_repeated":False,"partial_target_reuse":partial,
      "source_status":"Two byte-identical original strict-compiled and officially replayed products; one fresh complete three-type imported audit passed. No fresh compile or replay. Failed witness and original four-type cohort remain unaccepted. P196 remains unresolved.",
      "original_full_audit_sha256":control["original_full_audit"]["sha256"],
      "original_full_four_cohort_accepted":False,
      "excluded_witness_module":"P196.Direct196Nongrowth.Original1110OddBlockWitness",
      "files":{"accepted_new_module_cache.tar.gz":ident(payload),"verification.json":ident(result_raw)},
      "archive_members":[{"path":n,**ident(b)} for n,b in sorted(entries.items())],"publish_to_main":False,
      "no_synthetic_lake_traces":True,"original_dependency_manifest_sha256":ident(read(a.packet/"dependency_manifest.json"))["sha256"]}
    save(dest/"accepted_new_module_cache_manifest.json",(json.dumps(manifest,sort_keys=True,indent=2)+"\n").encode())
    print(json.dumps({"status":"DURABLE_RECEIPTS_PREPARED_FOR_OWNED_BRANCH","directory":str(dest),"archive":ident(payload)}))
if __name__=="__main__":main()

