#!/usr/bin/env python3
"""Restore only the exact accepted run59 carrier and its original provenance."""
import argparse,hashlib,json,os,pathlib,re,stat,subprocess,tarfile
EXPECTED_PLAN="2b16cd03e705097b615fc4b2e30eeed2ae1c8856a3d6b8ba12f7b1e6d907c75f"
EXPECTED_INVENTORY="0cef6a16509f7155f731f75ec2439f970c40a164526fe92218694ec371c4dec8"
ORIGINAL_COMMIT="a5abe5952bf783755d0c3f8f12e7aca892a38e71"
ORIGINAL_PATH="research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51716954989-1/actual-evidence.tar.gz"
ARCHIVE_BYTES=55843397
ARCHIVE_SHA="0857565decbff41ba1ad09a68a274ac77f635a094d44396694cd17d53a61297a"
def need(ok,message):
    if not ok:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def unique(pairs):
    out={}
    for key,value in pairs:
        need(key not in out,"Duplicate JSON key");out[key]=value
    return out
def js(raw):return json.loads(raw.decode("utf-8"),object_pairs_hook=unique)
def safe(name):
    need(isinstance(name,str) and bool(name) and "\x00" not in name and "\\" not in name,"Invalid path")
    p=pathlib.PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and str(p)==name,"Unsafe path")
    return name
def read(path):
    need(all(not p.is_symlink() for p in (path,*path.parents)),"Linked input")
    st=path.stat();need(stat.S_ISREG(st.st_mode) and st.st_size<=256*1024**2,"Invalid input size/type")
    raw=path.read_bytes();need(len(raw)==st.st_size,"Input changed")
    return raw
def pin(raw,row):
    need(type(row["bytes"]) is int and 0<=row["bytes"]<=256*1024**2 and len(raw)==row["bytes"],"Byte-length mismatch")
    need(sha(raw)==row["sha256"],"SHA256 mismatch")
    return raw
def write(path,raw):
    need(all(not p.is_symlink() for p in (path,*path.parents)),"Linked output")
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:f.write(raw)
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--packet",required=True);ap.add_argument("--output",required=True)
    a=ap.parse_args();packet=pathlib.Path(os.path.abspath(a.packet));out=pathlib.Path(os.path.abspath(a.output))
    need(not out.exists() and not out.is_symlink() and not out.is_relative_to(packet),"Fresh carrier directory required")
    control_raw=read(packet/"inputs.json")
    need(sha(control_raw)==os.environ["P196_EXPECTED_INPUTS_SHA256"],"Input manifest identity mismatch")
    control=js(control_raw)
    need(control["schema"]=="r93-archival-inputs-v1" and set(control["carriers"])=={"Run59"} and
         len(control["import_manifests"])==3,"Exact run59 input scope required")
    pref=control["selection_plan"];need(pref["path"]=="direct196-selection.json","Unexpected selection path")
    plan_raw=pin(read(packet/pref["path"]),pref);need(sha(plan_raw)==EXPECTED_PLAN,"Selection plan changed")
    plan=js(plan_raw);old=plan["accepted59"]
    need(plan["status"]=="BOUND_ORIGINAL_ACCEPTED_IMPORTS" and plan["expected_accepted_import_count"]==243 and
         plan["old_dependency_builds"]==0 and plan["old_dependency_replays"]==0,"Unaccepted or enlarged scope")
    origin=old["archive"]
    need(origin["kind"]=="repository_file" and origin["format"]=="tar.gz" and
         origin["commit"]==ORIGINAL_COMMIT and origin["path"]==ORIGINAL_PATH and
         origin["bytes"]==ARCHIVE_BYTES and origin["sha256"]==ARCHIVE_SHA,"Original carrier identity changed")
    carrier=control["carriers"]["Run59"]
    need(carrier["path"]=="r93-direct196-run59-original.tar.gz" and
         carrier["bytes"]==ARCHIVE_BYTES and carrier["sha256"]==ARCHIVE_SHA and
         carrier.get("format","tar.gz")=="tar.gz","Carrier control differs")
    ir=old["inventory"];need(ir["path"]=="original59/SHA256SUMS.json","Unexpected original inventory")
    inventory_raw=pin(read(packet/ir["path"]),ir)
    need(sha(inventory_raw)==EXPECTED_INVENTORY,"Original inventory changed")
    inventory=js(inventory_raw);need(len(inventory)==1007,"Original member count changed")
    summary_ref=old["summary"];need(summary_ref["path"]=="original59/SUMMARY.json","Unexpected original summary")
    summary_raw=pin(read(packet/summary_ref["path"]),summary_ref);summary=js(summary_raw)
    need(summary["archive_bytes"]==ARCHIVE_BYTES and summary["archive_sha256"]==ARCHIVE_SHA and
         summary["member_count"]==1007 and summary["workflow_run_id"]=="51716954989" and
         summary["source_commit"]=="55eb618dfec8e92cdf23c469b24fc61fe8a00182","Original summary differs")
    rows=[]
    for ref in control["import_manifests"]:
        document=js(pin(read(packet/safe(ref["path"])),ref))
        need(document["schema"]=="r93-accepted-imports-v1","Unexpected import schema")
        rows.extend(document["modules"])
    need(len(rows)==243 and len({r["module"] for r in rows})==243,"Exact original module scope required")
    for row in rows:
        for kind in ("source","object","trace"):
            if kind not in row:continue
            ref=row[kind];need("path" not in ref and ref["carrier"]=="Run59","Only original archive members allowed")
            member=safe(ref["member"])
            need(member in inventory and inventory[member]=={"bytes":ref["bytes"],"sha256":ref["sha256"]},
                 "Original imported file differs from original inventory")
        for evidence in row["evidence"]:
            ref=evidence["file"];need("path" not in ref and ref["carrier"]=="Run59","Original receipt must be archived")
            member=safe(ref["member"])
            need(member in inventory and inventory[member]=={"bytes":ref["bytes"],"sha256":ref["sha256"]},
                 "Original acceptance file differs from inventory")
    preserved=old["preserved_members"];destinations=set()
    for member,ref in preserved.items():
        safe(member);dest=safe(ref["path"])
        need(dest not in destinations and inventory.get(member)=={"bytes":ref["bytes"],"sha256":ref["sha256"]},
             "Original provenance mapping differs")
        destinations.add(dest)
    need(len(preserved)==245,"Original provenance preservation scope changed")
    out.mkdir(parents=True)
    root=pathlib.Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
    probe=subprocess.run(["git","cat-file","-e",ORIGINAL_COMMIT+":"+ORIGINAL_PATH],cwd=root,capture_output=True)
    if probe.returncode:
        subprocess.run(["git","fetch","--no-tags","--depth=1","origin",ORIGINAL_COMMIT],
                       cwd=root,check=True,timeout=180)
    archive=pin(subprocess.check_output(["git","show",ORIGINAL_COMMIT+":"+ORIGINAL_PATH],cwd=root),carrier)
    archive_path=out/carrier["path"];write(archive_path,archive);del archive
    seen=set();all_names=set();total=0;copied=0
    with tarfile.open(archive_path,mode="r:gz") as handle:
        for item in handle:
            need(item.isdir() or item.isfile(),"Nonregular original archive member")
            name=item.name
            while name.startswith("./"):name=name[2:]
            if item.isdir():name=name.rstrip("/")
            if not name and item.isdir():continue
            safe(name);need(name not in all_names,"Repeated archive member");all_names.add(name)
            need(type(item.size) is int and 0<=item.size<=256*1024**2 and
                 (not item.isdir() or item.size==0),"Invalid original member size")
            total+=item.size;need(total<=512*1024**2 and len(all_names)<=10000,"Original archive expansion limit")
            if item.isdir():continue
            need(name in inventory,"Unlisted original archive member")
            with handle.extractfile(item) as f:raw=pin(f.read(256*1024**2+1),inventory[name])
            seen.add(name)
            if name in preserved:
                ref=preserved[name];write(out/"original-provenance"/ref["path"],pin(raw,ref));copied+=1
    need(seen==set(inventory) and copied==245,"Incomplete original archive preservation")
    write(out/"original-provenance/run59/SHA256SUMS.json",inventory_raw)
    write(out/"original-provenance/run59/SUMMARY.json",summary_raw)
    payload=old["provenance_payload_map"];need(payload["path"]=="payload-preservation.json","Original payload map path")
    pin(read(out/"original-provenance"/payload["path"]),payload)
    receipt={"schema":"r93-original-run59-carrier-restoration-v1",
        "status":"ORIGINAL_ACCEPTED_RUN59_CARRIER_RESTORED_NO_PROOF_EXECUTION",
        "selection_plan_sha256":sha(plan_raw),"inputs_sha256":sha(control_raw),
        "archive":{"original_commit":ORIGINAL_COMMIT,"original_path":ORIGINAL_PATH,**carrier},
        "archive_member_count":len(seen),"accepted_import_count":243,
        "accepted_dependency_builds":0,"accepted_dependency_replays":0,"native_proof_runs":0,
        "original_provenance_preservation":{"members":copied,"inventory_and_summary":2,
             "map_bytes":payload["bytes"],"map_sha256":payload["sha256"],
             "preserved_member_paths":preserved},
        "scope":"Reuses actual run59 source/object/trace bytes and historical receipts unchanged. The new gate alone compiles/replays/audits two new callers."}
    write(out/"restoration.json",(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode())
    print(json.dumps({"status":receipt["status"],"accepted_import_count":243,
        "original_members_checked":len(seen),"provenance_files":copied+2,
        "old_builds":0,"old_replays":0,"native_proof_runs":0},sort_keys=True))
if __name__=="__main__":main()
