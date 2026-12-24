#!/usr/bin/env python3
"""Authenticate an actual CI ZIP and report exported imports; never execute members."""
import argparse,hashlib,json,stat,zipfile
from pathlib import Path,PurePosixPath
def digest(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda:f.read(1<<20),b""): h.update(b)
    return h.hexdigest()
p=argparse.ArgumentParser()
p.add_argument("zip",type=Path);p.add_argument("sha256");p.add_argument("size",type=int)
p.add_argument("output",type=Path)
a=p.parse_args()
assert a.zip.stat().st_size==a.size and digest(a.zip)==a.sha256
with zipfile.ZipFile(a.zip) as z:
    rows={}
    for i in z.infolist():
        q=PurePosixPath(i.filename)
        assert not q.is_absolute() and ".." not in q.parts and "\\" not in i.filename
        assert not stat.S_ISLNK(i.external_attr>>16)
        if i.is_dir(): continue
        assert i.filename not in rows
        h=hashlib.sha256();n=0
        with z.open(i) as f:
            for b in iter(lambda:f.read(1<<20),b""):h.update(b);n+=len(b)
        assert n==i.file_size
        rows[i.filename]={"bytes":n,"sha256":h.hexdigest()}
    def get(rel):return json.loads(z.read(rel))
    out={"archive_sha256":a.sha256,"archive_bytes":a.size,
         "all_members_crc_sha256_checked":True,"files":rows,
         "new_build":False,"new_replay":False,"new_query":False,
         "bootstrap":"957dd486e408c9792d48fc583a7f44cd3bfd83d0",
         "export_present":"accepted_objects_receipt.json" in rows}
    if out["export_present"]:
        receipt=get("accepted_objects_receipt.json")
        mname=receipt["manifest_path"];m=get(mname);prefix=mname[:-len("FILE_MANIFEST.json")]
        assert rows[mname]["sha256"]==receipt["manifest_sha256"]
        assert rows[mname]["bytes"]==receipt["manifest_bytes"]
        assert m["status"]=="ACCEPTED_SOURCE_AND_IMPORT_OBJECTS_PRESERVED"
        assert m["bootstrap"]==out["bootstrap"]
        for r in m["files"]:
            assert rows[prefix+r["path"]]=={"bytes":r["bytes"],"sha256":r["sha256"]}
        assert len(m["files"])==m["file_count"]
        assert sum(r["bytes"] for r in m["files"])==m["total_bytes"]
        report=get("round_0001/verification.json");accept=get("acceptance_receipt.json")
        build=get("round_0001/full_build_receipt.json")
        assert report["status"]=="passed" and report["errors"]==[] and build["exit_code"]==0
        assert m["source_commit"]==receipt["source_commit"]==report["source_commit"]==accept["commit"]==build["source_commit"]
        assert m["source_tree"]==receipt["source_tree"]==accept["tree"]
        for phase in ("rules","build","kernel_replay","axioms"):assert report["phases"][phase]["status"]=="passed"
        assert report["phases"]["kernel_replay"]["incomplete_count"]==0
        assert rows["round_0001/verification.json"]["sha256"]==m["verification_report_sha256"]==accept["verification_report_sha256"]
        mods={r["module"]:r for r in m["P196_import_closure"]}
        assert len(mods)==len(m["P196_import_closure"])
        wanted={}
        for name in ("P196.PaperAffineDynamics.Finite","P196.PaperInterfaceDictionary.Enumeration"):
            r=mods.get(name);v={"present_in_actual_export_inventory":r is not None}
            if r:v.update({"module":r,"source":rows[prefix+r["source"]],"olean":rows[prefix+r["olean"]]})
            wanted[name]=v
        closure_path=Path(__file__).with_name("ORIGINAL_IMPORT_SOURCE_CLOSURE.json")
        assert digest(closure_path)=="4938c5d949322c90ada8e4c2f9bcbc5ebe55899e4d61d9b299ff96e1e28cfa83"
        closure=json.loads(closure_path.read_bytes());overlap=[]
        for old in closure["modules"]:
            r=mods.get(old["module"])
            row={"module":old["module"],"present_in_this_actual_export":r is not None,
                 "historical_source_sha256":old["sha256"],
                 "historical_accepted_key":old["accepted_module_key"]}
            if r:
                row.update({"actual_module_record":r,
                            "same_historical_source":r["source_sha256"]==old["sha256"],
                            "same_historical_accepted_key":r["official_replay_key"]==old["accepted_module_key"],
                            "actual_olean":rows[prefix+r["olean"]]})
            overlap.append(row)
        out.update({"original_11_module_export_comparison":overlap,
                    "original_import_closure_sha256":digest(closure_path),
                    "missing_from_export_does_not_imply_missing_from_cache":True})
        out.update({"export_receipt":receipt,"requested_imports":wanted,
                    "canonical_report_sha256":m["verification_report_sha256"],
                    "source_commit":m["source_commit"],"source_tree":m["source_tree"]})
    raw=(json.dumps(out,indent=2,sort_keys=True)+"\n").encode()
    with a.output.open("xb") as f:f.write(raw)
    print(json.dumps({"receipt":str(a.output),"sha256":hashlib.sha256(raw).hexdigest(),
                      "bytes":len(raw),"export_present":out["export_present"],
                      "requested_imports":out.get("requested_imports",{})},sort_keys=True))
