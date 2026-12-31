#!/usr/bin/env python3
"""Read-only census of a fixed public migration map and Git tree.

Writes diagnostic custody outside the checkout. No repair, verifier, research
program, network request, ref action, protected cache or native command.
"""
from pathlib import Path
import argparse, gzip, hashlib, importlib.util, io, json, os, subprocess, sys, traceback
sys.dont_write_bytecode = True
CURRENT = "869a38e8edb46b7d79802296fa0acb639d7a11a6"
TREE = "7a5286994f311e3814fc05087e3167774b389800"
BASE = "517b895d18591aaa1fb7730d1e016de89cc23153"
BASE_TREE = "b193c5ab4e7b8ac1a74d177cb43a082746c9b80c"
MAP = "docs/history/physical_migration.json"
MAP_BLOB = "4d6ef631240fa14c08d230d0050d172d1078f41c"
MAP_BYTES = 55123794
TRACKED_FILES = 90348
CONTROLS = {
 "tools/physical_migration.py": ("a4087535605e2566318d0efec5c68f14705d8e4e",18001),
 "tools/audit_preservation.py": ("6e7109fdd5f3b81ced79e5abbd0b4921bdb479d5",9608),
 "tools/maintenance_preservation_edits.py": ("2e94d4389cc33f08d7077e29c9d8d47259f8d136",7994),
 "tools/maintenance_preservation_map.py": ("734b84c71a6531985d06bf8f00809f8f05648754",8467),
}
def need(ok, message):
    if not ok: raise ValueError(message)

def identity(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def encoded(value):
    return (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")

def git(repo,*args):
    p=subprocess.run(["git","-C",str(repo),*args],capture_output=True,timeout=120,
                     env=dict(os.environ,GIT_OPTIONAL_LOCKS="0",GIT_TERMINAL_PROMPT="0"))
    need(p.returncode==0,"Read-only git failed: "+" ".join(args)+" / "+p.stderr.decode("utf-8","replace")[:2000])
    return p.stdout

def table(raw,safe):
    rows={}
    for record in raw.split(b"\0"):
        if not record: continue
        head,name=record.split(b"\t",1)
        mode,kind,blob,size=head.decode("ascii").split()
        path=name.decode("utf-8");safe(path)
        need(path not in rows,"Duplicate actual Git path")
        need(kind=="blob" and mode in {"100644","100755"} and size.isdecimal(),
             "Unsupported actual Git tuple: "+path)
        need(len(blob)==40 and all(c in "0123456789abcdef" for c in blob),"Invalid Git blob")
        rows[path]={"mode":mode,"type":kind,"git_blob":blob,"bytes":int(size)}
    return rows

def load_control(repo,path,name):
    spec=importlib.util.spec_from_file_location(name,repo/path)
    need(spec is not None and spec.loader is not None,"Control import unavailable")
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module

def inspect(repo,out):
    repo_arg=repo.absolute()
    need(repo_arg.is_dir() and not repo_arg.is_symlink(),"Regular repository root required")
    repo=repo_arg.resolve(strict=True);out=out.absolute()
    need(out.parent.is_dir() and out.parent.resolve(strict=True)==out.parent,"Canonical existing output parent required")
    need(not out.exists() and not out.is_symlink(),"Fresh output directory required")
    need(not out.resolve().is_relative_to(repo),"Custody must be outside checkout")
    out.mkdir(parents=True,exist_ok=False)
    members=[];phase="fixed-inputs"
    def save(name,raw):
        need(type(raw) is bytes,"Exact output bytes required")
        p=out/name;p.parent.mkdir(parents=True,exist_ok=True)
        with p.open("xb") as stream: stream.write(raw)
        need(p.read_bytes()==raw,"Output readback mismatch: "+name)
        item={"path":name,"identity":identity(raw)};members.append(item);return item
    def packed(name,raw):
        buf=io.BytesIO()
        with gzip.GzipFile(filename="",mode="wb",fileobj=buf,mtime=0) as stream: stream.write(raw)
        data=buf.getvalue();need(gzip.decompress(data)==raw,"Gzip inverse")
        return {"whole":identity(raw),"stored":save(name,data)}
    def js(name,value): return save(name,encoded(value))
    try:
        before_status=git(repo,"status","--porcelain=v1","--untracked-files=all","-z")
        need(before_status==b"","Checkout must start clean")
        need(git(repo,"rev-parse","HEAD").decode().strip()==CURRENT
             and git(repo,"rev-parse","HEAD^{tree}").decode().strip()==TREE,"Fixed current tree")
        need(git(repo,"rev-parse",BASE+"^{tree}").decode().strip()==BASE_TREE,"Fixed original baseline")
        controls={}
        for path,(blob,size) in CONTROLS.items():
            p=repo/path;need(p.is_file() and not p.is_symlink(),"Missing regular control: "+path)
            got=identity(p.read_bytes())
            need(got["git_blob"]==blob and got["bytes"]==size,"Changed public control: "+path)
            controls[path]=got
        M=load_control(repo,"tools/physical_migration.py","public_fixed_physical")
        B=load_control(repo,"tools/maintenance_preservation_map.py","public_fixed_map")
        mp=repo/MAP;need(mp.is_file() and not mp.is_symlink(),"Missing regular map")
        raw=mp.read_bytes();mi=identity(raw)
        need(mi["git_blob"]==MAP_BLOB and mi["bytes"]==MAP_BYTES,"Whole fixed map identity")
        ct=git(repo,"ls-tree","-r","-l","-z",CURRENT);bt=git(repo,"ls-tree","-r","-l","-z",BASE)
        current=table(ct,M.repository_path);baseline=table(bt,M.repository_path)
        need(len(current)==TRACKED_FILES and current.get(MAP)==
             {"mode":"100644","type":"blob","git_blob":MAP_BLOB,"bytes":MAP_BYTES},"Complete current census")
        inputs={"manifest":packed("inputs/map-before.json.gz",raw),
                "current_tree":packed("inputs/current-ls-tree.z.gz",ct),
                "baseline_tree":packed("inputs/baseline-ls-tree.z.gz",bt)}

        phase="map-schema-and-owners"
        headers={};counts={};moves={};move_destinations={};edits={};additions={};problems=[]
        def problem(code,**data): problems.append({"code":code,**data})
        for event in B.events(raw):
            if event[0]=="value":
                headers[event[1]]=event[2]
            elif event[0]=="end":
                counts[event[1]]=event[2]
            elif event[0]=="row":
                _,collection,index,row,start,end=event
                if not isinstance(row.get("reason"),str) or not row["reason"].strip():
                    problem("missing_reason",collection=collection,index=index)
                if collection=="moves":
                    old=M.repository_path(row.get("old_path"));new=M.repository_path(row.get("new_path"))
                    if old in moves: problem("duplicate_move_source",path=old,index=index)
                    if new in move_destinations: problem("duplicate_move_destination",path=new,index=index)
                    moves[old]={"new_path":new,"old_blob":row.get("old_blob"),
                                "new_blob":row.get("new_blob"),"old_mode":row.get("old_mode"),
                                "new_mode":row.get("new_mode"),"index":index}
                    move_destinations[new]=old
                elif collection=="edits":
                    name=M.repository_path(row.get("path"))
                    if name in edits: problem("duplicate_edit_path",path=name,index=index)
                    edits[name]={"old_blob":row.get("old_blob"),"new_blob":row.get("new_blob"),
                                 "index":index}
                elif collection=="new_files":
                    name=M.repository_path(row.get("path"))
                    if name in additions: problem("duplicate_new_file_path",path=name,index=index)
                    additions[name]={"blob":row.get("blob"),"mode":row.get("mode"),"index":index}
        need(headers.get("schema_version")==1 and headers.get("base_commit")==BASE,"Exact map schema/baseline")
        need(set(counts)=={"moves","edits","new_files"},"Complete map record domain")
        resolved_edits={}
        for path,row in edits.items():
            destination=moves.get(path,{}).get("new_path",path)
            if destination in resolved_edits:
                problem("duplicate_resolved_edit",path=path,destination=destination)
            resolved_edits[destination]={"path":path,**row}
        owners={}
        for old,entry in baseline.items():
            destination=moves.get(old,{}).get("new_path",old)
            if destination in owners: problem("baseline_owner_collision",path=destination,old_path=old)
            owners[destination]=old
        for old,move in moves.items():
            if old!=move["new_path"] and old not in move_destinations and old in current:
                problem("migrated_source_still_present",old_path=old,new_path=move["new_path"])

        phase="all-row-tuple-comparison"
        stale=[];row_census=[];observed_counts={key:0 for key in counts}
        for event in B.events(raw):
            if event[0]!="row": continue
            _,collection,index,row,start,end=event
            observed_counts[collection]+=1
            reasons=[];original=None;before=None
            if collection=="moves":
                original=row["old_path"];destination=row["new_path"]
                before=baseline.get(original)
                expected={"git_blob":row.get("new_blob"),"mode":row.get("new_mode")}
                expected_bytes=row.get("new_bytes")
            elif collection=="edits":
                name=row["path"];destination=moves.get(name,{}).get("new_path",name)
                original=move_destinations.get(destination,name);before=baseline.get(original)
                expected={"git_blob":row.get("new_blob"),
                          "mode":before["mode"] if before else row.get("old_mode")}
                expected_bytes=row.get("new_bytes")
                move=moves.get(original)
                if move and (row.get("old_blob")!=move["old_blob"] or row.get("new_blob")!=move["new_blob"]):
                    reasons.append("move_edit_identity_disagreement")
                if row.get("old_blob")==row.get("new_blob"): reasons.append("ineffective_edit")
            else:
                destination=row["path"]
                expected={"git_blob":row.get("blob"),"mode":row.get("mode")}
                expected_bytes=row.get("bytes")
                if destination in baseline or destination in owners or destination in resolved_edits:
                    reasons.append("new_file_collides_with_baseline_owner")
            actual=current.get(destination)
            if actual is None:
                reasons.append("current_destination_missing")
            else:
                for field in ("git_blob","mode"):
                    if actual[field]!=expected[field]: reasons.append("current_"+field+"_differs")
                if expected_bytes is not None and (type(expected_bytes) is not int or actual["bytes"]!=expected_bytes):
                    reasons.append("current_byte_count_differs")
            if original is not None:
                if before is None: reasons.append("original_not_in_baseline")
                else:
                    if before["git_blob"]!=row.get("old_blob"): reasons.append("baseline_blob_differs")
                    if "old_mode" in row and before["mode"]!=row["old_mode"]: reasons.append("baseline_mode_differs")
                    if "old_bytes" in row and before["bytes"]!=row["old_bytes"]: reasons.append("baseline_byte_count_differs")
                    if collection=="moves" and row.get("old_mode")!=row.get("new_mode"):
                        reasons.append("changed_executable_mode")
                if collection=="moves" and row.get("old_blob")!=row.get("new_blob") and destination not in resolved_edits:
                    reasons.append("changed_move_without_edit")
            projection={"collection":collection,"index":index,"original_path":original,
                        "current_path":destination,"row_identity":identity(raw[start:end]),
                        "row_byte_span":[start,end],"expected_current":expected,
                        "expected_bytes":expected_bytes,"actual_current":actual,
                        "baseline":before,"reasons":reasons}
            row_census.append(projection)
            if reasons:
                projection["whole_row"]=save("rows/%s-%06d.json"%(collection,index),raw[start:end])
                projection["immutable_qualification"]={
                    "immutable_field":row.get("immutable",False),
                    "reference_policy":row.get("reference_policy"),
                    "original_archive_suffix":bool(original and original.lower().endswith(M._ARCHIVE_ENDINGS)
                                                    and original not in M._GENERATED_COMPRESSED)}
                stale.append(projection)
        need(observed_counts==counts,"Every map row observed exactly once")

        phase="baseline-and-addition-closure"
        baseline_gaps=[]
        for destination,old in sorted(owners.items()):
            expected=baseline[old];actual=current.get(destination)
            move=moves.get(old);edit=resolved_edits.get(destination)
            reasons=[]
            if actual is None: reasons.append("missing_current_baseline_owner")
            elif actual["mode"]!=expected["mode"]: reasons.append("baseline_mode_not_preserved")
            if actual and move is None and edit is None and actual["git_blob"]!=expected["git_blob"]:
                reasons.append("undeclared_baseline_edit")
            if move and move["old_blob"]!=move["new_blob"] and edit is None:
                reasons.append("content_changed_move_without_edit")
            if reasons: baseline_gaps.append({"old_path":old,"current_path":destination,
                                              "baseline":expected,"actual":actual,"reasons":reasons})
        undeclared=[{"path":path,**entry} for path,entry in sorted(current.items())
                    if path not in owners and path not in additions and path!=MAP]
        all_rows=packed("map-row-census.json.gz",encoded(row_census))
        undeclared_wire=packed("undeclared-current-files.json.gz",encoded(undeclared))
        js("map-header-values.json",headers)
        js("schema-and-owner-observations.json",problems)
        js("baseline-observations.json",baseline_gaps)
        js("stale-row-index.json",stale)
        phase="no-mutation-verification"
        need(identity(mp.read_bytes())==mi,"Map changed during read-only inspection")
        need(git(repo,"rev-parse","HEAD").decode().strip()==CURRENT,"HEAD changed")
        need(git(repo,"status","--porcelain=v1","--untracked-files=all","-z")==before_status,
             "Working tree changed during read-only inspection")
        summary={"schema":"p196.public-manifest-inspection.v1",
                 "status":"COMPLETE_READ_ONLY_INSPECTION",
                 "target":{"commit":CURRENT,"tree":TREE,"files":len(current)},
                 "baseline":{"commit":BASE,"tree":BASE_TREE,"files":len(baseline)},
                 "manifest":{"path":MAP,"identity":mi},"controls":controls,
                 "inputs":inputs,"map_rows":counts,"stale_rows":len(stale),
                 "schema_or_owner_observations":len(problems),"baseline_observations":len(baseline_gaps),
                 "undeclared_current_files":len(undeclared),"row_census":all_rows,
                 "undeclared_current_files_wire":undeclared_wire,"evidence_members":list(members),
                 "tracked_changes":0,"map_updated":False,"public_validator_executed":False,
                 "native_commands":0,"network_requests":0,"ref_updates":0,
                 "current95_bridge_asserted":False,"private_authority":None,
                 "qualifications":[
                    "Complete immutable Git tuple inspection, not a new whole working-file SHA256 inventory.",
                    "Observed problems and stale rows are diagnostic obligations, not approved repairs.",
                    "All original map bytes, top-level values and each selected old row are retained.",
                    "Optional existing SHA256 columns are preserved but not revalidated from every file body here.",
                    "Generated-output binding and original public validators remain separate later operations."]}
        summary_entry=js("summary.json",summary)
        print(json.dumps({"status":summary["status"],"summary":summary_entry,
                          "stale_rows":len(stale),"undeclared_current_files":len(undeclared),
                          "schema_or_owner_observations":len(problems),
                          "baseline_observations":len(baseline_gaps)},sort_keys=True))
        return 0
    except BaseException as error:
        failure={"schema":"p196.public-manifest-inspection-failure.v1","phase":phase,
                 "error_type":type(error).__name__,"error":str(error),
                 "traceback":traceback.format_exc(),"completed_evidence_members":list(members),
                 "map_updated":False,"ref_updates":0,"native_acceptance":None}
        entry=js("failure.json",failure)
        print(json.dumps({"status":"FAILED_READ_ONLY_INSPECTION","failure":entry},sort_keys=True))
        return 2

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--output",required=True,type=Path)
    args=parser.parse_args()
    return inspect(args.repo,args.output)

if __name__=="__main__":
    raise SystemExit(main())
