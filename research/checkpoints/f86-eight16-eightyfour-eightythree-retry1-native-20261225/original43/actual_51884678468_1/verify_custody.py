#!/usr/bin/env python3
"""Data-only verification of the already-acquired original Eight18 repair1 failure.
This program does not import or execute archived code, run native processes, or use a network.
"""
from pathlib import Path, PurePosixPath
import base64, collections, hashlib, json, os, re, shutil, stat, zipfile, zlib

BASE = Path("/home/agent/root_eight18_repair1_original_51884678468")
WORK = Path("/home/agent/audit_eight18_repair1_custody_0001")
OUT = WORK / "publication"
OUT.mkdir(exist_ok=True)
HEAD = "50ee43c49b01f792bf5ba383e0e1e799233c77e3"
PACKET = "research/checkpoints/f86-eight18-proof-repair1-native-20261225"
BOOT = "r64-eight18-bootstrap/"
NATIVE = "r64-eight18-native/"
MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen"
NAME = MODULE.rsplit(".", 1)[1]
MANIFEST = "r64-eight18-native-export-manifest.json"
checks = []
def check(name, condition, detail=None):
    row = {"name": name, "passed": bool(condition)}
    if detail is not None:
        row["detail"] = detail
    checks.append(row)
def pin(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1":hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
def save(name, value):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    if isinstance(value, bytes):
        path.write_bytes(value)
    else:
        path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
def original_json(z, name):
    return json.loads(z.read(name))
def same_pin(raw, expected):
    p = pin(raw)
    return all(p[k] == v for k,v in expected.items() if k in p)
def whitespace(s):
    return re.sub(r"\s+", " ", s).strip()
def source_literal(text):
    m = re.search(r"^theorem (actual196_\w+)", text, re.M)
    if not m:
        raise ValueError("Missing selected public declaration")
    end = text.index(":= by", m.end())
    return m.group(1), text[m.end():end]
def audit_literal(text):
    m = re.search(r"^example(?=\s)", text, re.M)
    return text[m.end():text.index(":= by", m.end())]
def binder_names(literal):
    result, depth, start = [], 0, None
    for i,c in enumerate(literal):
        if c == "(":
            if depth == 0:
                start = i + 1
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0 and start is not None:
                result.append(literal[start:i].split(":",1)[0].strip())
        elif c == ":" and depth == 0:
            return result
    raise ValueError("No main type colon")

outer_path = BASE / "P196_Eight18_Repair1_Original_51884678468.zip"
outer_raw = outer_path.read_bytes()
inner_raw = (BASE / "ORIGINAL_INNER.zip").read_bytes()
job_raw = (BASE / "ORIGINAL_JOB.log").read_bytes()
outer_expected = {"bytes":9737657,"sha256":"37842f188a34521410e7bd942d41da58d59dcc6d2e003f832282e2090b33d03c"}
inner_expected = {"bytes":9993460,"sha256":"98716b82f5357b0eef836ecc545dbb338a06c4e8727a035647407c88281b16d0"}
job_expected = {"bytes":470395,"sha256":"85096b13bba613979f8a5c1cd6e2439993421d63d4b9b14f97eca1a87b079d24"}
check("original outer bytes/hash",same_pin(outer_raw,outer_expected))
check("original inner bytes/hash",same_pin(inner_raw,inner_expected))
check("original job log bytes/hash",same_pin(job_raw,job_expected))
with zipfile.ZipFile(outer_path) as outer:
    check("outer full CRC",outer.testzip() is None)
    check("outer sole original inner member",outer.namelist()==["r64-eight18-native-evidence.zip"],outer.namelist())
    check("outer inner complete byte equality",outer.read("r64-eight18-native-evidence.zip")==inner_raw)
metadata = json.loads((BASE/"ORIGINAL_METADATA.json").read_bytes())
materialized = json.loads((BASE/"MATERIALIZED_METADATA.json").read_bytes())
library = json.loads((BASE/"LIBRARY_RECEIPT.json").read_bytes())
check("original exact run/head/attempt/failure",metadata["run"]["id"]==51884678468 and metadata["run"]["head_sha"]==HEAD and metadata["run"]["run_attempt"]==1 and metadata["run"]["status"]=="completed" and metadata["run"]["conclusion"]=="failure")
check("one original job and artifact acquisition",metadata["job_log_requests"]==1 and metadata["artifact_requests"]==1)
job = metadata["jobs"]["jobs"][0]
check("exact original job/failure",job["id"]==160411962012 and job["status"]=="completed" and job["conclusion"]=="failure")
steps = {x["number"]:x for x in job["steps"]}
check("original preflight/runtime/export steps passed",all(steps[i]["conclusion"]=="success" for i in [3,4,6,7]))
check("only original new-module step failed",steps[5]["conclusion"]=="failure")
artifact = metadata["artifacts"]["artifacts"][0]
check("original artifact metadata",artifact["id"]==17887028782 and artifact["size_in_bytes"]==len(outer_raw) and artifact["digest"]=="sha256:"+pin(outer_raw)["sha256"] and artifact["workflow_run"]["head_sha"]==HEAD)
lr = library["results"][0]
check("existing Library receipt",lr["status"]=="succeeded" and lr["library_file_id"]=="libfile_45b8ff63bf9481918f39c3622ef359a6" and lr["current_version_number"]==0 and lr["file_size_bytes"]==len(outer_raw))
check("existing Library id xattr",os.getxattr(outer_path,"user.library-file-id").decode()=="libfile_45b8ff63bf9481918f39c3622ef359a6")
check("existing Library version xattr",os.getxattr(outer_path,"user.library-file-version").decode()=="0")
tree = json.loads((WORK/"ACTUAL_BOOTSTRAP_TREE.json").read_bytes())
git_rows = {x["path"]:x for x in tree["tree"] if x["type"]=="blob"}
check("actual original bootstrap Git tree",tree["sha"]=="fa8659122b2ce8852c47215890f52f54dcb79065" and tree["truncated"] is False and len(git_rows)==1034)
archive_rows = []
input_rows = []
with zipfile.ZipFile(BASE/"ORIGINAL_INNER.zip") as z:
    names = z.namelist()
    check("inner all-member CRC",z.testzip() is None)
    check("exact 1123 unique original members",len(names)==len(set(names))==1123)
    check("safe regular original paths",all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and not n.endswith("/") and "TRANSFER_PRIVATE.json" not in PurePosixPath(n).parts for n in names))
    export = original_json(z,MANIFEST)
    check("original complete export member set",set(export["members"])==set(names)-{MANIFEST} and len(export["members"])==1122)
    check("no export omissions",export["omitted_regular_files"]==[])
    check("export failure/no old roots or runtime binaries",export["job_status"]=="failure" and all(export[k] is False for k in ["old_import_roots_exported","provider_cache_exported","runtime_binary_archive_exported"]))
    for n in names:
        info = z.getinfo(n)
        raw = z.read(n)
        p = pin(raw)
        check("archive member "+n,info.file_size==len(raw) and info.CRC==(zlib.crc32(raw)&0xffffffff) and stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG) and (n==MANIFEST or same_pin(raw,export["members"][n])))
        archive_rows.append({"path":n,**p,"crc32":format(info.CRC,"08x"),"original_zip_mode":stat.S_IMODE(info.external_attr>>16),"external_attr":info.external_attr,"compressed_bytes":info.compress_size})
    bootstrap_names = {n[len(BOOT):] for n in names if n.startswith(BOOT)}
    check("complete actual1034 bootstrap set",bootstrap_names==set(git_rows))
    bootstrap_rows = []
    for n,g in sorted(git_rows.items()):
        raw=z.read(BOOT+n); p=pin(raw)
        check("original Git bootstrap "+n,p["git_blob_sha1"]==g["sha"] and p["bytes"]==g["size"] and g["mode"]=="100644")
        bootstrap_rows.append({"path":n,**p,"mode":g["mode"],"original_zip_mode":stat.S_IMODE(z.getinfo(BOOT+n).external_attr>>16)})
    pins=original_json(z,BOOT+"gate_pins.json")
    control=original_json(z,BOOT+"INDEPENDENT_CONTROL_REVIEW.json")
    manifest=original_json(z,BOOT+"SOURCE_MANIFEST.json")
    body_bindings=original_json(z,BOOT+"BODY_BINDINGS.json")
    check("original enabled gate43/1/1/3 f3",pins["enabled"] is True and pins["new_scope"]=={"accepted_inputs":43,"new_modules":1,"new_endpoints":1,"native_stages":3} and pins["native_task_fence"]==3)
    check("exact original caps",pins["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864})
    check("all1033 original pins set",set(pins["files"])==bootstrap_names-{"gate_pins.json"} and len(pins["files"])==1033)
    for n,h in pins["files"].items():
        check("operative pin "+n,pin(z.read(BOOT+n))["sha256"]==h)
    for title,rows in [("source manifest",manifest["rows"]),("body bindings",body_bindings["rows"])]:
        for n,p in rows.items():
            check(title+" "+n,same_pin(z.read(BOOT+n),p) and p["mode"]=="100644")
    check("exact two-field original control descriptor",set(pins["control_review"])=={"file","sha256"} and pins["control_review"]["file"]=="INDEPENDENT_CONTROL_REVIEW.json")
    check("genuine original control review hash",pin(z.read(BOOT+pins["control_review"]["file"]))["sha256"]==pins["control_review"]["sha256"])
    immutable={k:v for k,v in pins["files"].items() if k!="INDEPENDENT_CONTROL_REVIEW.json"}
    check("genuine root1032 immutable approval map",control["approved_immutable_input_sha256"]==immutable and len(immutable)==1032)
    check("genuine control candidate/status/scope",control["status"]=="PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE" and control["candidate"]["commit"]=="423a4618d53e5279a8fcf19383c4f20c392f2f52" and control["approved_scope"]==pins["new_scope"] and control["approved_limits"]==pins["limits"])
    for n,h in control["approved_code_sha256"].items():
        check("genuine code approval "+n,pin(z.read(BOOT+n))["sha256"]==h)
    check("actual active workflow exact original bytes",z.read(BOOT+"WORKFLOW.yml")==(WORK/"ACTUAL_WORKFLOW.yml").read_bytes())
    check("original workflow genuine approval",pin(z.read(BOOT+"WORKFLOW.yml"))["sha256"]==control["approved_workflow_sha256"])
    check("original90-minute job cap",b"timeout-minutes: 90" in z.read(BOOT+"WORKFLOW.yml"))
    target=pins["targets"][0]
    source_path=NATIVE+"lean/"+MODULE.replace(".","/")+".lean"
    audit_path=NATIVE+"lean/Audits/"+NAME+".lean"
    source=z.read(source_path); audit=z.read(audit_path)
    source_review=original_json(z,BOOT+pins["source_authorities"][MODULE]["file"])
    check("selected complete source exact",source==z.read(BOOT+target["source_file"]) and same_pin(source,{"bytes":target["source_bytes"],"sha256":target["source_sha256"]}) and same_pin(source,source_review["source"]))
    check("selected complete audit exact",audit==z.read(BOOT+target["audit_file"]) and same_pin(audit,{"bytes":target["audit_bytes"],"sha256":target["audit_sha256"]}) and same_pin(audit,source_review["audit"]))
    check("genuine415-check source-review authority",source_review["status"]=="PASS_UNCOMPILED" and source_review["candidate"]["commit"]=="e41f92f2b07a34d0ef8e409a99c83ce5662af0d6" and pins["source_authorities"][MODULE]["review_commit"]=="6e1925da747010992adc74dd9a0f6b8230b8b71f" and same_pin(z.read(BOOT+pins["source_authorities"][MODULE]["file"]),pins["source_authorities"][MODULE]))
    public_name, public_type=source_literal(source.decode())
    audit_type=audit_literal(audit.decode())
    check("original17 named binders",binder_names(public_type)==["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"])
    check("original14 premises",len(binder_names(public_type))-3==14)
    check("complete literal audit equality",whitespace(public_type)==whitespace(audit_type)==whitespace(control["literal_full_type"])==whitespace(source_review["literal_full_type"]["text"]))
    check("literal source-review text pin and415 checks",same_pin(source_review["literal_full_type"]["text"].encode(),source_review["literal_full_type"]) and source_review["static_verification"]["check_count"]==415 and source_review["static_verification"]["all_pass"] is True)
    check("exact full endpoint and axioms command",MODULE+"."+public_name==target["endpoints"][0] and ("#print axioms "+target["endpoints"][0]) in audit.decode())
    run_raw=z.read(NATIVE+"evidence/run.json"); run=json.loads(run_raw)
    check("run exact source/pins/scope",run["source_commit"]==HEAD and run["pins_sha256"]==pin(z.read(BOOT+"gate_pins.json"))["sha256"] and run["scope"]==pins["new_scope"])
    check("failed run exactly one compile and no targets",run["status"]=="failed" and len(run["stages"])==1 and run["native_processes_started"]==1 and run["native_launch_attempts"]==1 and run["targets"]==[])
    check("no old proof/key/activation/probe action",run["old_source_compilations"]==run["old_replays"]==run["canonical_key_updates"]==run["version_probes"]==0 and run["canonical_activation"] is False)
    stage=run["stages"][0]
    log_path=NATIVE+"evidence/"+NAME+".compile.log"
    log=z.read(log_path)
    check("exact failed compile timing/result/log",stage["stage"]=="compile" and stage["module"]==MODULE and stage["status"]=="failed" and stage["returncode"]==1 and stage["seconds"]==4.627966810999993 and stage["log_sha256"]==pin(log)["sha256"] and same_pin(log,{"bytes":1026,"sha256":"5c2402c2c3db5093f0016283742025d16fa29653ff46d5316265c3473c95fa8f"}))
    errors=re.findall(r"^P196/[^\n]+\.lean:(\d+):(\d+): error:",log.decode(),re.M)
    check("exact two original omega errors",errors==[("83","4"),("86","4")])
    check("error-recovery sorryAx is present and rejected",b"sorryAx" in log and run["targets"]==[])
    absent=[NATIVE+"objects/"+MODULE.replace(".","/")+".olean",NATIVE+"evidence/"+NAME+".official_replay.log",NATIVE+"evidence/"+NAME+".imported_audit.log"]
    check("no new object/replay/audit original members",all(n not in names for n in absent))
    check("unreached additional source work not credited",all(s["stage"]=="compile" for s in run["stages"]))
    accepted_raw=z.read(NATIVE+"evidence/imports/accepted_imports.json")
    accepted=json.loads(accepted_raw)
    intake_raw=z.read(NATIVE+"evidence/imports/intake.json")
    intake=json.loads(intake_raw)
    check("exact accepted43 manifest and intake binding",accepted_raw==z.read(BOOT+"accepted_imports.json") and pin(accepted_raw)["sha256"]==pins["closure"]["sha256"]==intake["manifest_sha256"] and pin(intake_raw)["sha256"]==run["intake_sha256"])
    check("43 original identities and no intake compilation",len(accepted["imports"])==len(intake["modules"])==43 and intake["status"]=="passed" and intake["native_commands_run"]==0 and intake["context_conflicts"]==[])
    check("whole input object snapshot equality",intake["object_snapshot"]==run["accepted_import_snapshot"] and len(intake["object_snapshot"])==len(run["accepted_import_links"])==43)
    by_module={x["module"]:x for x in intake["modules"]}
    source_graph={}
    for m in accepted["imports"]:
        n=m["module"]; a=by_module[n]; rel=n.replace(".","/")
        raw=z.read(NATIVE+"evidence/imports/"+rel+".lean")
        check("accepted source "+n,same_pin(raw,m["source"]) and pin(raw)["sha256"]==a["source_sha256"] and len(raw)==a["source_bytes"])
        check("original source/object provider and acceptance "+n,a["source_provider"]==m["source"] and a["object_provider"]==m["object"] and a["original_acceptance"]==m["original_acceptance"] and a["imports"]==m["imports"])
        check("accepted object snapshot/link "+n,a["object_sha256"]==m["object"]["sha256"]==run["accepted_import_snapshot"][rel+".olean"]==run["accepted_import_links"][rel+".olean"]["object_sha256"] and a["object_bytes"]==m["object"]["bytes"] and run["accepted_import_links"][rel+".olean"]["target"]==a["object_path"])
        parsed=[v for line in raw.decode().splitlines() if line.startswith("import ") for v in line[7:].split()]
        check("accepted source import graph "+n,parsed==m["imports"])
        source_graph[n]=parsed
        input_rows.append({"module":n,"source":pin(raw),"original_source_provider":m["source"],"original_object_provider":m["object"],"original_acceptance":m["original_acceptance"],"object_read_in_this_review":False,"original_stage_guard_status":"passed","original_source_mode":m["source"].get("original_mode"),"original_object_mode":m["object"].get("original_mode"),"actual_link":run["accepted_import_links"][rel+".olean"]})
    expected_run_graph={**source_graph,MODULE:target["source_imports"]}
    check("run complete44-node source graph exact",run["source_graph"]==expected_run_graph and len(source_graph)==43 and len(expected_run_graph)==44)
    for i,r in enumerate(intake["receipts"]):
        path=NATIVE+"evidence/imports/original-receipts/"+Path(r["path"]).name
        check("original receipt "+str(i),same_pin(z.read(path),r) and same_pin(z.read(path),r["provider"]))
    for i,d in enumerate(intake["downloads"]):
        check("original intake provider result "+str(i),all(d[k]==d["provider"][k] for k in ["bytes","sha256"]))
    post=stage["postcheck"]
    for title,p in [("stage",post),("latest",run["latest_postcheck"]),("failure",run["failure_postcheck"])]:
        check(title+"43-source/object/link preservation",p["status"]=="passed" and p["accepted_import_count"]==p["actual_link_count"]==43 and p["new_object_hashes"]=={} and p["failures"]==[])
    check("stage full restored object inventory",post["restored_objects"]=={"status":"passed","count":43} and post["mode_failures"]==[])
    check("failure modes preserved",run["failure_import_modes"]=={"status":"passed"})
    runtime_raw=z.read(BOOT+"runtime_manifest.json")
    runtime_manifest=json.loads(runtime_raw)
    runtime_rows={r["path"]:r for r in runtime_manifest["files"]}
    counts=collections.Counter(r["type"] for r in runtime_rows.values())
    canonical=json.dumps(runtime_rows,sort_keys=True,separators=(",",":")).encode()
    record_sha=hashlib.sha256(canonical).hexdigest()
    check("complete original runtime manifest copied exactly",runtime_raw==z.read("runtime-evidence/runtime_manifest.json") and pin(runtime_raw)["sha256"]=="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9")
    check("runtime5145 exact types",len(runtime_rows)==5145 and counts=={"file":4672,"directory":461,"symlink":12})
    fields={"file":{"bytes","mode","path","sha256","source","type"},"directory":{"mode","path","source","type"},"symlink":{"path","source","source_target","target","type"}}
    check("exact historical runtime fields and12 unknown symlink modes",all(set(r)==fields[r["type"]] for r in runtime_rows.values()) and all("mode" not in r for r in runtime_rows.values() if r["type"]=="symlink"))
    check("exact original runtime record digest",record_sha=="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229")
    parent_modes=run["runtime_inventory_before_native"]["hydrator_parent_directories"]
    for title,p in [("before",run["runtime_inventory_before_native"]),("stage",post["runtime"]),("latest",run["latest_postcheck"]["runtime"]),("failure",run["failure_runtime_postcheck"])]:
        check(title+"full5151 runtime preservation",p["status"]=="passed" and p["manifest_sha256"]==pin(runtime_raw)["sha256"] and p["declared_records"]==5145 and p["actual_entries"]==5151 and p["declared_regular_files"]==4672 and p["expected_records_sha256"]==p["actual_records_sha256"]==record_sha and p["missing"]==p["extra"]==p["changed"]==[] and p["hydrator_parent_directories"]==parent_modes and len(parent_modes)==6)
    check("historical unknown runtime fields remain null",run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
    check("actual selected runtime metadata exact",run["runtime"]==pins["runtime"])
    hydration=original_json(z,"r64-eight18-runtime-hydration.json")
    runtime_bootstrap=original_json(z,"r64-eight18-runtime-bootstrap-status.json")
    check("original runtime hydration passed with no proof credit",hydration["status"]=="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH" and hydration["records_verified"]==5145 and hydration["regular_files_verified"]==4672 and hydration["native_processes_launched"]==hydration["proof_acceptance_credit"]==0 and runtime_bootstrap["status"]=="passed" and runtime_bootstrap["parent_exit"]==runtime_bootstrap["download_exit"]==runtime_bootstrap["hydration_exit"]==0)
    records=[]
    for line in job_raw.decode().splitlines():
        marker="P196_EVIDENCE_JSON "
        if marker in line:
            raw=line.split(marker,1)[1]
            if raw.startswith("{"):
                records.append(json.loads(raw))
    complete=[r for r in records if r["kind"]=="complete"]
    check("exact single complete original projection",len(complete)==1 and not any(r["kind"]=="projection_error" for r in records))
    complete=complete[0]
    projected=[r for r in records if r["kind"]=="file"]
    chunks=[r for r in records if r["kind"]=="chunk"]
    check("six files17 chunks projection scope",len(projected)==6 and len(chunks)==17 and complete["transport_complete"] is True and complete["all_expected_members_present"] is False and complete["native_acceptance_claimed"] is False and complete["recorded_job_status"]=="failure" and complete["original_inner_archive"]==inner_expected)
    check("three honestly absent projected members",{r["path"] for r in complete["missing_files"]}==set(absent))
    projection_rows=[]
    for f in projected:
        parts=sorted((r for r in chunks if r["path"]==f["path"]),key=lambda r:r["index"])
        joined=[]
        for i,c in enumerate(parts):
            b=base64.b64decode(c["base64"],validate=True)
            check("projection chunk "+f["path"]+":"+str(i),c["index"]==i and c["offset"]==24576*i and c["bytes"]==len(b) and len(b)<=24576 and hashlib.sha256(b).hexdigest()==c["sha256"])
            joined.append(b)
        raw=b"".join(joined);info=z.getinfo(f["path"])
        check("complete original projected member "+f["path"],len(parts)==f["chunks"] and raw==z.read(f["path"]) and same_pin(raw,f) and f["crc32"]==format(info.CRC,"08x") and f["original_zip_mode"]==stat.S_IMODE(info.external_attr>>16))
        projection_rows.append({**f,"complete_byte_comparison":True})
    projected_index=[{k:v for k,v in r.items() if k!="kind"} for r in projected]
    check("complete projection map equality",complete["files"]==projected_index and set(complete["expected_paths"])==set(r["path"] for r in projected)|set(absent))
    first_failure_names=[n for n in names if n.startswith(BOOT+"actual_51878673235_1/")]
    check("complete previous failure remains in current bootstrap",len(first_failure_names)>0 and BOOT+"actual_51878673235_1/OUTCOME.json" in names)
    first_failure=original_json(z,BOOT+"actual_51878673235_1/OUTCOME.json")
    # Preserve exact originals without serializing/reconstructing their contents.
    selected=[
        MANIFEST,"r64-eight18-bootstrap.log","r64-eight18-native-controller.log",
        "r64-eight18-runtime-hydration.json","r64-eight18-runtime-bootstrap-status.json",
        "r64-eight18-runtime-parent.log","r64-eight18-runtime-download.log","r64-eight18-runtime-hydration.log",
        "runtime-evidence/export_receipt.json","runtime-evidence/job_outcomes.json",
        log_path,NATIVE+"evidence/run.json",source_path,audit_path,
        NATIVE+"evidence/imports/intake.json",NATIVE+"evidence/imports/accepted_imports.json"
    ]
    for n in selected:
        save("original/"+n,z.read(n))
    for n in ["WORKFLOW.yml","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json","ACTUAL_NATIVE_CLAIM.json","source_reviews/OuterElevenTenEightFourNineEighteen.json"]:
        save("source/"+n,z.read(BOOT+n))
    save("ARCHIVE_CHECKS.json",{"schema":1,"outer":pin(outer_raw),"inner":pin(inner_raw),"inner_member_count":len(names),"manifest_payload_count":len(export["members"]),"omissions":[],"all_members":archive_rows})
    save("BOOTSTRAP_BINDINGS.json",{"schema":1,"head":HEAD,"root":PACKET,"actual_tree":tree["sha"],"actual_entries":len(tree["tree"]),"complete_bootstrap_files":len(bootstrap_rows),"rows":bootstrap_rows,"historical_first_failure_member_count":len(first_failure_names),"historical_first_failure_outcome":pin(z.read(BOOT+"actual_51878673235_1/OUTCOME.json"))})
    save("INPUT_PRESERVATION.json",{"schema":1,"scope":pins["new_scope"],"accepted_inputs":input_rows,"recorded_stage_postcheck":post,"recorded_failure_postcheck":run["failure_postcheck"],"recorded_failure_import_modes":run["failure_import_modes"],"runtime_manifest":pin(runtime_raw),"runtime_counts":dict(counts),"runtime_records_sha256":record_sha,"runtime_parent_records":parent_modes,"recorded_before_runtime":run["runtime_inventory_before_native"],"recorded_failure_runtime":run["failure_runtime_postcheck"],"qualification":"Original input objects and runtime binaries were deliberately not exported. This data review authenticates their original before/after guards, source bytes, providers, original modes/nulls and complete inventory digests; it does not claim new physical reads or restoration of those binaries."})
    save("PROJECTION_VERIFICATION.json",{"schema":1,"original_job_log":pin(job_raw),"complete":complete,"files":projection_rows,"chunk_count":len(chunks),"all_archive_byte_comparisons":True,"new_provider_requests":0,"new_native_processes":0})
    save("SOURCE_AND_AUDIT.json",{"schema":1,"source":pin(source),"audit":pin(audit),"endpoint":target["endpoints"][0],"literal_source_type":public_type,"literal_audit_type":audit_type,"full_literal_comparison":"Whitespace-normalized equality only; both original byte strings and their exact source/audit identities are preserved.","binders":binder_names(public_type),"binder_count":17,"premise_count":14,"source_review_commit":pins["new_source_review_commit"],"source_review":pin(z.read(BOOT+pins["source_authorities"][MODULE]["file"])),"control_review":pin(z.read(BOOT+"INDEPENDENT_CONTROL_REVIEW.json")),"source_semantics_approved_by_this_custody_review":False})
    failures=[c for c in checks if not c["passed"]]
    outcome={"schema":1,"status":"ORIGINAL_COMPILE_FAILED_NO_ACCEPTANCE","reviewer":"audit_existing","repository":"taco-jpg/p196-algorithm","original_run":51884678468,"original_job":160411962012,"attempt":1,"head":HEAD,"artifact_id":17887028782,"original_scope":pins["new_scope"],"original_native_fence":3,"run_status":run["status"],"observed_stages":run["stages"],"new_objects":[],"accepted_targets":[],"official_replay_reached":False,"full_type_audit_reached":False,"original_source":pin(source),"original_audit":pin(audit),"compile_log":pin(log),"exact_error_locations":[{"line":int(a),"column":int(b)} for a,b in errors],"diagnosis":"Only the two a9_cases omega goals at source lines83 and86 failed in this original compile. Other previously failing sites emitted no error in this attempt; no proof acceptance follows from that observation.","recovery_axioms":{"sorryAx_observed":True,"rejected":True,"accepted_axioms":None},"old_source_compilations":0,"old_replays":0,"new_canonical_keys":0,"canonical_activation":False,"all43_original_input_and5151_runtime_guards_passed":True,"checks":{"total":len(checks),"passed":len(checks)-len(failures),"failed":failures},"original_capture":{"actor":"root64","original_job_log_acquisitions":1,"original_artifact_acquisitions":1,"reviewer_additional_original_acquisitions":0},"independence":{"original_Eight18_source_author":"audit_existing","repair1_proof_author":"root64","repair1_source_reviewer":"cap_continuation","repair1_control_author":"cap_continuation","repair1_control_reviewer":"root64","current_custody_reviewer":"audit_existing","qualification":"This verifies acquired original data and recorded execution boundaries. It does not reapprove the authored source or infer acceptance."},"P196_status":"UNDECIDED"}
    save("OUTCOME.json",outcome)
    save("CUSTODY.json",{"schema":1,"status":"PASS_ORIGINAL_DATA_CUSTODY" if not failures else "FAILED_CUSTODY_CHECKS","parent":HEAD,"outer":pin(outer_raw),"inner":pin(inner_raw),"job_log":pin(job_raw),"library":{"id":lr["library_file_id"],"version":0,"both_xattrs_verified":True,"receipt":pin((BASE/"LIBRARY_RECEIPT.json").read_bytes())},"original_counts":{"archive_members":1123,"manifest_payloads":1122,"complete_bootstrap_bodies":1034,"projection_files":6,"projection_chunks":17},"no_omissions":True,"all_original_bytes_preserved":True,"original_input_objects_exported":False,"original_runtime_binaries_exported":False,"new_provider_or_artifact_requests":0,"archived_code_execution":0,"new_native_or_model_processes":0,"private_transfer_file_opened":False,"original_source_mode":420,"original_audit_mode":420,"new_object_mode":None,"historical_runtime_symlink_modes":"12 absent original mode fields remain unknown; no mode inferred."})
    save("VERIFICATION.json",{"schema":1,"status":"PASS_DATA_ONLY" if not failures else "FAILED_DATA_ONLY","checks":checks,"summary":{"total":len(checks),"passed":len(checks)-len(failures),"failed":failures},"actions":{"archived_code_imports":0,"controller_or_helper_invocations":0,"native_or_model_invocations":0,"provider_or_artifact_requests":0,"ref_mutations":0},"limitation":"All checks consume existing archive, metadata, original job-log projection and actual Git tree data. Original file-system/runtime binaries are not rerun or restored."})
for n in ["ORIGINAL_METADATA.json","MATERIALIZED_METADATA.json","LIBRARY_RECEIPT.json"]:
    save("original/"+n,(BASE/n).read_bytes())
save("original/ORIGINAL_JOB.log",job_raw)
save("READING_DIAGNOSTICS.json",json.loads((WORK/"INSPECTION_DIAGNOSTICS.json").read_bytes()))
save("verify_custody.py",Path(__file__).read_bytes())
print(json.dumps({"status":"PASS_DATA_ONLY" if not failures else "FAILED_DATA_ONLY","checks":len(checks),"failures":failures,"publication":str(OUT),"files":sum(p.is_file() for p in OUT.rglob("*"))},indent=2))
raise SystemExit(1 if failures else 0)

