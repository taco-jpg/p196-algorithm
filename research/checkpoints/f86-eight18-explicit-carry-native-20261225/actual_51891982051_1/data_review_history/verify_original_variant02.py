#!/usr/bin/env python3
"""Verify only the already-saved Eight18 original data. Never import project code."""
from pathlib import Path, PurePosixPath
import ast, base64, hashlib, io, json, os, re, stat, sys, time, zipfile, zlib

SAVED=Path("/workspace/scratch/f86b97150128/recovery_v132/eight18")
WORK=Path("/home/agent/cap_eight18_original_custody_0001")
OUT=WORK/"verification_variant02"
ORIGINAL=WORK/"original"
HEAD="21598f8ea77ab253b94ebc6cbda191037057faeb"
BP="r64-eight18-bootstrap/"
NP="r64-eight18-native/"
MOD="P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen"
END=MOD+".actual196_0001000_ten_eight_four_nine_eighteen"
REL=MOD.replace(".","/")
SOURCE="20aab6b2f3c064eb0cd3c6c5a3cc799b6caa8c8131d64ea4b735d834820ae0df"
AUDIT="96e05ca88e33941d585dcb5b0e4cfe64a48e2b8a0bf62c9920621a21043e61cf"
OBJECT="2ccac2caa70194fe8229f9dec0eb4431c165759d9cd925aecc268f395ac446e3"
RUNTIME="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_RECORDS="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
checks=[]
def ck(label,ok,detail=None):
    checks.append({"check":label,"pass":bool(ok),**({"detail":detail} if detail is not None else {})})
    return bool(ok)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def pin(b):return {"bytes":len(b),"sha256":sha(b),"git_blob_sha1":git(b)}
def read(p):
    p=Path(p)
    if p.name=="TRANSFER_PRIVATE.json":raise RuntimeError("Private transfer metadata is excluded")
    return p.read_bytes()
def dump(name,obj):
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n")
def fixed(b,n,h):return len(b)==n and sha(b)==h
def safe(n):
    p=PurePosixPath(n)
    return bool(n) and not p.is_absolute() and ".." not in p.parts and "\\" not in n and "\0" not in n and p.name!="TRANSFER_PRIVATE.json"
def tree_sha(rows):
    ordered=sorted(rows,key=lambda r:r["path"]+("/" if r["type"]=="tree" else ""))
    data=b"".join((r["mode"].lstrip("0")+" "+r["path"]).encode()+b"\0"+bytes.fromhex(r["sha"]) for r in ordered)
    return hashlib.sha1(b"tree "+str(len(data)).encode()+b"\0"+data).hexdigest()
def main():
    OUT.mkdir(parents=True,exist_ok=True);ORIGINAL.mkdir(parents=True,exist_ok=True)
    auth=json.loads(read(WORK/"AUTHENTICATED_GIT_METADATA.json"))
    expectation=json.loads(read(SAVED/"INTAKE_EXPECTATIONS.json"))
    original_run=json.loads(read(SAVED/"ACTUAL_RUN.json"))
    original_jobs=json.loads(read(SAVED/"ACTUAL_JOBS.json"))
    outer_path=SAVED/"P196_Eight18_Explicit_Carry_Original_51891982051.zip"
    outer=read(outer_path);log=read(SAVED/"ORIGINAL_JOB.log")
    ck("saved outer exact",fixed(outer,11968196,"1f495d381138dc0624fa8380fcfe85206de150208ed6e5e0271f1661b49afd77"))
    ck("saved original log exact",fixed(log,3403064,"83b3653ee8ec4a54377126262946e268faf7a19a3115e4b19115b547d2c3ab65"))
    ck("root original log expectation",pin(log)=={k:expectation["joblog"][k] for k in ("bytes","sha256","git_blob_sha1")})
    attrs={n:os.getxattr(outer_path,n).decode() for n in os.listxattr(outer_path)}
    ck("saved Library exact v0",attrs.get("user.library-file-id")=="libfile_53c31255f69881919797b276607252a9" and attrs.get("user.library-file-version")=="0")
    ck("Library intake identity",expectation["library"]["library_file_id"]==attrs["user.library-file-id"] and expectation["library"]["current_version_number"]==0 and expectation["library"]["file_size_bytes"]==len(outer))
    ck("root original acquisition counts",expectation["original_log_acquisitions"]==expectation["original_artifact_acquisitions"]==1 and expectation["private_transfer_metadata_excluded"] is True)
    with zipfile.ZipFile(io.BytesIO(outer)) as z:
        ck("outer one original evidence archive",z.namelist()==["r64-eight18-native-evidence.zip"])
        ck("outer CRC",z.testzip() is None)
        inner=z.read("r64-eight18-native-evidence.zip")
        oi=z.infolist()[0]
        ck("outer original regular0644",oi.external_attr>>16==0o100644)
    ck("inner exact",fixed(inner,12249814,"5d9b9338fa49133926c818da36baa35d7926c2972c62ffe8f6cd67ce8746d331"))
    (WORK/"ORIGINAL_INNER.zip").write_bytes(inner)
    arc={};inventory={}
    with zipfile.ZipFile(io.BytesIO(inner)) as z:
        infos=z.infolist()
        ck("1235 unique members",len(infos)==len({x.filename for x in infos})==1235)
        ck("inner complete CRC",z.testzip() is None)
        for info in infos:
            n=info.filename
            if not ck("safe regular member "+n,safe(n) and not info.is_dir() and ((info.external_attr>>16)&0o170000) in (0,stat.S_IFREG)):
                raise RuntimeError("Unsafe ZIP member")
            b=z.read(info);arc[n]=b;mode=(info.external_attr>>16)&0o7777
            ck("member CRC/size "+n,len(b)==info.file_size and zlib.crc32(b)&0xffffffff==info.CRC)
            dst=ORIGINAL/n;dst.parent.mkdir(parents=True,exist_ok=True)
            if dst.exists():
                if dst.is_symlink() or read(dst)!=b:raise RuntimeError("Existing local original mismatch")
            else:
                dst.write_bytes(b);os.chmod(dst,mode)
            ck("new materialization exact "+n,read(dst)==b and not dst.is_symlink() and stat.S_IMODE(dst.lstat().st_mode)==mode)
            inventory[n]={**pin(b),"crc32":f"{info.CRC:08x}","original_zip_mode":mode,"current_materialized_lstat_mode":stat.S_IMODE(dst.lstat().st_mode)}
    actual_local={p.relative_to(ORIGINAL).as_posix() for p in ORIGINAL.rglob("*") if p.is_file() or p.is_symlink()}
    ck("materialized exact member set",actual_local==set(arc))
    export_name="r64-eight18-native-export-manifest.json";export=json.loads(arc[export_name])
    ck("exact 1234 export payloads",len(export["members"])==1234 and set(export["members"])==set(arc)-{export_name})
    for n,row in export["members"].items():ck("export member "+n,len(arc[n])==row["bytes"] and sha(arc[n])==row["sha256"])
    ck("successful complete export",export["job_status"]=="success" and export["omitted_regular_files"]==[])
    ck("old physical roots not falsely exported",all(export[k] is False for k in ("old_import_roots_exported","provider_cache_exported","runtime_binary_archive_exported")))
    ck("exact sole new object",export["allowed_new_objects"]==[NP+"objects/"+REL+".olean"] and {n for n in arc if n.endswith(".olean")}==set(export["allowed_new_objects"]))

    frames=[]
    for line in log.decode("utf-8-sig").splitlines():
        m=re.match(r"^\S+Z P196_EVIDENCE_JSON (\{.*\})$",line)
        if m:frames.append(json.loads(m.group(1)))
    files=[x for x in frames if x["kind"]=="file"];chunks=[x for x in frames if x["kind"]=="chunk"];done=[x for x in frames if x["kind"]=="complete"]
    ck("nine files108chunksonecompletion",len(frames)==118 and len(files)==9 and len(chunks)==108 and len(done)==1 and len({x["path"] for x in files})==9)
    ck("completion final frame",bool(frames) and frames[-1]["kind"]=="complete")
    decoded={}
    for f in files:
        n=f["path"];parts=sorted((c for c in chunks if c["path"]==n),key=lambda x:x["index"]);b=b""
        ck("projection chunk count "+n,len(parts)==f["chunks"])
        for i,c in enumerate(parts):
            part=base64.b64decode(c["base64"],validate=True)
            ck("projection index/offset "+n+":"+str(i),c["index"]==i and c["offset"]==len(b))
            ck("projection chunk hash/length "+n+":"+str(i),len(part)==c["bytes"] and sha(part)==c["sha256"])
            b+=part
        decoded[n]=b
        ck("projection exact archive bytes "+n,n in arc and b==arc[n] and len(b)==f["bytes"] and sha(b)==f["sha256"])
        ck("projection original CRC/mode "+n,f["crc32"]==inventory[n]["crc32"] and f["original_zip_mode"]==inventory[n]["original_zip_mode"])
    done=done[0]
    ck("complete exact arrays",done["files"]==[{k:v for k,v in f.items() if k!="kind"} for f in files] and done["expected_paths"]==sorted(decoded) and done["missing_files"]==[] and done["transport_complete"] is True and done["all_expected_members_present"] is True)
    ck("sealed exact inner archive",done["original_inner_archive"]=={"bytes":len(inner),"sha256":sha(inner)})
    ck("projection no proof/acquisition",all(done[k]==0 for k in ("native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests")) and done["native_acceptance_claimed"] is False)
    expected_paths={NP+"objects/"+REL+".olean",NP+"lean/"+REL+".lean",NP+"lean/Audits/OuterElevenTenEightFourNineEighteen.lean",NP+"evidence/run.json",export_name,"r64-eight18-bootstrap.log"}
    expected_paths|={NP+"evidence/OuterElevenTenEightFourNineEighteen."+s+".log" for s in ("compile","official_replay","imported_audit")}
    ck("exact bounded projection paths",set(decoded)==expected_paths)

    boot={n[len(BP):]:b for n,b in arc.items() if n.startswith(BP)}
    def bj(n):return json.loads(boot[n])
    gt=auth["packet_tree"];grows={r["path"]:r for r in gt["tree"] if r["type"]=="blob"}
    ck("exact native head and genuine review parent",auth["actual_head"]["sha"]==HEAD and [r["sha"] for r in auth["actual_head"]["parents"]]==["29320c9d30d4d3b1d78fef6fbab0e1a1a9c225e3"])
    ck("exact three activation files",len(auth["actual_head"]["files"])==3 and {x["filename"].split("/")[-1] for x in auth["actual_head"]["files"]}=={"gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json","research-f86-eight18-explicit-carry-native-20261225.yml"})
    chain=[("actual_head","root_tree",None),("root_tree","research_tree","research"),("research_tree","checkpoints_tree","checkpoints"),("checkpoints_tree","packet_tree","f86-eight18-explicit-carry-native-20261225"),("root_tree","github_tree",".github"),("github_tree","workflows_tree","workflows")]
    for a,b,p in chain:
        expected=auth[a]["commit"]["tree"]["sha"] if p is None else next(x["sha"] for x in auth[a]["tree"] if x["path"]==p)
        ck("Git hierarchy "+b,expected==auth[b]["sha"] and not auth[b].get("truncated",False))
    for name in ("root_tree","research_tree","checkpoints_tree","github_tree","workflows_tree"):
        ck("Git shallow tree hash "+name,tree_sha(auth[name]["tree"])==auth[name]["sha"])
    ck("1143 complete bootstrap files",len(boot)==1143 and set(boot)==set(grows))
    bindings=[]
    for n,b in boot.items():
        g=grows[n];i=inventory[BP+n]
        ck("bootstrap Git bytes "+n,git(b)==g["sha"] and len(b)==g["size"])
        ck("bootstrap Git mode "+n,(int(g["mode"],8)&0o7777)==i["original_zip_mode"])
        bindings.append({"path":n,**pin(b),"git_mode":g["mode"],"original_zip_mode":i["original_zip_mode"]})
    wf=boot["WORKFLOW.yml"];wr=next(x for x in auth["workflows_tree"]["tree"] if x["path"]=="research-f86-eight18-explicit-carry-native-20261225.yml")
    ck("actual installed workflow complete",wf==auth["workflow_body"].encode() and git(wf)==wr["sha"] and len(wf)==wr["size"])
    pins=bj("gate_pins.json");review=bj("INDEPENDENT_CONTROL_REVIEW.json");req=bj("CONTROL_REVIEW_REQUIREMENTS.json")
    scope={"accepted_inputs":43,"new_modules":1,"new_endpoints":1,"native_stages":3}
    ck("enabled exact scope",pins["enabled"] is True and pins["activation_blockers"]==[] and pins["new_scope"]==scope)
    ck("1142 exact operative pins",len(pins["files"])==1142 and set(pins["files"])==set(boot)-{"gate_pins.json"})
    for n,h in pins["files"].items():ck("operative pin "+n,sha(boot[n])==h)
    ck("genuine original control approval",boot["INDEPENDENT_CONTROL_REVIEW.json"]==auth["control_review_origin"]["text"].encode())
    ck("two-field control descriptor",pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":sha(boot["INDEPENDENT_CONTROL_REVIEW.json"])})
    approved={n:h for n,h in pins["files"].items() if n!="INDEPENDENT_CONTROL_REVIEW.json"}
    ck("1141 exact immutable approvals",len(approved)==1141 and review["approved_immutable_input_sha256"]==approved)
    ck("genuine control status and scope",review["status"]==req["status_required"]=="PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE" and review["approved_scope"]==req["approved_scope"]==scope)
    for k in ("approved_limits","approved_code_sha256","approved_workflow_sha256","approved_input_handoff_sha256"):
        ck("genuine control requirement "+k,review[k]==req[k])
    for n,h in review["approved_code_sha256"].items():ck("approved code "+n,sha(boot[n])==h)
    ck("workflow and handoff approved",sha(wf)==review["approved_workflow_sha256"] and sha(boot["ACCEPTED43_HANDOFF.json"])==review["approved_input_handoff_sha256"])
    ck("exact closure descriptor",pins["closure"]=={"file":"accepted_imports.json","sha256":sha(boot["accepted_imports.json"]),"expected_import_count":43})
    ck("exact unchanged limits",pins["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864})
    claim=bj("ACTUAL_NATIVE_CLAIM.json")["task"]
    ck("original issued f4 snapshot",claim==req["current_task_snapshot"] and claim["fence"]==pins["native_task_fence"]==4 and claim["agentNumber"]==64 and claim["owner"]=="bowen" and claim["taskId"]=="p196-r64-eight18-native-43-1-1" and claim["resultEventId"] is None)

    sr=bj("explicit_carry_review/INDEPENDENT_SOURCE_REVIEW.json")
    ck("genuine complete current source review",boot["explicit_carry_review/INDEPENDENT_SOURCE_REVIEW.json"]==auth["source_review_origin"]["text"].encode())
    ck("original public source scope",sr["schema"]==1 and sr["status"]=="PASS_UNCOMPILED" and sr["candidate"]["commit"]=="fcea33c4c3911b697423bc64d6a274c2d9585223" and sr["original_binders"]==17 and sr["original_premises"]==14 and sr["exact_source_scope"]=={"new_modules":1,"endpoints":1})
    source=arc[NP+"lean/"+REL+".lean"];audit=arc[NP+"lean/Audits/OuterElevenTenEightFourNineEighteen.lean"];obj=arc[NP+"objects/"+REL+".olean"]
    target=pins["targets"][0]
    ck("actual source exact",fixed(source,30052,SOURCE) and source==boot[target["source_file"]] and sr["source"]["sha256"]==SOURCE)
    ck("actual literal audit exact",fixed(audit,3070,AUDIT) and audit==boot[target["audit_file"]] and sr["audit"]["sha256"]==AUDIT)
    ck("actual raw object exact",fixed(obj,2148728,OBJECT))
    ss=source.decode();aa=audit.decode();ep=bj("ENDPOINTS.json")["endpoints"][0]
    rawtype=ss.split("theorem "+END.split(".")[-1],1)[1].split(" := by",1)[0]
    audittype=aa.split("example",1)[1].split(" := by",1)[0]
    ck("exact public source type",rawtype==sr["full_type"]==ep["literal_type"])
    ck("exact full literal audit type",audittype==sr["full_literal_type"]==ep["audit_literal_type"])
    ck("complete current literal audit",aa==sr["full_audit_text"])
    ck("original17/14 metadata exact",ep["original_binders"]==17 and ep["original_premises"]==14)
    ck("only accepted Eight49 import",re.findall(r"^import\s+(\S+)",ss,re.M)==["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"] and re.findall(r"^import\s+(\S+)",aa,re.M)==[MOD])
    ck("no actual source admissions",re.search(r"\b(sorry|admit|native_decide|axiom)\b",re.sub(r"/-.*?-/","",ss,flags=re.S)) is None)
    ck("full original argument application",END+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree" in aa)
    failure_names=[n for n in boot if n.startswith("actual_51884678468_1/")]
    ck("47 latest failure bodies retained",len(failure_names)==47)
    for n in failure_names:ck("prior failure current authenticated "+n,git(boot[n])==grows[n]["sha"])
    fm=bj("actual_51884678468_1/EVIDENCE_MANIFEST.json")
    ck("latest failure45 payloads plus manifest and readback",len(fm["rows"])==45 and set(failure_names)=={"actual_51884678468_1/"+n for n in fm["rows"]}|{"actual_51884678468_1/EVIDENCE_MANIFEST.json","actual_51884678468_1/SOURCE_READBACK.json"})
    for n,row in fm["rows"].items():
        b=boot["actual_51884678468_1/"+n]
        ck("latest failure original identity "+n,pin(b)=={k:row[k] for k in ("bytes","sha256","git_blob_sha1")})
    oldfailure=[n for n in boot if n.startswith("actual_51878673235_1/")]
    ck("earlier33 failure bodies separately retained",len(oldfailure)==33)
    baseline=bj("BASELINE_PRESERVATION.json")
    ck("all1034 preceding bootstrap identities listed",len(baseline["rows"])==baseline["baseline_body_count"]==1034 and len({r["original_path"] for r in baseline["rows"]})==1034)
    for row in baseline["rows"]:
        n=row["preserved_path"];b=boot[n]
        ck("preceding bootstrap preserved "+row["original_path"],pin(b)=={k:row[k] for k in ("bytes","sha256","git_blob_sha1")} and grows[n]["mode"]==row["mode"])

    run=json.loads(arc[NP+"evidence/run.json"]);manifest=bj("accepted_imports.json");intake=json.loads(arc[NP+"evidence/imports/intake.json"])
    ck("root decoded receipt equals original archive",run==expectation["original_record"])
    ck("actual accepted manifest exact",arc[NP+"evidence/imports/accepted_imports.json"]==boot["accepted_imports.json"])
    ck("actual intake exact",sha(arc[NP+"evidence/imports/intake.json"])==run["intake_sha256"] and intake["manifest_sha256"]==sha(boot["accepted_imports.json"]) and intake["status"]=="passed" and intake["native_commands_run"]==0 and intake["context_conflicts"]==[])
    imports=manifest["imports"];im={x["module"]:x for x in imports};tm={x["module"]:x for x in intake["modules"]}
    expected_snapshot={x["module"].replace(".","/")+".olean":x["object"]["sha256"] for x in imports}
    ck("exact 43 original object identities",len(imports)==len(im)==len(tm)==43 and run["accepted_import_snapshot"]==intake["object_snapshot"]==expected_snapshot)
    ck("exact 44-node source graph",run["source_graph"]=={**{x["module"]:x["imports"] for x in imports},MOD:target["source_imports"]} and len(run["source_graph"])==44)
    for mod,row in im.items():
        actual=tm[mod];rel=mod.replace(".","/");n=NP+"evidence/imports/"+rel+".lean";source_row=row["source"];object_row=row["object"]
        ck("accepted source bytes "+mod,n in arc and len(arc[n])==source_row["bytes"] and sha(arc[n])==source_row["sha256"])
        ck("original source/object/providers "+mod,actual["imports"]==row["imports"] and actual["source_provider"]==source_row and actual["object_provider"]==object_row and actual["original_acceptance"]==row["original_acceptance"])
        ck("original sizes/hash fields "+mod,actual["source_bytes"]==source_row["bytes"] and actual["source_sha256"]==source_row["sha256"] and actual["object_bytes"]==object_row["bytes"] and actual["object_sha256"]==object_row["sha256"])
        ck("original accepted link "+mod,run["accepted_import_links"][rel+".olean"]=={"target":actual["object_path"],"object_sha256":object_row["sha256"]})
        ck("same concrete source evidence path "+mod,actual["source_path"]=="/home/runner/work/_temp/"+n)
    for r in intake["receipts"]:
        rel=Path(r["path"]).relative_to("/home/runner/work/_temp").as_posix()
        ck("actual original receipt "+rel,rel in arc and len(arc[rel])==r["bytes"] and sha(arc[rel])==r["sha256"])
    ck("historical null modes preserved",im["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"]["source"]["original_mode"] is None)
    ck("original input cohorts exact",all(run[k]==v for k,v in {"accepted_import_count":43,"original35_count":35,"accepted91_count":3,"accepted_prior_ten_count":2,"accepted_boundary_count":1,"accepted_eight_count":1,"accepted_eight49_count":1}.items()))
    ck("original acceptance authority exact",run["original_acceptance_authority"]==manifest["authority"])
    ck("historical runtime unknowns null",run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
    ck("current runtime original manifest exact",sha(boot["runtime_manifest.json"])==RUNTIME and arc["runtime-evidence/runtime_manifest.json"]==boot["runtime_manifest.json"])
    runtime_manifest=json.loads(boot["runtime_manifest.json"])
    ck("complete runtime manifest counts",len(runtime_manifest["files"])==5145 and sum(x["type"]=="file" for x in runtime_manifest["files"])==4672 and len({x["path"] for x in runtime_manifest["files"]})==5145)
    ck("actual runtime settings exact",run["runtime"]==pins["runtime"])
    ck("actual head pins scope",run["source_commit"]==HEAD and run["pins_sha256"]==sha(boot["gate_pins.json"]) and run["scope"]==scope)
    def rc(label,r):
        ck(label+" runtime counts",r["status"]=="passed" and r["manifest_sha256"]==RUNTIME and r["declared_records"]==5145 and r["actual_entries"]==5151 and r["declared_regular_files"]==4672)
        ck(label+" runtime identity",r["expected_records_sha256"]==r["actual_records_sha256"]==RUNTIME_RECORDS and r["missing"]==r["extra"]==r["changed"]==[])
        ck(label+" runtime6 parents",len(r["hydrator_parent_directories"])==6 and all(x["mode"]==0o755 and x["type"]=="directory" for x in r["hydrator_parent_directories"].values()))
    def pc(label,p):
        ck(label+" complete43 input status",p["status"]=="passed" and p["accepted_import_count"]==p["actual_link_count"]==43 and p["restored_objects"]=={"status":"passed","count":43} and p["failures"]==p["mode_failures"]==[])
        ck(label+" same target object",p["new_object_hashes"]=={REL+".olean":OBJECT})
        rc(label,p["runtime"])
    rc("before native",run["runtime_inventory_before_native"])
    ck("exact3 native launches",len(run["stages"])==run["native_processes_started"]==run["native_launch_attempts"]==3)
    ck("run and one target passed",run["status"]=="passed" and len(run["targets"])==1 and run["targets"][0]["status"]=="passed")
    ck("zero old proof/key operations",all(run[k]==0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes")) and run["canonical_activation"] is False)
    flags=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
    lean="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    stage_times=[]
    for s,name in zip(run["stages"],("compile","official_replay","imported_audit")):
        ck(name+" exact success",s["stage"]==name and s["module"]==MOD and s["status"]=="passed" and s["returncode"]==0 and not s.get("timeout",False) and 0<=s["seconds"]<1200)
        b=arc[NP+"evidence/"+s["log"]]
        ck(name+" log hash",sha(b)==s["log_sha256"])
        if name=="compile":cmd=[lean,*flags,"-o","/home/runner/work/_temp/"+NP+"objects/"+REL+".olean",REL+".lean"]
        elif name=="official_replay":cmd=[checker,MOD]
        else:cmd=[lean,*flags,"Audits/OuterElevenTenEightFourNineEighteen.lean"]
        ck(name+" exact command and cwd",s["command"]==cmd and s["cwd"]=="/home/runner/work/_temp/"+NP+"lean")
        expected=b"" if name=="official_replay" else ("'"+END+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n").encode()
        ck(name+" exact standard-axiom/replay output",b==expected)
        pc(name,s["postcheck"]);stage_times.append({"stage":name,"seconds":s["seconds"]})
    pc("latest",run["latest_postcheck"])
    actual_target=run["targets"][0]
    ck("actual target source/audit/object",actual_target["module"]==MOD and actual_target["source_sha256"]==SOURCE and actual_target["audit_sha256"]==AUDIT and actual_target["object_sha256"]==OBJECT)
    ck("actual endpoint axioms",actual_target["endpoint_axioms"]=={END:["propext","Classical.choice","Quot.sound"]})
    ck("null new trace/key",actual_target["trace_sha256"] is None and actual_target["canonical_replay_key"] is None)
    code=boot["run_gate.py"].decode();helper=boot["runtime_helpers.py"].decode()
    ast.parse(code);ast.parse(helper)
    ck("restored root failure propagates",'if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"' in code)
    ck("mode/runtime failures propagate",'if result["mode_failures"]:\n            result["status"] = "failed"' in code and 'if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"' in code and 'need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")' in code)
    ck("same object guards",'need(digest(obj) == same_hash, "Same-object replay identity changed")' in code and 'need(digest(obj) == same_hash, "Same-object imported audit identity changed")' in code)
    ck("unchanged resource implementation",all(x in helper for x in ("os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})","resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES,) * 2)","resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)","resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES,) * 2)")) and "proc.wait(timeout=WALL_SECONDS)" in code)

    ck("captured provider run identity",original_run["id"]==51891982051 and original_run["run_attempt"]==1 and original_run["head_sha"]==HEAD and original_run["status"]=="completed" and original_run["conclusion"]=="success" and original_run["head_branch"]=="research/f86-eight18-explicit-carry-native-20261225")
    jobs=original_jobs["jobs"]
    ck("captured one success job",original_jobs["total_count"]==len(jobs)==1 and jobs[0]["id"]==160435301881 and jobs[0]["run_id"]==51891982051 and jobs[0]["head_sha"]==HEAD and jobs[0]["run_attempt"]==1 and jobs[0]["conclusion"]=="success" and all(x["conclusion"]=="success" for x in jobs[0]["steps"]))
    ck("successful actual preflight before runtime",[(s["number"],s["conclusion"]) for s in jobs[0]["steps"] if s["number"] in (3,4,5)]==[(3,"success"),(4,"success"),(5,"success")])
    pre=json.loads(arc["r64-eight18-bootstrap.log"])
    ck("original zero-native bootstrap pass",pre=={"status":"preflight_passed","scope":scope,"native_processes_started":0})

    dump("ARCHIVE_INVENTORY.json",{"schema":1,"outer":pin(outer),"inner":pin(inner),"raw_job_log":pin(log),"members":inventory})
    dump("BOOTSTRAP_BINDINGS.json",{"schema":1,"head":HEAD,"packet_tree":gt["sha"],"complete_rows":bindings,"current_pins":1142,"immutable_approvals":1141})
    dump("PROJECTION_BINDINGS.json",{"schema":1,"status":"PASS","actual_frames":len(frames),"actual_chunks":len(chunks),"files":files,"complete":done})
    dump("FULL_TYPE_BINDING.json",{"schema":1,"module":MOD,"endpoint":END,"source":pin(source),"audit":pin(audit),"object":pin(obj),"original_binders":17,"original_premises":14,"source_type":rawtype,"full_literal_type":audittype,"full_audit":aa,"endpoint_axioms":actual_target["endpoint_axioms"]})
    dump("INPUT_RUNTIME_PRESERVATION.json",{"schema":1,"accepted_manifest":manifest,"actual_intake":intake,"current_snapshot":run["accepted_import_snapshot"],"current_links":run["accepted_import_links"],"runtime_manifest":pin(boot["runtime_manifest.json"]),"runtime_before":run["runtime_inventory_before_native"],"all_stage_postchecks":[s["postcheck"] for s in run["stages"]],"latest":run["latest_postcheck"],"historical_unknowns_preserved":True,"physical_input_and_runtime_roots_rehashed_now":False,"qualification":"Complete sealed original native preservation records and authenticated fail-closed source are checked. Their historical physical roots are not present in this ZIP and are not freshly rehashed."})
    dump("LIBRARY_CUSTODY.json",{"schema":1,"saved_path":str(outer_path),"current_xattrs":attrs,"original_library_record":expectation["library"],"root_original_log_acquisitions":1,"root_original_artifact_acquisitions":1,"reviewer_original_provider_requests":0,"reviewer_new_library_materializations":0,"private_transfer_metadata_read":False})
    failures=[x for x in checks if not x["pass"]]
    result={"schema":1,"status":"PASS_COMPLETE_ORIGINAL_CUSTODY" if not failures else "FAIL","check_count":len(checks),"passed":len(checks)-len(failures),"failed":len(failures),"failures":failures,"checks":checks,
      "facts":{"run":51891982051,"job":160435301881,"attempt":1,"head":HEAD,"old_inputs":43,"new_modules":1,"new_endpoints":1,"native_stages":3,"zip_members":1235,"export_payloads":1234,"bootstrap_files":1143,"projection_files":9,"projection_chunks":108,"full_runtime_records":5151,"original_binders":17,"original_premises":14,"prior_failure_files":len(failure_names),"stage_times":stage_times},
      "object":pin(obj),"source":pin(source),"audit":pin(audit),
      "execution_boundary":{"own_data_verifier":1,"Python_AST_parse_only":2,"controller":0,"project_helper":0,"Lean":0,"official_checker":0,"model":0,"original_provider_acquisition":0,"ref_mutation":0}}
    dump("REVIEW_CHECK_RESULT.json",result)
    print(json.dumps({k:result[k] for k in ("status","check_count","passed","failed","failures","facts")},ensure_ascii=False))
    return 0 if not failures else 1
if __name__=="__main__":
    try:sys.exit(main())
    except Exception as exc:
        OUT.mkdir(parents=True,exist_ok=True)
        dump("REVIEW_EXCEPTION.json",{"exception":type(exc).__name__,"message":str(exc),"checks":checks,"execution_boundary":"Data verification only; no project/native code imported or invoked."})
        raise
