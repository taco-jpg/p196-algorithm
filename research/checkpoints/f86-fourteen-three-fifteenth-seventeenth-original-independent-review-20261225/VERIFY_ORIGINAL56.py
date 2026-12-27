#!/usr/bin/env python3
"""Independent saved-DATA review. No network, project/helper/native/ref actions."""
import base64, binascii, copy, hashlib, json, re, sys
from pathlib import Path, PurePosixPath

HEAD = "b496fe94715f2c634f7a104bd5d25d176bedacca"
RUN, JOB = 52036712608, 160895761513
CUSTODY = "b12865accda83f91cac2cdaa06e65a5f2dc1d9c2"
RESERVATION = "ab706c949d031dab9b17451f9e8b9ac842e9f2c3"
DISABLED = "0068b11efcc18411b5d5deb28f9e1ac8768a1d1e"
ROOT = "research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-native-20261225"
CROOT = "research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-original-intake-20261225"
PREFIX = "r64-fourteen-three-fifteenth-seventeenth-native/"
BOOT = "r64-fourteen-three-fifteenth-seventeenth-bootstrap/"
BOOT_LOG = "r64-fourteen-three-fifteenth-seventeenth-bootstrap.log"
EXPORT = "r64-fourteen-three-fifteenth-seventeenth-native-export-manifest.json"
LABELS = ["OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport",
          "OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport"]
MODULES = ["P196.Actual196NongrowthAdjacency." + x for x in LABELS]
SCOPE = {"accepted_inputs":56,"new_modules":2,"new_endpoints":2,"native_stages":6}
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
AXIOMS = ["propext","Classical.choice","Quot.sound"]
OBJECT_SHA = "93c94c7347119bafc70f6e0a2a12688946168100d9689186bfa14d8b63b70422"
OBJECT_GIT = "0b10d46c8fcb29ec0db556a24ae808330ced34d7"
LOG_SHA = "83bbbf956571d32781377dcd90ac18fa847f911987f42b0e53c39e8089ca60c4"
CONTROL_SHA = "d3092cf33b20f4ec4c0701c3cd7d4147b1c7c3efeb615836ac97ab86a5a250f5"
PINS_SHA = "8ffba23d90687b311c6ef2f8695b5d63687eb8d4c69250748267dcc45cf12ce7"
WORKFLOW_SHA = "cbe95c8bfdff5eb23673001cb04790793084ed3d7d33b9d4d159f3001a4f0a9d"
CHECKS, IDS, DERIVED, READS = [], set(), {}, []

def check(label, value, detail=None):
    if label in IDS: raise ValueError("Duplicate check: " + label)
    IDS.add(label); row={"check":label,"passed":bool(value)}
    if detail is not None: row["detail"]=detail
    CHECKS.append(row)
    return bool(value)

def pin(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
            "crc32":format(binascii.crc32(data)&0xffffffff,"08x")}

def unique(rows):
    d={}
    for k,v in rows:
        if k in d: raise ValueError("Duplicate JSON key: "+k)
        d[k]=v
    return d
def parse(data): return json.loads(data.decode("utf-8"),object_pairs_hook=unique)
def raw(path):
    p=Path(path)
    if p.is_symlink() or not p.is_file(): raise ValueError("Not regular saved DATA: "+str(p))
    return p.read_bytes()
def load(path): return parse(raw(path))
def dump(x): return (json.dumps(x,ensure_ascii=False,indent=2)+"\n").encode()
def canonical(x): return json.dumps(x,ensure_ascii=True,sort_keys=True,separators=(",",":")).encode()
def identity(label,data,expected,fields=("bytes","sha256","git_blob_sha1")):
    actual=pin(data)
    check(label,all(actual[k]==expected[k] for k in fields),
          {"actual":actual,"expected":{k:expected[k] for k in fields}})
    return actual
def safe(n):
    return (isinstance(n,str) and bool(n) and str(PurePosixPath(n))==n and not n.startswith("/")
            and "\\" not in n and ":" not in n
            and all(p not in ("",".","..") for p in n.split("/"))
            and all(ord(c)>=32 and ord(c)!=127 for c in n)
            and all(p.upper()!="TRANSFER_PRIVATE.JSON" for p in n.split("/")))
def tree_sha(rows):
    rs=sorted(rows,key=lambda r:(r["path"]+("/" if r["type"]=="tree" else "")).encode())
    data=b"".join(("40000" if r["type"]=="tree" else r["mode"]).encode()+b" "+r["path"].encode()+b"\0"+bytes.fromhex(r["sha"]) for r in rs)
    return hashlib.sha1(b"tree "+str(len(data)).encode()+b"\0"+data).hexdigest()
def check_tree(label,obj,recursive=False):
    check(label+".complete",obj.get("truncated") is False)
    entries=obj["tree"]
    check(label+".unique",len({r["path"] for r in entries})==len(entries))
    if not recursive:
        check(label+".hash",tree_sha(entries)==obj["sha"]);return
    dirs={"":[]}; table={r["path"]:r for r in entries}
    for r in entries:
        parent,sep,name=r["path"].rpartition("/")
        dirs.setdefault(parent,[]).append({**r,"path":name})
        if r["type"]=="tree":dirs.setdefault(r["path"],[])
    for p in sorted(dirs):
        check(label+".hash."+(p or "ROOT"),tree_sha(dirs[p])==(obj["sha"] if p=="" else table[p]["sha"]))
def bind_git(label,data,row):
    x=pin(data)
    check(label,x["bytes"]==row["size"] and x["git_blob_sha1"]==row["sha"]
          and row["type"]=="blob" and row["mode"]=="100644",x)
    return x
def runtime_guard(label,observed,inventory_sha,records_sha):
    parents=["runtime/checker","runtime/system-libraries","runtime/system-libraries/usr",
             "runtime/system-libraries/usr/lib","runtime/system-libraries/usr/lib/x86_64-linux-gnu","runtime/toolchain"]
    check(label,observed=={"status":"passed","manifest_sha256":inventory_sha,
        "declared_records":5145,"actual_entries":5151,"declared_regular_files":4672,
        "hydrator_parent_directories":{p:{"path":p,"type":"directory","mode":493} for p in parents},
        "expected_records_sha256":records_sha,"actual_records_sha256":records_sha,
        "missing":[],"extra":[],"changed":[],
        "provenance_fields":"Original source/source_target retained from the exact pinned manifest."})
def binders(s):
    depth,start,names=0,None,[]
    for i,c in enumerate(s):
        if c=="(":
            if depth==0:start=i+1
            depth+=1
        elif c==")":
            depth-=1
            if depth<0:raise ValueError("Unbalanced telescope")
            if depth==0:names.append(s[start:i].split(":",1)[0].strip())
    if depth:raise ValueError("Unclosed telescope")
    return names

def verify(context,custody):
    context,custody=Path(context),Path(custody)
    a,git=context/"authority/active",context/"git"
    for kind in ("custody","active"):
        commit=load(git/(kind+"_commit.json"))
        names=[kind+"_"+x for x in ("root","research","checkpoints","packet")]
        trees=[load(git/(n+".json")) for n in names]
        for n,t in zip(names,trees):check_tree(n,t,n.endswith("_packet"))
        ep=RESERVATION if kind=="custody" else "afbd3d8459ce4e74e44f20dd304f581684461898"
        er="d945c14005e487746414995ecfec93bb32f277ee" if kind=="custody" else "4c1740c0043017db4add515821a077bf3e4ac939"
        check(kind+".commit",commit["sha"]==(CUSTODY if kind=="custody" else HEAD)
              and [r["sha"] for r in commit["parents"]]==[ep] and commit["tree"]["sha"]==trees[0]["sha"]==er)
        stem=(CROOT if kind=="custody" else ROOT).split("/")[-1]
        for i,component in enumerate(("research","checkpoints",stem)):
            check(kind+".spine."+component,next(r for r in trees[i]["tree"] if r["path"]==component)["sha"]==trees[i+1]["sha"])
    ct,at=load(git/"custody_packet.json"),load(git/"active_packet.json")
    cr={r["path"]:r for r in ct["tree"] if r["type"]=="blob"}
    ar={r["path"]:r for r in at["tree"] if r["type"]=="blob"}
    check("custody.census",len(cr)==23 and len(ct["tree"])==34 and ct["sha"]=="b5c9a3e5f04ef12313bfee6508967cfdacca4660")
    check("active.census",len(ar)==2813 and len(at["tree"])==3397 and at["sha"]=="e694a9ca9a2a14988834b67282f8b28526b5eadd")
    original_bindings=load(context/"ORIGINAL_CUSTODY_WHOLE_BINDINGS.json")
    check("custody.new19",len(original_bindings)==len({r["path"] for r in original_bindings})==19)
    for r in original_bindings:
        data=raw(custody/r["path"])
        identity("custody.whole."+r["path"],data,r)
        bind_git("custody.git."+r["path"],data,cr[r["path"]])
        READS.append({"source":"original_custody",**r})
    for name in ("ACTUAL_ARTIFACT_METADATA.json","ACTUAL_JOB_METADATA.json","ACTUAL_RUN_METADATA.json","ORIGINAL_LOG_REQUEST_RESERVATION.json"):
        x=bind_git("custody.inherited."+name,raw(context/"saved_metadata"/name),cr[name])
        READS.append({"source":"saved_metadata","path":name,**x,"mode":"100644"})
    comp=load(git/"custody_compare.json")
    check("custody.exact19adds",comp["status"]=="ahead" and comp["ahead_by"]==comp["total_commits"]==1
          and comp["behind_by"]==0 and len(comp["files"])==19
          and {(r.get("filename") or r.get("path")) for r in comp["files"]}=={CROOT+"/"+r["path"] for r in original_bindings}
          and all(r["status"]=="added" for r in comp["files"]))
    pins_raw,control_raw=raw(a/"gate_pins.json"),raw(a/"INDEPENDENT_CONTROL_REVIEW.json")
    pins,control=parse(pins_raw),parse(control_raw)
    check("active.pins_hard_identity",pin(pins_raw)["sha256"]==PINS_SHA)
    check("active.control_hard_identity",pin(control_raw)["sha256"]==CONTROL_SHA)
    check("active.descriptor",pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":CONTROL_SHA})
    check("active.scope",pins["enabled"] is True and pins["activation_blockers"]==[]
          and pins["new_scope"]==SCOPE and pins["limits"]==LIMITS and pins["native_task_fence"]==2)
    check("active.current_genuine_schema",control["schema"]==1
          and control["status"]=="PASS_FOURTEEN_THREE_FIFTEENTH_SEVENTEENTH56_SOURCE_CONTROL_REVIEW_INACTIVE"
          and control["candidate"]["commit"]==DISABLED and control["approved_scope"]==SCOPE
          and control["approved_limits"]==LIMITS and control["native_acceptance"] is False
          and control["native_execution_performed"] is False and control["ref_activation_performed"] is False
          and control["original_acquisition_performed"] is False)
    check("active.claim",control["approved_frozen_task"]==load(a/"ACTUAL_NATIVE_CLAIM.json")["task"])
    disabled=load(context/"authority/disabled/gate_pins.json")
    p=copy.deepcopy(disabled);p["enabled"]=True;p["activation_blockers"]=[]
    p["control_review"]["sha256"]=CONTROL_SHA;p["files"]["INDEPENDENT_CONTROL_REVIEW.json"]=CONTROL_SHA
    check("active.exact_allowed_finalization",pins==p and disabled["enabled"] is False)
    dt=load(git/"disabled_packet.json");check_tree("disabled.packet",dt,True)
    dr={r["path"]:r for r in dt["tree"] if r["type"]=="blob"}
    check("active.same_paths",set(ar)==set(dr))
    changed=[]
    for path in sorted(ar):
        r,d=ar[path],dr[path]
        same=(r["mode"],r["size"],r["sha"])==(d["mode"],d["size"],d["sha"])
        if not same:changed.append(path)
        check("active.finalization_row."+path,same or path in ("gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"))
    check("active.exact2changed",changed==["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"])
    check("active.pin_map",len(pins["files"])==2812 and set(pins["files"])==set(ar)-{"gate_pins.json"})
    approved={k:v for k,v in pins["files"].items() if k!="INDEPENDENT_CONTROL_REVIEW.json"}
    check("active.genuine_whole_immutable_map",control["approved_immutable_input_sha256"]==approved and len(approved)==2811)
    for path in sorted(pins["files"]):
        check("active.pin."+path,safe(path) and re.fullmatch("[0-9a-f]{64}",pins["files"][path]) is not None
              and ar[path]["mode"]=="100644")
    for path in sorted(a.rglob("*")):
        if path.is_file():
            name=path.relative_to(a).as_posix();data=raw(path)
            x=bind_git("active.whole_git."+name,data,ar[name])
            if name!="gate_pins.json":check("active.whole_sha."+name,x["sha256"]==pins["files"][name])
            READS.append({"source":"active_authority","path":name,**x,"mode":"100644"})
    workflow=raw(context/"authority/ACTIVE_WORKFLOW.yml")
    check("active.workflow_copy",workflow==raw(a/"WORKFLOW.yml") and pin(workflow)["sha256"]==control["approved_workflow_sha256"]==WORKFLOW_SHA)
    check("active.counts",control["current_counts"]["files"]==2813 and control["current_counts"]["pins"]==2812
          and control["current_counts"]["immutable_approvals"]==2811 and len(control["approved_code_sha256"])==7)
    for name,sha in sorted(control["approved_code_sha256"].items()):check("active.code."+name,pins["files"][name]==sha)
    code=raw(a/"run_gate.py").decode()
    native=code[code.index("        def stage("):code.index('        need(len(record["targets"])')].encode()
    identity("active.exact_native3921",native,{"bytes":3921,"sha256":"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4","git_blob_sha1":"d360d103c9ef569e6400ca7ed617f8c46566187d"})
    check("active.dedicated_route",pins["proposed_branch"]=="research/f86-fourteen-three-fifteenth-seventeenth-native-20261225"
          and pins["proposed_workflow"]==".github/workflows/research-f86-fourteen-three-fifteenth-seventeenth-native-20261225.yml")
    log=raw(custody/"ORIGINAL_JOB_LOG.txt")
    identity("original.complete_log",log,{"bytes":7824228,"sha256":LOG_SHA,"git_blob_sha1":"dd67f9ea0272676d33646f354e34def134641d48"})
    pat=re.compile(r"^\ufeff?\d{4}-\d{2}-\d{2}T[0-9:.]+Z P196_EVIDENCE_JSON (\{.*\})$")
    frames,lines=[],[]
    for number,line in enumerate(log.decode().split("\n"),1):
        m=pat.fullmatch(line)
        if m:frames.append(parse(m.group(1).encode()));lines.append(number)
    announced=[r for r in frames if r["kind"]=="file"]
    chunks=[r for r in frames if r["kind"]=="chunk"]
    ends=[r for r in frames if r["kind"]=="complete"]
    check("projection.census",len(frames)==254 and len(announced)==12 and len(chunks)==241
          and len(ends)==1 and frames[-1]==ends[0] and all(r["kind"] in ("file","chunk","complete") for r in frames))
    check("projection.unique_safe_paths",len({r["path"] for r in announced})==12
          and all(safe(r["path"]) for r in announced) and all(r["path"] in {f["path"] for f in announced} for r in chunks))
    files,member_rows,chunk_rows,cursor={},[],[],0
    for f in announced:
        path=f["path"]
        check("projection.file_schema."+path,set(f)=={"kind","path","bytes","sha256","chunks","crc32","original_zip_mode"}
              and f["original_zip_mode"]==420 and 0<=f["bytes"]<=16777216)
        check("projection.file_order."+path,frames[cursor]==f);cursor+=1
        parts=[r for r in chunks if r["path"]==path]
        check("projection.parts."+path,len(parts)==f["chunks"]==max(1,(f["bytes"]+24575)//24576))
        bodies,offset=[],0
        for index,r in enumerate(parts):
            label="projection.chunk."+path+"."+str(index)
            check(label+".schema",set(r)=={"kind","path","index","offset","bytes","sha256","base64"})
            data=base64.b64decode(r["base64"],validate=True)
            check(label+".base64",base64.b64encode(data).decode("ascii")==r["base64"])
            check(label+".extent_order",r["index"]==index and r["offset"]==offset
                  and len(data)==r["bytes"]==min(24576,f["bytes"]-offset) and frames[cursor]==r)
            actual=identity(label+".bytes",data,r,("bytes","sha256"))
            chunk_rows.append({"path":path,"index":index,"offset":offset,**actual})
            bodies.append(data);offset+=len(data);cursor+=1
        data=b"".join(bodies)
        actual=identity("projection.whole."+path,data,f,("bytes","sha256","crc32"))
        check("projection.published_bytes."+path,data==raw(custody/"original"/path))
        bind_git("projection.git."+path,data,cr["original/"+path])
        files[path]=data
        member_rows.append({"path":path,**actual,"original_permission_mode":f["original_zip_mode"],
                            "original_frame_zip_mode_field":f["original_zip_mode"]})
    complete=ends[0]
    check("projection.last_index",cursor==len(frames)-1)
    expected=[BOOT_LOG,EXPORT,PREFIX+"evidence/run.json"]
    for module,label in zip(MODULES,LABELS):
        rel=module.replace(".","/")
        expected += [PREFIX+"lean/"+rel+".lean",PREFIX+"lean/Audits/"+label+".lean",PREFIX+"objects/"+rel+".olean"]
        expected += [PREFIX+"evidence/"+label+"."+s+".log" for s in ("compile","official_replay","imported_audit")]
    absent=sorted([PREFIX+"objects/"+MODULES[1].replace(".","/")+".olean",
                   PREFIX+"evidence/"+LABELS[1]+".official_replay.log",PREFIX+"evidence/"+LABELS[1]+".imported_audit.log"])
    check("projection.exact_expected_and_missing",len(expected)==15 and complete["expected_paths"]==sorted(expected)
          and complete["missing_files"]==[{"path":p,"reason":"absent_from_preserved_original"} for p in absent] and set(files)==set(expected)-set(absent))
    check("projection.complete_index",complete["files"]==[{k:v for k,v in r.items() if k!="kind"} for r in announced])
    check("projection.failure_no_admission",complete["scope"]=="POST_PRESERVATION_BYTE_PROJECTION"
          and complete["transport_complete"] is True and complete["all_expected_members_present"] is False
          and complete["recorded_job_status"]=="failure" and complete["native_acceptance_claimed"] is False
          and complete["projected_partial_objects_are_not_accepted"] is True
          and all(complete[k]==0 for k in ("native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests")))
    check("projection.announced_inner_only",complete["original_inner_archive"]=={"bytes":45287479,"sha256":"047764550007118d18e1a12ac243974bd4a522bb5800bc3e85403f61604439ec"})
    check("projection.total_bytes",sum(len(x) for x in files.values())==5754105)
    check("projection.mode_is_permissions","stat.S_IMODE(info.external_attr>>16)" in workflow.decode())
    DERIVED["projection"]={"frames":254,"files":12,"chunks":241,"complete":1,"bytes":5754105,
        "members":member_rows,"chunk_records":chunk_rows,"missing":absent,"completion":complete,
        "first_log_line":lines[0],"last_log_line":lines[-1],"full_zip_read":False,
        "mode_qualification":"original_zip_mode is stat.S_IMODE(external_attr >> 16), hence permission bits 420 only."}
    rm=load(context/"saved_metadata/ACTUAL_RUN_METADATA.json")
    jm=load(context/"saved_metadata/ACTUAL_JOB_METADATA.json")
    am=load(context/"saved_metadata/ACTUAL_ARTIFACT_METADATA.json")
    check("metadata.actual_terminal_run",rm["id"]==RUN and rm["run_attempt"]==1 and rm["head_sha"]==HEAD
          and rm["head_branch"]==pins["proposed_branch"] and rm["event"]=="push"
          and rm["status"]=="completed" and rm["conclusion"]=="failure" and rm["workflow_id"]==469774693
          and rm["path"]==pins["proposed_workflow"])
    check("metadata.actual_terminal_job",jm["id"]==JOB and jm["run_id"]==RUN and jm["name"]=="verify"
          and jm["status"]=="completed" and jm["conclusion"]=="failure" and jm["logs_url"] is None
          and len(jm["steps"])==9 and all(r["status"]=="completed" for r in jm["steps"]))
    check("metadata.only_native_job_step_failed",
          [(r["number"],r["name"],r["conclusion"]) for r in jm["steps"] if r["conclusion"]!="success"]==
          [(5,"Verify ThreeFifteenth then ThreeNineSeventeenth: two complete original17/14/five endpoints","failure")])
    check("metadata.original_artifact_metadata_only",set(am)=={"artifacts"} and len(am["artifacts"])==1
          and am["artifacts"][0]["id"]==17946748129 and am["artifacts"][0]["size_in_bytes"]==44206320
          and am["artifacts"][0]["digest"]=="sha256:9c6bd02623cda6af0f70fe7885af19f847df2752f48816422cd8a13a77d8169c"
          and am["artifacts"][0]["workflow_run"]["id"]==RUN and am["artifacts"][0]["workflow_run"]["head_sha"]==HEAD)
    slots=load(custody/"ORIGINAL_REQUEST_SLOTS.json")
    res=load(context/"saved_metadata/ORIGINAL_LOG_REQUEST_RESERVATION.json")
    check("metadata.closed_slots",slots["actual_run"]==res["actual_run"]==RUN and slots["actual_job"]==res["actual_job"]==JOB
          and slots["actual_head"]==res["actual_head"]==HEAD and slots["LOG"]["attempts"]==res["LOG"]["attempts"]==1
          and slots["LOG"]["status"]=="CLOSED_COMPLETE_LOG_AND_PROJECTION_VERIFIED" and slots["ART"]["attempts"]==res["ART"]["attempts"]==0)
    check("metadata.complete_log_receipt",slots["LOG"]["whole_log"]=={**{k:pin(log)[k] for k in ("bytes","sha256","git_blob_sha1")},"mode":"100644"})
    export=parse(files[EXPORT]);members=export["members"]
    check("export.full_metadata_census",export["schema"]=="p196-r64-fourteen-three-fifteenth-seventeenth-evidence-export-v1"
          and export["job_status"]=="failure" and len(members)==2938 and export["old_import_roots_exported"] is False
          and export["provider_cache_exported"] is False and export["runtime_binary_archive_exported"] is False)
    check("export.manifest_after_member_census",EXPORT not in members)
    for path in sorted(members):
        m=members[path]
        check("export.safe_record."+path,safe(path) and set(m)=={"bytes","sha256"} and type(m["bytes"]) is int
              and m["bytes"]>=0 and re.fullmatch("[0-9a-f]{64}",m["sha256"]) is not None)
    for path in sorted(files):
        if path!=EXPORT:identity("export.actual_projected."+path,files[path],members[path],("bytes","sha256"))
    omitted=export["omitted_regular_files"]
    check("export.six_historical_omissions",len(omitted)==len({r["path"] for r in omitted})==6 and all(r["reason"]=="not_the_new_object" for r in omitted))
    omitted_rel={r["path"][len(BOOT):] for r in omitted}
    model=load(a/"PIN_EXPORT_DATA_MODEL.json")
    check("export.pin_omission_model",model["bootstrap_files"]==2813 and model["pin_rows"]==2812
          and model["present_pin_rows"]==2806 and model["omitted_pin_rows"]==6 and set(model["omitted_paths"])==omitted_rel)
    boot_members={p[len(BOOT):] for p in members if p.startswith(BOOT)}
    check("export.exact_bootstrap_set",boot_members==set(ar)-omitted_rel and len(boot_members)==2807)
    for path in sorted(ar):
        r=ar[path];name=BOOT+path
        if path in omitted_rel:
            check("export.omitted_identity."+path,path.endswith(".olean") and name not in members
                  and path in pins["files"] and r["mode"]=="100644" and r["size"]>0)
        else:
            sha=PINS_SHA if path=="gate_pins.json" else pins["files"][path]
            check("export.bootstrap_pin."+path,members[name]=={"bytes":r["size"],"sha256":sha})
    object_rel=[m.replace(".","/")+".olean" for m in MODULES]
    check("export.only_first_new_object",{p for p in members if p.startswith(PREFIX+"objects/")}=={PREFIX+"objects/"+object_rel[0]})
    check("export.no_failed_object",PREFIX+"objects/"+object_rel[1] not in members)
    check("export.planned_object_scope",set(export["allowed_new_objects"])=={PREFIX+"objects/"+p for p in object_rel})
    check("export.bootstrap_preflight",parse(files[BOOT_LOG])=={"status":"preflight_passed","scope":SCOPE,"native_processes_started":0})
    DERIVED["export"]={"metadata_records":2938,"bootstrap_records":2807,"bootstrap_git_rows":2813,
        "pinned_rows":2812,"present_pins":2806,"omitted_pins":6,"omitted":omitted,
        "archive_members_independently_inflated":0,"unprojected_member_bodies_read":False}
    endpoints=load(a/"ENDPOINTS.json")["endpoints"];contracts=load(a/"TARGET_CONTRACTS.json")["targets"]
    check("sources.exact_order",[t["module"] for t in pins["targets"]]==[e["module"] for e in endpoints]==[c["module"] for c in contracts]==MODULES)
    full_types=[]
    for i,(target,ep,contract) in enumerate(zip(pins["targets"],endpoints,contracts)):
        module,label=MODULES[i],LABELS[i];auth=pins["source_authorities"][module]
        review_raw=raw(a/auth["file"]);review=parse(review_raw)
        source=files[PREFIX+"lean/"+module.replace(".","/")+".lean"]
        audit=files[PREFIX+"lean/Audits/"+label+".lean"]
        identity("sources.complete_source."+label,source,auth["review_source"])
        identity("sources.complete_audit."+label,audit,auth["review_audit"])
        identity("sources.genuine_review."+label,review_raw,auth)
        check("sources.original_to_pins."+label,pin(source)["sha256"]==target["source_sha256"]==ep["source_sha256"]==pins["files"][target["source_file"]]
              and len(source)==target["source_bytes"] and pin(audit)["sha256"]==target["audit_sha256"]==ep["audit_sha256"]==pins["files"][target["audit_file"]]
              and len(audit)==target["audit_bytes"])
        bind_git("sources.actual_source_git."+label,source,ar[target["source_file"]])
        bind_git("sources.actual_audit_git."+label,audit,ar[target["audit_file"]])
        check("sources.genuine_schema."+label,review["schema"]==1 and review["status"]=="PASS_UNCOMPILED"
              and review["candidate"]["commit"]==auth["candidate_commit"] and review["module"]==module
              and review["endpoint"]==ep["endpoint"] and review["source"]==auth["review_source"] and review["audit"]==auth["review_audit"]
              and review["exact_source_scope"]=={"new_modules":1,"endpoints":1} and review["native_acceptance"] is None and review["new_object"] is None)
        check("sources.real_telescope_schema."+label,review["public_telescope"]==auth["public_telescope_schema"])
        telescope=review["public_telescope"]
        if isinstance(telescope,dict):telescope=telescope["text"]
        check("sources.complete_types."+label,review["complete_source_type"]==contract["complete_source_type"]==ep["literal_type"]
              and review["complete_literal_audit_type"]==contract["complete_literal_audit_type"]==ep["audit_literal_type"]
              and telescope==ep["public_telescope"] and review["full_type"]==ep["literal_type"] and review["full_literal_type"]==ep["audit_literal_type"])
        s,au=source.decode(),audit.decode()
        check("sources.actual_full_declaration."+label,(ep["full_declaration"]+" := by") in s
              and ep["full_declaration"]=="theorem "+ep["endpoint"].split(".")[-1]+ep["literal_type"])
        check("sources.actual_expanded_literal_audit."+label,au.count(ep["audit_literal_type"])==1 and "#print axioms "+ep["endpoint"] in au)
        check("sources.type_hashes."+label,pin(ep["literal_type"].encode())["sha256"]==ep["literal_type_sha256"]
              and pin(ep["audit_literal_type"].encode())["sha256"]==ep["audit_literal_type_sha256"])
        names=binders(telescope)
        expected_names=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]
        five=(" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n"
              "    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →")
        check("sources.original17_14_five."+label,names==expected_names and len([n for n in names if n.startswith("h")])==14
              and ep["explicit_arguments"]==17 and ep["proof_premises"]==14 and ep["conclusion_implications"]==5
              and ep["additional_public_premises"]==0 and ep["literal_type"].startswith(telescope+five)
              and ep["audit_literal_type"].startswith(telescope+five) and review["original_binders"]==17
              and review["original_premises"]==14 and review["original_conclusion_implications"]==5 and review["new_public_premises"]==([] if i==0 else 0))
        check("sources.actual_imports."+label,re.findall(r"^import\s+(\S+)\s*$",s,re.MULTILINE)==target["source_imports"]
              and re.findall(r"^import\s+(\S+)\s*$",au,re.MULTILINE)==target["audit_imports"])
        check("sources.actual_options."+label,re.findall(r"^set_option.*$",s,re.MULTILINE)==["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])
        full_types.append({"module":module,"endpoint":ep["endpoint"],"complete_source_type":ep["literal_type"],
            "complete_literal_audit_type":ep["audit_literal_type"],"public_telescope":telescope,
            "original_binders":17,"original_premises":14,"conclusion_implications":5,"source":pin(source),"audit":pin(audit),
            "native_result":"PASSED_COMPLETE_THREE_STAGES" if i==0 else "FAILED_COMPILE_ONLY"})
    DERIVED["complete_public_types"]=full_types
    run=parse(files[PREFIX+"evidence/run.json"])
    check("native.actual_failed_aggregate",run["schema"]=="p196-r64-fourteen-three-fifteenth-seventeenth-native-v1-receipt"
          and run["source_commit"]==HEAD and run["pins_sha256"]==PINS_SHA and run["scope"]==SCOPE and run["status"]=="failed"
          and run["native_processes_started"]==run["native_launch_attempts"]==4 and len(run["stages"])==4 and len(run["targets"])==1)
    check("native.old_and_canonical_zero",all(run[k]==0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes"))
          and run["canonical_activation"] is False)
    check("native.original_unknowns_preserved",run["original_compiler_binary_sha256"] is None
          and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
    manifest=load(a/"accepted_imports.json");inputs=manifest["imports"]
    check("imports.complete56",manifest["enabled"] is True and len(inputs)==len({r["module"] for r in inputs})==56
          and manifest["records"]==[] and manifest["pending_roots"]==manifest["pending_producers"]==manifest["context_conflicts"]==[]
          and manifest["old_source_compilations"]==manifest["old_replays"]==manifest["canonical_key_updates"]==0)
    snapshot={r["module"].replace(".","/")+".olean":r["object"]["sha256"] for r in inputs}
    check("imports.original56_snapshot",run["accepted_import_snapshot"]==snapshot and run["accepted_import_count"]==56)
    import_root="/home/runner/work/_temp/r64-fourteen-three-fifteenth-seventeenth-native-imports/"
    check("imports.original56_links",run["accepted_import_links"]=={p:{"target":import_root+p,"object_sha256":s} for p,s in snapshot.items()})
    graph={r["module"]:r["imports"] for r in inputs}
    graph.update({t["module"]:t["source_imports"] for t in pins["targets"]})
    closure=load(a/"EXACT_SOURCE_CLOSURE.json")
    check("imports.whole_graph",run["source_graph"]==graph==closure["graph"] and len(graph)==closure["total_nodes"]==58
          and sum(x.startswith("P196.") for v in graph.values() for x in v)==closure["project_edges"]==95
          and sum(x=="Std" for v in graph.values() for x in v)==closure["standard_edges"]==5)
    provider_rows=[]
    for r in inputs:
        name=r["module"]
        for kind in ("source","object"):
            q=r[kind]
            check("imports.provider."+kind+"."+name,q["bytes"]>0 and re.fullmatch("[0-9a-f]{64}",q["sha256"]) is not None
                  and q["kind"] in ("archive_member","repository_file"))
        check("imports.exact_restored_object."+name,snapshot[name.replace(".","/")+".olean"]==r["object"]["sha256"] and name not in MODULES)
        provider_rows.append({"module":name,"imports":r["imports"],"source_provider":r["source"],"object_provider":r["object"],
                              "original_acceptance":r["original_acceptance"]})
    check("imports.original_authority",run["original_acceptance_authority"]==manifest["authority"])
    check("imports.manifest_intake_binding",members[PREFIX+"evidence/imports/intake.json"]["sha256"]==run["intake_sha256"])
    check("imports.accepted_generic_pair_restore_only",manifest["pair_extension_authority"]["root_acceptance_commit"]=="c05c9a2afab3c2f199f21abbe0805d3099344787"
          and manifest["pair_extension_authority"]["restore_only"] is True and manifest["pair_extension_authority"]["accepted_input_count_after"]==56)
    DERIVED["accepted56_provider_rows"]=provider_rows;DERIVED["accepted56_snapshot"]=snapshot
    runtime=load(a/"runtime_manifest.json")
    inv_sha=pins["runtime"]["inventory"]["sha256"]
    check("runtime.pinned_inventory",pin(raw(a/"runtime_manifest.json"))["sha256"]==inv_sha==
          "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9" and run["runtime"]==pins["runtime"])
    records={};counts={"file":0,"directory":0,"symlink":0}
    fields={"file":{"path","type","source","mode","bytes","sha256"},"directory":{"path","type","source","mode"},
            "symlink":{"path","type","source","source_target","target"}}
    for r in runtime["files"]:
        name,kind=r["path"],r["type"]
        check("runtime.record."+name,safe(name) and name.startswith("runtime/") and name not in records
              and kind in fields and set(r)==fields[kind] and isinstance(r["source"],str) and r["source"].startswith("/")
              and (kind=="symlink" or r["mode"] in (420,493)))
        if kind=="file":
            check("runtime.file_identity."+name,type(r["bytes"]) is int and r["bytes"]>=0 and re.fullmatch("[0-9a-f]{64}",r["sha256"]) is not None)
        records[name]=r;counts[kind]+=1
    check("runtime.full_inventory_census",len(records)==5145 and counts=={"file":4672,"directory":461,"symlink":12})
    record_sha=hashlib.sha256(canonical(records)).hexdigest()
    check("runtime.independent_records_hash",record_sha=="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229")
    check("runtime.exact_compiler_checker",records["runtime/toolchain/bin/lean"]["sha256"]==pins["runtime"]["compiler_sha256"]
          and records["runtime/checker/.lake/build/bin/lean4checker"]["sha256"]==pins["runtime"]["checker_binary_sha256"]
          and runtime["lean_sha256"]==pins["runtime"]["compiler_sha256"] and runtime["checker_sha256"]==pins["runtime"]["checker_binary_sha256"]
          and runtime["checker_commit"]==pins["runtime"]["checker_source_commit"])
    runtime_guard("runtime.before",run["runtime_inventory_before_native"],inv_sha,record_sha)
    rootdir="/home/runner/work/_temp/r64-fourteen-three-fifteenth-seventeenth-native"
    compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    flags=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
    order=[(MODULES[0],"compile"),(MODULES[0],"official_replay"),(MODULES[0],"imported_audit"),(MODULES[1],"compile")]
    check("native.actual_order",[(s["module"],s["stage"]) for s in run["stages"]]==order)
    objpin=identity("native.whole_first_object",files[PREFIX+"objects/"+object_rel[0]],
                    {"bytes":4708448,"sha256":OBJECT_SHA,"git_blob_sha1":OBJECT_GIT})
    cumulative={object_rel[0]:OBJECT_SHA};stage_rows=[]
    times=[20.320080937,9.74376465200001,1.4223403610000105,30.796466412]
    for i,s in enumerate(run["stages"]):
        module,stage=order[i];label=module.split(".")[-1];rel=module.replace(".","/")
        cmd=([checker,module] if stage=="official_replay" else [compiler,*flags,"Audits/"+label+".lean"] if stage=="imported_audit"
             else [compiler,*flags,"-o",rootdir+"/objects/"+rel+".olean",rel+".lean"])
        check("native.exact_stage."+str(i),s["command"]==cmd and s["cwd"]==rootdir+"/lean" and s["seconds"]==times[i]
              and s["returncode"]==(1 if i==3 else 0) and s["status"]==("failed" if i==3 else "passed")
              and not s.get("timeout",False) and "launch_error" not in s)
        path=PREFIX+"evidence/"+label+"."+stage+".log";data=files[path]
        check("native.stage_log."+str(i),s["log"]==path.split("/")[-1] and pin(data)["sha256"]==s["log_sha256"])
        if i in (0,2):
            m=re.fullmatch(r"'"+re.escape(endpoints[0]["endpoint"])+r"' depends on axioms:\s*\[(.*?)\]\s*",data.decode(),re.DOTALL)
            check("native.full_axioms."+str(i),m is not None and [x.strip() for x in m.group(1).split(",")]==AXIOMS
                  and b"sorryAx" not in data and len(data)==225)
        elif i==1:check("native.empty_replay_log",data==b"")
        else:
            identity("native.complete_failed_compile_log",data,{"bytes":17560,"sha256":"74db00ceba10bc40197573ae2dff05ea8206dcfc0018467013ad807bf83768d4","git_blob_sha1":"492ed0988c1b1f82d460d12be7411d92dc5114a9"})
            check("native.failure_diagnostic_retained",b"error:" in data)
        pc=s["postcheck"]
        check("native.cumulative_boundary."+str(i),pc["status"]=="passed" and pc["accepted_import_count"]==pc["actual_link_count"]==56
              and pc["new_object_hashes"]==cumulative and pc["failures"]==[] and pc["restored_objects"]=={"status":"passed","count":56}
              and pc["mode_failures"]==[])
        runtime_guard("runtime.stage."+str(i),pc["runtime"],inv_sha,record_sha)
        stage_rows.append({"index":i,**s,"whole_log":pin(data)})
    check("native.exact_successful_target",run["targets"]==[{"module":MODULES[0],"status":"passed",
          "source_sha256":pins["targets"][0]["source_sha256"],"audit_sha256":pins["targets"][0]["audit_sha256"],
          "object_sha256":OBJECT_SHA,"trace_sha256":None,"canonical_replay_key":None,
          "endpoint_axioms":{endpoints[0]["endpoint"]:AXIOMS}}])
    check("native.failed_aggregate_preserved",run["failure"]=="Actual stage failure: "+LABELS[1]+".compile"
          and run["failure_import_modes"]=={"status":"passed"}
          and run["failure_postcheck"]=={"status":"passed","accepted_import_count":56,"actual_link_count":56,"new_object_hashes":cumulative,"failures":[]})
    runtime_guard("runtime.failure",run["failure_runtime_postcheck"],inv_sha,record_sha)
    check("native.latest_postcheck",run["latest_postcheck"]==run["stages"][-1]["postcheck"])
    check("native.exact_project_path",run["lean_path"]==rootdir+"/objects" and run["project_lean_roots"]==[rootdir+"/objects"])
    history=load(custody/"history/DECODER_FAILURE_AND_CORRECTION.json")
    check("history.root_decode_failure_preserved",b"decodeB64" in raw(custody/"history/INITIAL_PROJECTION_DECODER.js")
          and "Maximum call stack size exceeded" in json.dumps(history) and "RegExp" in json.dumps(history))
    DERIVED["native"]={"aggregate":"failed","stages":stage_rows,"successful_targets":run["targets"],
        "first_object":objpin,"failure":run["failure"],"second_target":{"module":MODULES[1],"compile":"failed",
        "object":None,"official_replay":"not_attempted","imported_audit":"not_attempted","trace":None,"canonical_replay_key":None},
        "accepted_inputs":56,"runtime_declared":5145,"runtime_actual":5151,"runtime_records_sha256":record_sha,
        "old_source_compilations":0,"old_replays":0,"version_probes":0,"canonical_activation":False}
    DERIVED["evidence_limits"]={"complete_original_log_and_12_projection_members":True,"full_archive_acquired_or_inflated":False,
        "unprojected_export_member_bodies_freshly_read":False,"accepted56_object_bodies_freshly_read_in_this_review":False,
        "runtime_binaries_freshly_read_in_this_review":False,"original_guard_receipts_reconciled_to_whole_pinned_inventory":True,
        "original_zip_mode_field_is_permission_bits":True,"native_acceptance_issued_by_reviewer":False,"root_acceptance_pending":True,
        "first_complete_success_recommended_only":MODULES[0],"failed_second_and_failed_aggregate_preserved":True,
        "original_log_requests_by_reviewer":0,"artifact_requests_by_reviewer":0,"native_or_project_execution_by_reviewer":0,"ref_changes_by_reviewer":0}

def main():
    if len(sys.argv)!=4:raise SystemExit("usage: VERIFY_ORIGINAL56.py CONTEXT_DIRECTORY CUSTODY_DIRECTORY OUTPUT_DIRECTORY")
    out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True);error=None
    try:verify(sys.argv[1],sys.argv[2])
    except Exception as exc:
        error={"type":type(exc).__name__,"message":str(exc)}
        check("verifier.input_or_selector_exception",False,error)
    failed=[r for r in CHECKS if not r["passed"]]
    report={"schema":1,"status":"PASS_ORIGINAL56_FIRST_ENDPOINT_DATA_REVIEW_FAILED_AGGREGATE_PRESERVED" if not failed else "FAILED_DATA_REVIEW",
        "check_count":len(CHECKS),"failed":len(failed),"execution":"Standalone pure Python DATA; no network/project/native/ref operations.",
        "original_head":HEAD,"original_run":RUN,"original_job":JOB,"custody_commit":CUSTODY,"checks":CHECKS}
    for name,data in [("INDEPENDENT_DATA_REPORT.json",report),("INDEPENDENT_DERIVED_EVIDENCE.json",DERIVED),("WHOLE_INPUT_READS.json",READS)]:
        (out/name).write_bytes(dump(data))
    print(json.dumps({"status":report["status"],"checks":len(CHECKS),"failed":len(failed),"failures":failed[:20],"report":pin(dump(report)),"error":error},ensure_ascii=False))
    return 1 if failed else 0
if __name__=="__main__":raise SystemExit(main())
