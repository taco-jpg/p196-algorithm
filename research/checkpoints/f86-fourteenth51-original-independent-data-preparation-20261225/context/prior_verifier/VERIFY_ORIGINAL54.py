#!/usr/bin/env python3
"""Standalone complete saved-archive DATA verifier; no network or project execution.
Hash/tree/telescope/runtime-record helpers are reused from the prior disclosed
original56 DATA verifier. All original54 selectors and semantic checks are current.
"""
import base64, binascii, collections, copy, gzip, hashlib, json, re, stat, sys, zipfile
from pathlib import Path, PurePosixPath
HEAD="2f99f2d5389a26610820f7a2e81eee37399c4bb8"
RUN,JOB,ARTIFACT,WORKFLOW=52040519477,160907910093,17948104195,469796654
CUSTODY="aad1c7e0ab3ca841381f715a79fca25493834c59"
DISABLED="d57b432b05a1a36a44bc1333c91a1ef74d0378ae"
ROOT="research/checkpoints/f86-fourteen-first-departure-output-qualification-native-20261225"
CROOT="research/checkpoints/f86-fourteen-first-departure-output-qualification-original-intake-20261225"
BOOT="r64-fourteen-first-departure-output-qualification-bootstrap/"
PREFIX="r64-fourteen-first-departure-output-qualification-native/"
EXPORT="r64-fourteen-first-departure-output-qualification-native-export-manifest.json"
BOOTLOG="r64-fourteen-first-departure-output-qualification-bootstrap.log"
STEM="r64-fourteen-first-departure-output-qualification"
LABELS=["OuterElevenTenEightSeventeenFourteenNineFirstDeparture","OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion"]
MODULES=["P196.Actual196NongrowthAdjacency."+x for x in LABELS]
SCOPE={"accepted_inputs":54,"new_modules":2,"new_endpoints":2,"native_stages":6}
LIMITS={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
AXIOMS=["propext","Classical.choice","Quot.sound"]
OUTER_NAME="P196_Root64_Departure54_Output_Original_52040519477.zip"
OUTER_PIN={"bytes":45113958,"sha256":"c35dbc70a7366db75ac5065ec61e14b9d809223ec811e895a337eea84aa08538","git_blob_sha1":"12f63c472392ca4f597307b61686b8079fa93288"}
INNER_PIN={"bytes":46293272,"sha256":"5098e6ba7bdefc4b7944d282ec4bb70591da91fe90d0ea6be274bb90de28585b","git_blob_sha1":"376d55d1ab248d52bff8280bc5a07a8e787208e8"}
OBJECT_PIN={"bytes":5165536,"sha256":"2676600bc89c78440590a962b9ab855407eedad2f1fc5c8488745224f304f632","git_blob_sha1":"414c9aeb342cbba8927d0611d55b7f4a24be0975"}
PINS_SHA="6a2bb03bb09213e7837ba47128aef0373a24be0e904a6b5226e443443b378119"
CONTROL_SHA="bdafa9b6a029e3c4aa857f9fdb9b1bf81423c4b2e8c854736a41b67b89de6c3a"
WORKFLOW_SHA="205074974de210f2d0dd8e9504dd57c9d84f0545ec968fc6074cddb88bb95c05"
CHECKS,IDS,DERIVED,READS=[],set(),{},[]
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
            and all("TRANSFER_PRIVATE" not in p.upper() for p in n.split("/")))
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

def stream_pin(stream, size, limit):
    h=hashlib.sha256(); g=hashlib.sha1(b"blob "+str(size).encode()+b"\0")
    crc,total=0,0
    while True:
        block=stream.read(min(1048576,limit-total+1))
        if not block:break
        total+=len(block)
        if total>limit:raise ValueError("Bounded stream exceeded")
        h.update(block);g.update(block);crc=binascii.crc32(block,crc)
    return {"bytes":total,"sha256":h.hexdigest(),"git_blob_sha1":g.hexdigest(),"crc32":format(crc&0xffffffff,"08x")}

def file_pin(path,expected):
    path=Path(path)
    if path.is_symlink() or not path.is_file() or "TRANSFER_PRIVATE" in path.name.upper():
        raise ValueError("Unsafe original file")
    with path.open("rb") as f:actual=stream_pin(f,path.stat().st_size,67108864)
    check("original.carrier."+path.name,all(actual[k]==v for k,v in expected.items()),actual)
    READS.append({"source":"complete_original_carrier","path":path.name,**actual})
    return actual

def inventory(z,label,member_limit,total_limit):
    infos=z.infolist();rows={};total=0
    check(label+".bounded_census",0<len(infos)<=4096)
    for i in infos:
        name=i.filename;mode=i.external_attr>>16
        check(label+".safe_member."+name,safe(name) and name==i.orig_filename and name not in rows
              and not i.is_dir() and not(i.external_attr&0x10) and stat.S_IFMT(mode)==stat.S_IFREG
              and not(i.flag_bits&1) and i.compress_type in (0,8)
              and 0<=i.file_size<=member_limit and 0<=i.compress_size<=67108864
              and i.header_offset>=0)
        total+=i.file_size
        if total>total_limit:raise ValueError("Expanded archive exceeded")
        with z.open(i,"r") as stream:x=stream_pin(stream,i.file_size,member_limit)
        check(label+".whole_crc."+name,x["bytes"]==i.file_size and int(x["crc32"],16)==i.CRC)
        rows[name]={"path":name,**x,"compressed_bytes":i.compress_size,
            "compression":i.compress_type,"original_zip_mode":mode,
            "original_permission_mode":stat.S_IMODE(mode),"flags":i.flag_bits,"header_offset":i.header_offset}
    check(label+".expanded_bound",total<=total_limit)
    return rows,total

def pointer(value,path):
    if not path.startswith("/"):raise ValueError("JSON pointer is not absolute")
    for name in path[1:].split("/"):
        name=name.replace("~1","/").replace("~0","~")
        value=value[int(name)] if isinstance(value,list) else value[name]
    return value

def verify(context,original):
    context,original=Path(context),Path(original);git=context/"git"
    for kind in ("active","custody"):
        commit=load(git/(kind+"_commit.json"));names=[kind+"_"+s for s in ("root","research","checkpoints","packet")]
        trees=[load(git/(name+".json")) for name in names]
        for name,t in zip(names,trees):check_tree(name,t,name.endswith("_packet"))
        target=HEAD if kind=="active" else CUSTODY
        parent="08afe0d39aa3fbbeaa862a15bd5b259aeaed1eb2" if kind=="active" else "cbc9063f1affc96dc4d350d4a04fca80fb5b54c7"
        check(kind+".raw_commit",commit["sha"]==target and [r["sha"] for r in commit["parents"]]==[parent]
              and commit["tree"]["sha"]==trees[0]["sha"])
        for index,part in enumerate(("research","checkpoints",(ROOT if kind=="active" else CROOT).split("/")[-1])):
            check(kind+".path_spine."+part,next(r for r in trees[index]["tree"] if r["path"]==part)["sha"]==trees[index+1]["sha"])
    at,ct=load(git/"active_packet.json"),load(git/"custody_packet.json")
    ar={r["path"]:r for r in at["tree"] if r["type"]=="blob"}
    cr={r["path"]:r for r in ct["tree"] if r["type"]=="blob"}
    check("active.packet_census",len(ar)==2975 and len(at["tree"])==3594 and at["sha"]=="3ef5da8bf1619cd6329ec3fc0b2bb31318595101")
    check("custody.packet_census",len(cr)==32 and len(ct["tree"])==44 and ct["sha"]=="b721de7b1bc0e5c4b454dc3dd6e1b3e74cdc8829")
    fresh_meta={"ACTUAL_RUN_METADATA.json","ACTUAL_JOB_METADATA.json","ACTUAL_ARTIFACT_METADATA.json",
                "ORIGINAL_LOG_REQUEST_RESERVATION.json","ORIGINAL_ARTIFACT_REQUEST_RESERVATION.json"}
    for name,row in sorted(cr.items()):
        path=(context/"saved_metadata"/name) if name in fresh_meta else original/name
        data=raw(path);x=bind_git("custody.complete."+name,data,row)
        READS.append({"source":"saved_git_custody","path":name,**x,"mode":row["mode"]})
    delta=load(git/"custody_compare.json")
    additions=[r for r in delta["files"] if r["status"]=="added"]
    modified=[r for r in delta["files"] if r["status"]=="modified"]
    expected=set(cr)-fresh_meta
    check("custody.exact27_changed_paths",delta["status"]=="ahead" and delta["ahead_by"]==delta["total_commits"]==1
          and delta["behind_by"]==0 and len(delta["files"])==27 and len(additions)==26 and len(modified)==1
          and {r.get("filename",r.get("path"))[len(CROOT)+1:] for r in delta["files"]}==expected
          and modified[0].get("filename",modified[0].get("path"))==CROOT+"/ORIGINAL_REQUEST_SLOTS.json")
    outerpin=file_pin(original/OUTER_NAME,OUTER_PIN)
    innerpin=file_pin(original/"ORIGINAL_INNER_EVIDENCE.zip",INNER_PIN)
    with zipfile.ZipFile(original/OUTER_NAME) as outer:
        outerrows,ototal=inventory(outer,"outer",67108864,67108864)
    outermember=STEM+"-native-evidence.zip"
    check("outer.exact_sole_inner_member",set(outerrows)=={outermember} and ototal==INNER_PIN["bytes"]
          and all(outerrows[outermember][k]==v for k,v in INNER_PIN.items()))
    z=zipfile.ZipFile(original/"ORIGINAL_INNER_EVIDENCE.zip")
    rows,total=inventory(z,"inner",33554432,268435456)
    check("inner.exact_census",len(rows)==3095 and total==248218650)
    check("inner.exact_modes",dict(collections.Counter(r["original_zip_mode"] for r in rows.values()))=={33188:2992,33060:102,33152:1})
    DERIVED["complete_archive_members"]=list(rows.values())
    DERIVED["carriers"]={"outer":outerpin,"inner":innerpin,"outer_members":list(outerrows.values()),
        "inner_member_count":len(rows),"expanded_bytes":total,"whole_inflate_crc_sha_git_verified":True}
    def member(name):
        if name not in rows or not safe(name):raise ValueError("Missing safe member: "+name)
        return z.read(name)
    def boot(name):return member(BOOT+name)
    pins_raw,control_raw=boot("gate_pins.json"),boot("INDEPENDENT_CONTROL_REVIEW.json")
    pins,control=parse(pins_raw),parse(control_raw)
    check("active.pins_identity",pin(pins_raw)["sha256"]==PINS_SHA)
    check("active.genuine_control_identity",pin(control_raw)["sha256"]==CONTROL_SHA)
    check("active.enabled_scope",pins["enabled"] is True and pins["activation_blockers"]==[]
          and pins["new_scope"]==SCOPE and pins["limits"]==LIMITS and pins["native_task_fence"]==1)
    check("active.exact_descriptor",pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":CONTROL_SHA})
    check("active.genuine_controls",control["schema"]==1 and control["status"]=="PASS_FOURTEEN_FIRST_DEPARTURE_OUTPUT_QUALIFICATION54_SOURCE_CONTROL_REVIEW_INACTIVE"
          and control["candidate"]["commit"]==DISABLED and control["candidate"]["enabled"] is False
          and control["approved_scope"]==SCOPE and control["approved_limits"]==LIMITS
          and control["genuine_independent_current_control_review"] is True and control["native_acceptance"] is None
          and control["current_activation_performed"] is False and control["reviewer"]=="Uniform" and control["current_control_author"]=="Audit")
    claim=parse(boot("ACTUAL_NATIVE_CLAIM.json"))["task"]
    check("active.exact_claim_snapshot",claim==control["claim_snapshot"] and claim=={
        "taskId":"p196-r64-first-departure-output-qualification-native-54-2-2","agentNumber":64,"owner":"bowen","fence":1,
        "expiresAt":1798334592618,"status":"active","resultEventId":None,"updatedAt":1798333692618})
    disabled=load(context/"authority/disabled/gate_pins.json");expected_pins=copy.deepcopy(disabled)
    expected_pins["enabled"]=True;expected_pins["activation_blockers"]=[]
    expected_pins["control_review"]["sha256"]=CONTROL_SHA;expected_pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]=CONTROL_SHA
    check("active.only_reviewed_finalization",pins==expected_pins and disabled["enabled"] is False)
    dt=load(git/"disabled_packet.json");check_tree("disabled.packet",dt,True)
    dr={r["path"]:r for r in dt["tree"] if r["type"]=="blob"}
    bind_git("disabled.actual_pins",raw(context/"authority/disabled/gate_pins.json"),dr["gate_pins.json"])
    check("active.same_paths_as_disabled",set(ar)==set(dr))
    changed=[]
    for name,r in sorted(ar.items()):
        same=all(r[k]==dr[name][k] for k in ("sha","mode","size","type"))
        if not same:changed.append(name)
        check("active.finalization_row."+name,same or name in ("gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"))
    check("active.only_two_packet_changes",changed==["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"])
    check("active.complete_pin_map",len(pins["files"])==2974 and set(pins["files"])==set(ar)-{"gate_pins.json"})
    approved={k:v for k,v in pins["files"].items() if k!="INDEPENDENT_CONTROL_REVIEW.json"}
    check("active.genuine_immutable_map",control["approved_immutable_input_sha256"]==approved and len(approved)==2973)
    workflow=raw(context/"authority/ACTIVE_WORKFLOW.yml")
    check("active.exact_workflow",workflow==boot("WORKFLOW.yml") and pin(workflow)["sha256"]==WORKFLOW_SHA==control["approved_workflow_sha256"])
    check("active.route",pins["proposed_branch"]=="research/f86-fourteen-first-departure-output-qualification-native-20261225"
          and pins["proposed_workflow"]==".github/workflows/research-f86-fourteen-first-departure-output-qualification-native-20261225.yml")
    check("active.seven_code_bodies",len(control["approved_code_sha256"])==7)
    for name,sha in sorted(control["approved_code_sha256"].items()):
        check("active.code_hash."+name,pin(boot(name))["sha256"]==pins["files"][name]==sha)
    code=boot("run_gate.py").decode();native=code[code.index("        def stage("):code.index('        need(len(record["targets"])')].encode()
    identity("active.native3921",native,{"bytes":3921,"sha256":"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4","git_blob_sha1":"d360d103c9ef569e6400ca7ed617f8c46566187d"})
    export=parse(member(EXPORT));members=export["members"];omitted=export["omitted_regular_files"]
    check("export.full_member_set",export["schema"]=="p196-r64-fourteen-first-departure-output-qualification-evidence-export-v1"
          and export["job_status"]=="failure" and len(members)==3094 and set(members)==set(rows)-{EXPORT}
          and all(export[k] is False for k in ("old_import_roots_exported","provider_cache_exported","runtime_binary_archive_exported")))
    for name,m in sorted(members.items()):
        check("export.whole_member."+name,set(m)=={"bytes","sha256"} and {k:rows[name][k] for k in m}==m)
    omitted_rel={r["path"][len(BOOT):] for r in omitted}
    check("export.exact_four_omissions",len(omitted)==len(omitted_rel)==4 and all(r["path"].startswith(BOOT)
          and r["reason"]=="not_the_new_object" and r["path"] not in rows for r in omitted))
    bootset={name[len(BOOT):] for name in rows if name.startswith(BOOT)}
    check("export.exact_bootstrap_set",bootset==set(ar)-omitted_rel and len(bootset)==2971)
    for name,r in sorted(ar.items()):
        if name in omitted_rel:
            check("bootstrap.omitted_pin."+name,name.endswith(".olean") and name in pins["files"] and r["mode"]=="100644" and r["size"]>0)
        else:
            x=rows[BOOT+name];sha=PINS_SHA if name=="gate_pins.json" else pins["files"][name]
            check("bootstrap.full_git_and_pin."+name,r["type"]=="blob" and r["mode"]=="100644" and x["bytes"]==r["size"]
                  and x["git_blob_sha1"]==r["sha"] and x["sha256"]==sha and x["original_permission_mode"]==420)
    check("bootstrap.preflight",parse(member(BOOTLOG))=={"status":"preflight_passed","scope":SCOPE,"native_processes_started":0})
    DERIVED["bootstrap"]={"actual_git_files":2975,"operative_pins":2974,"exported_bootstrap_bodies":2971,
        "present_pins":2970,"omitted_pins":4,"omitted":omitted,"all_present_complete_sha_git_verified":True}
    for name in sorted(cr):
        if name.startswith("selected_originals/"):
            m=name[len("selected_originals/"):]
            data=raw(original/name)
            check("custody.original_member_join."+m,m in rows and pin(data)=={k:rows[m][k] for k in ("bytes","sha256","git_blob_sha1","crc32")})
    rm=load(context/"saved_metadata/ACTUAL_RUN_METADATA.json")
    jm0=load(context/"saved_metadata/ACTUAL_JOB_METADATA.json")
    am0=load(context/"saved_metadata/ACTUAL_ARTIFACT_METADATA.json")
    check("metadata.exact_run",rm["id"]==RUN and rm["head_sha"]==HEAD and rm["head_branch"]==pins["proposed_branch"]
          and rm["path"]==pins["proposed_workflow"] and rm["run_attempt"]==1 and rm["workflow_id"]==WORKFLOW
          and rm["event"]=="push" and rm["status"]=="completed" and rm["conclusion"]=="failure")
    check("metadata.exact_wrappers",set(jm0)=={"jobs"} and len(jm0["jobs"])==1 and set(am0)=={"artifacts"} and len(am0["artifacts"])==1)
    jm,am=jm0["jobs"][0],am0["artifacts"][0]
    check("metadata.exact_job",jm["id"]==JOB and jm["run_id"]==RUN and jm["name"]=="verify"
          and jm["status"]=="completed" and jm["conclusion"]=="failure" and jm["logs_url"] is None
          and len(jm["steps"])==9 and all(x["status"]=="completed" for x in jm["steps"]))
    check("metadata.only_native_step_failed",[(x["number"],x["name"],x["conclusion"]) for x in jm["steps"] if x["conclusion"]!="success"]==[
        (5,"Verify FirstDeparture then ZeroExclusion: two new modules and two complete endpoints","failure")])
    check("metadata.exact_artifact",am["id"]==ARTIFACT and am["name"]=="f86-fourteen-first-departure-output-qualification-52040519477-1"
          and am["size_in_bytes"]==OUTER_PIN["bytes"] and am["digest"]=="sha256:"+OUTER_PIN["sha256"]
          and am["workflow_run"]["id"]==RUN and am["workflow_run"]["head_sha"]==HEAD and am["expired"] is False)
    slots=load(original/"ORIGINAL_REQUEST_SLOTS.json")
    lr=load(context/"saved_metadata/ORIGINAL_LOG_REQUEST_RESERVATION.json")
    artres=load(context/"saved_metadata/ORIGINAL_ARTIFACT_REQUEST_RESERVATION.json")
    for label,v in [("closed",slots),("log_reservation",lr),("artifact_reservation",artres)]:
        check("metadata.slot_identity."+label,v["actual_head"]==HEAD and v["actual_run"]==RUN and v["actual_job"]==JOB
              and v["attempt"]==1 and v["workflow_id"]==WORKFLOW and v["owner"]==64 and v["P196"]=="UNDECIDED")
    check("metadata.closed_original_slots",slots["LOG"]["attempts"]==slots["ART"]["attempts"]==1
          and slots["LOG"]["status"]=="CLOSED_NONSTRING_TOOL_RESPONSE_NO_LOG_BODY_RETAINED"
          and slots["ART"]["status"]=="COMPLETE_CLOSED_WHOLE_OUTER_INNER_AND3095_MEMBERS_VERIFIED"
          and slots["ART"]["artifact_id"]==ARTIFACT and slots["ART"]["outer"]==OUTER_PIN and slots["ART"]["inner"]==INNER_PIN)
    check("metadata.no_current_original_job_log_body",not any("ORIGINAL_JOB_LOG" in name or "ROOT_ORIGINAL_JOB_LOG" in name for name in cr))
    DERIVED["original_identity"]={"head":HEAD,"run_id":RUN,"job_id":JOB,"attempt":1,"workflow_id":WORKFLOW,
        "artifact_id":ARTIFACT,"LOG":slots["LOG"],"ART":slots["ART"],"aggregate_conclusion":"failure"}
    endpoints=parse(boot("ENDPOINTS.json"))["endpoints"];full_types=[]
    check("sources.exact_target_order",[t["module"] for t in pins["targets"]]==[e["module"] for e in endpoints]==MODULES)
    for i,(target,ep) in enumerate(zip(pins["targets"],endpoints)):
        module,label=MODULES[i],LABELS[i];auth=pins["source_authorities"][module]
        contract=parse(boot(auth["contract_file"]));review_raw=boot(auth["file"]);review=parse(review_raw)
        source=member(PREFIX+"lean/"+module.replace(".","/")+".lean")
        audit=member(PREFIX+"lean/Audits/"+label+".lean")
        identity("sources.genuine_review."+label,review_raw,auth)
        identity("sources.genuine_bindings."+label,boot(auth["bindings_file"]),{
            "bytes":auth["bindings_bytes"],"sha256":auth["bindings_sha256"],"git_blob_sha1":auth["bindings_git_blob_sha1"]})
        identity("sources.original_source."+label,source,review["source"])
        identity("sources.original_literal_audit."+label,audit,review["audit"])
        check("sources.actual_bootstrap_bytes."+label,source==boot(target["source_file"]) and audit==boot(target["audit_file"])
              and pin(source)["sha256"]==target["source_sha256"]==ep["source_sha256"] and len(source)==target["source_bytes"]
              and pin(audit)["sha256"]==target["audit_sha256"]==ep["audit_sha256"] and len(audit)==target["audit_bytes"])
        check("sources.genuine_schema."+label,review["schema"]==1 and review["status"]=="PASS_UNCOMPILED"
              and review["candidate"]["commit"]==auth["candidate_commit"] and review["module"]==module
              and review["endpoint"]==ep["endpoint"] and review["exact_source_scope"]=={"new_modules":1,"endpoints":1}
              and review["native_acceptance"] is None and review["control_approval"] is None)
        telescope=review["public_telescope"]
        check("sources.exact_complete_types."+label,ep==contract and telescope==ep["public_telescope"]
              and review["complete_source_type"]==review["full_type"]==ep["literal_type"]
              and review["complete_literal_audit_type"]==review["full_literal_type"]==ep["audit_literal_type"])
        s,au=source.decode(),audit.decode()
        check("sources.exact_declaration."+label,ep["full_declaration"]=="theorem "+ep["endpoint"].split(".")[-1]+ep["literal_type"]
              and (ep["full_declaration"]+" := by") in s)
        check("sources.complete_literal_audit_applied."+label,("\nexample"+ep["audit_literal_type"]+" :=") in au
              and "#print axioms "+ep["endpoint"] in au and au.count(ep["audit_literal_type"])==1
              and "t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree" in au)
        check("sources.type_identities."+label,ep["literal_type"].startswith("\n") and ep["audit_literal_type"].startswith("\n")
              and pin(ep["literal_type"].encode())["sha256"]==ep["literal_type_sha256"]
              and pin(ep["audit_literal_type"].encode())["sha256"]==ep["audit_literal_type_sha256"])
        names=binders(telescope)
        check("sources.exact_telescope_delimiter."+label,
              telescope.endswith(" :") if i==0 else telescope.endswith(" :\n"))
        five=("\n" if i==0 else "")+"    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →"
        check("sources.original17_14_five."+label,names==["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]
              and sum(n.startswith("h") for n in names)==14 and ep["original_binders"]==review["original_binders"]==17
              and ep["original_premises"]==review["original_premises"]==14
              and ep["conclusion_implications"]==review["conclusion_implications"]==5
              and ep["additional_public_premises"]==review["new_public_premises"]==0
              and ep["literal_type"].startswith(telescope+five) and ep["audit_literal_type"].startswith(telescope+five))
        check("sources.exact_imports."+label,re.findall(r"^import\s+(\S+)\s*$",s,re.MULTILINE)==target["source_imports"]
              and re.findall(r"^import\s+(\S+)\s*$",au,re.MULTILINE)==target["audit_imports"]==[module])
        check("sources.original_strict_options."+label,re.findall(r"^set_option.*$",s,re.MULTILINE)==[
            "set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])
        ra=parse(boot(auth["root_authentication_file"]))
        check("sources.root_authentication."+label,ra["schema"]==1 and ra["status"]==auth["root_authentication_status"]
              and ra["review_commit"]==auth["review_commit"] and ra["source"]["sha256"]==target["source_sha256"]
              and ra["audit"]["sha256"]==target["audit_sha256"] and ra["native_acceptance"] is False)
        full_types.append({"module":module,"endpoint":ep["endpoint"],"source":pin(source),"audit":pin(audit),
            "source_review_commit":auth["review_commit"],"source_candidate":auth["candidate_commit"],
            "complete_source_type":ep["literal_type"],"complete_literal_audit_type":ep["audit_literal_type"],
            "public_telescope":telescope,"original_binders":17,"original_premises":14,"conclusion_implications":5,
            "new_public_premises":0,"native_result":"PASSED_THREE_STAGES" if i==0 else "FAILED_COMPILE_ONLY"})
    DERIVED["complete_public_types"]=full_types
    run=parse(member(PREFIX+"evidence/run.json"));manifest=parse(boot("accepted_imports.json"));inputs=manifest["imports"]
    check("native.actual_scope",run["schema"]=="p196-r64-fourteen-first-departure-output-qualification-native-v1-receipt"
          and run["source_commit"]==HEAD and run["pins_sha256"]==PINS_SHA and run["scope"]==SCOPE
          and run["status"]=="failed" and run["native_processes_started"]==run["native_launch_attempts"]==4
          and len(run["stages"])==4 and len(run["targets"])==1)
    check("native.old_execution_and_canonical_zero",all(run[k]==0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes"))
          and run["canonical_activation"] is False)
    check("native.original_unknown_fields_preserved",run["original_compiler_binary_sha256"] is None
          and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
    check("imports.complete54",manifest["enabled"] is True and len(inputs)==len({r["module"] for r in inputs})==54
          and manifest["records"]==manifest["pending_roots"]==manifest["pending_producers"]==manifest["context_conflicts"]==[]
          and manifest["old_source_compilations"]==manifest["old_replays"]==manifest["canonical_key_updates"]==0
          and pin(boot("accepted_imports.json"))["sha256"]==pins["closure"]["sha256"] and pins["closure"]["expected_import_count"]==54)
    check("imports.original_manifest_copy",member(PREFIX+"evidence/imports/accepted_imports.json")==boot("accepted_imports.json"))
    snapshot={r["module"].replace(".","/")+".olean":r["object"]["sha256"] for r in inputs}
    check("imports.full_original_snapshot",run["accepted_import_snapshot"]==snapshot and run["accepted_import_count"]==54)
    native_root="/home/runner/work/_temp/"+STEM+"-native";imports_root=native_root+"-imports/"
    check("imports.original54_links",run["accepted_import_links"]=={p:{"target":imports_root+p,"object_sha256":sha} for p,sha in snapshot.items()})
    intake_raw=member(PREFIX+"evidence/imports/intake.json");intake=parse(intake_raw)
    check("imports.original_intake",pin(intake_raw)["sha256"]==run["intake_sha256"] and intake["schema"]=="p196-r71-import-intake-v1"
          and intake["status"]=="passed" and intake["manifest_sha256"]==pins["closure"]["sha256"]
          and intake["records"]==intake["context_conflicts"]==[] and intake["native_commands_run"]==0
          and intake["object_snapshot"]==snapshot and len(intake["modules"])==54)
    graph={};provider_rows=[]
    for idx,(r,ir) in enumerate(zip(inputs,intake["modules"])):
        module=r["module"];rel=module.replace(".","/");name=PREFIX+"evidence/imports/"+rel+".lean"
        data=member(name);sp,op=r["source"],r["object"]
        identity("imports.full_source."+module,data,sp,("bytes","sha256"))
        actual_imports=re.findall(r"^import\s+(\S+)\s*$",data.decode(),re.MULTILINE);graph[module]=actual_imports
        check("imports.source_graph."+module,actual_imports==r["imports"] and module not in MODULES)
        check("imports.same_actual_provider_row."+module,ir=={"module":module,"imports":r["imports"],
            "source_path":native_root+"/evidence/imports/"+rel+".lean","source_sha256":sp["sha256"],"source_bytes":sp["bytes"],
            "object_path":imports_root+rel+".olean","object_sha256":op["sha256"],"object_bytes":op["bytes"],
            "original_acceptance":r["original_acceptance"],"source_provider":sp,"object_provider":op})
        for kind,provider in [("source",sp),("object",op)]:
            check("imports.provider_identity."+kind+"."+module,provider["kind"] in ("archive_member","repository_file")
                  and provider["bytes"]>0 and re.fullmatch(r"[0-9a-f]{64}",provider["sha256"]) is not None)
        provider_rows.append({"module":module,"imports":actual_imports,"source_provider":sp,"object_provider":op,
            "original_acceptance":r["original_acceptance"]})
    check("imports.acceptance_authority",run["original_acceptance_authority"]==manifest["authority"])
    for i,r in enumerate(intake["receipts"]):
        name=r["path"].removeprefix("/home/runner/work/_temp/")
        check("imports.receipt_pointer."+str(i),pointer(manifest,r["manifest_pointer"])==r["provider"]
              and name==PREFIX+"evidence/imports/original-receipts/"+r["sha256"]+".bin")
        identity("imports.full_original_receipt."+str(i),member(name),r,("bytes","sha256"))
        check("imports.receipt_provider_pin."+str(i),r["bytes"]==r["provider"]["bytes"] and r["sha256"]==r["provider"]["sha256"])
    check("imports.original_receipt_download_counts",len(intake["receipts"])==54 and len(intake["downloads"])==61)
    for i,r in enumerate(intake["downloads"]):
        check("imports.original_download_receipt."+str(i),r["bytes"]==r["provider"]["bytes"] and r["sha256"]==r["provider"]["sha256"])
    for t in pins["targets"]:
        data=member(PREFIX+"lean/"+t["module"].replace(".","/")+".lean")
        graph[t["module"]]=re.findall(r"^import\s+(\S+)\s*$",data.decode(),re.MULTILINE)
    closure=parse(boot("EXACT_SOURCE_CLOSURE.json"))
    check("imports.actual_complete_graph",graph==run["source_graph"]==closure["graph"] and len(graph)==56
          and sum(x in graph for ds in graph.values() for x in ds)==92 and sum(x=="Std" for ds in graph.values() for x in ds)==5)
    def cone(start):
        seen=set();active=set()
        def dfs(m):
            if m=="Std":return
            if m in active:raise ValueError("Cyclic source graph")
            if m in seen:return
            if m not in graph:raise ValueError("Missing project import")
            active.add(m)
            for dep in graph[m]:dfs(dep)
            active.remove(m);seen.add(m)
        dfs(start)
        return seen
    reachable=cone(MODULES[0]);context_nodes={r["module"] for r in inputs}|{MODULES[0]}
    def shape(nodes):return {"nodes":len(nodes),"project_edges":sum(x in nodes for m in nodes for x in graph[m]),
        "standard_edges":sum(x=="Std" for m in nodes for x in graph[m])}
    sibling="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport"
    check("closure.minimal_first_cone",shape(reachable)=={"nodes":54,"project_edges":90,"standard_edges":5}
          and len(reachable-{MODULES[0]})==53 and context_nodes-reachable=={sibling})
    check("closure.retained_context_distinct",shape(context_nodes)=={"nodes":55,"project_edges":91,"standard_edges":5})
    check("closure.independent_second_cone",MODULES[0] not in cone(MODULES[1]) and len(cone(MODULES[1]))==55)
    for r in omitted:
        p=r["path"];relative=p[len(BOOT):];matching=[x for x in inputs if p.endswith(x["module"].replace(".","/")+".olean")]
        check("closure.omitted_original_provider."+relative,len(matching)==1 and matching[0]["object"]["sha256"]==pins["files"][relative]
              and matching[0]["object"]["bytes"]==ar[relative]["size"])
    DERIVED["source_closures"]={"complete_original_two_target_graph":shape(set(graph)),"native_restored_input_count":54,
        "first_minimal_reachable_cone":{**shape(reachable),"accepted_inputs":53,"modules":sorted(reachable)},
        "retained_original54_plus_first":{**shape(context_nodes),"modules":sorted(context_nodes)},
        "unreachable_old_sibling_for_first":[sibling],"failed_second_minimal_cone":shape(cone(MODULES[1])),
        "first_not_required_by_second":True,"graph":graph}
    DERIVED["accepted54_provider_rows"]=provider_rows;DERIVED["accepted54_snapshot"]=snapshot
    runtime_raw=boot("runtime_manifest.json");runtime=parse(runtime_raw);inv_sha=pins["runtime"]["inventory"]["sha256"]
    check("runtime.pinned_complete_manifest",pin(runtime_raw)["sha256"]==inv_sha=="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
          and member("runtime-evidence/runtime_manifest.json")==runtime_raw and run["runtime"]==pins["runtime"])
    records={};counts={"file":0,"directory":0,"symlink":0}
    fields={"file":{"path","type","source","mode","bytes","sha256"},"directory":{"path","type","source","mode"},
            "symlink":{"path","type","source","source_target","target"}}
    for r in runtime["files"]:
        name,kind=r["path"],r["type"]
        check("runtime.record."+name,safe(name) and name.startswith("runtime/") and name not in records and kind in fields
              and set(r)==fields[kind] and isinstance(r["source"],str) and r["source"].startswith("/")
              and (kind=="symlink" or r["mode"] in (420,493)))
        if kind=="file":check("runtime.file_identity."+name,type(r["bytes"]) is int and r["bytes"]>=0 and re.fullmatch(r"[0-9a-f]{64}",r["sha256"]) is not None)
        records[name]=r;counts[kind]+=1
    check("runtime.original_census",len(records)==5145 and counts=={"file":4672,"directory":461,"symlink":12})
    record_sha=hashlib.sha256(canonical(records)).hexdigest()
    check("runtime.independent_records_hash",record_sha=="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229")
    check("runtime.compiler_checker_identity",records["runtime/toolchain/bin/lean"]["sha256"]==runtime["lean_sha256"]==pins["runtime"]["compiler_sha256"]
          and records["runtime/checker/.lake/build/bin/lean4checker"]["sha256"]==runtime["checker_sha256"]==pins["runtime"]["checker_binary_sha256"]
          and runtime["checker_commit"]==pins["runtime"]["checker_source_commit"])
    runtime_guard("runtime.original_before",run["runtime_inventory_before_native"],inv_sha,record_sha)
    hydration=parse(member(STEM+"-runtime-hydration.json"));runtime_export=parse(member("runtime-evidence/export_receipt.json"))
    runtime_outcomes=parse(member("runtime-evidence/job_outcomes.json"));runtime_status=parse(member(STEM+"-runtime-bootstrap-status.json"))
    check("runtime.exact_hydration",hydration["status"]=="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
          and hydration["artifact_id"]==pins["runtime"]["provider"]["artifact_id"]==17786433755
          and hydration["artifact_sha256"]==pins["runtime"]["provider"]["archive_sha256"]
          and hydration["bundle_sha256"]==pins["runtime"]["provider"]["original_tar_sha256"]==runtime_export["bundle_sha256"]
          and hydration["manifest_sha256"]==runtime_export["manifest_sha256"]==inv_sha
          and hydration["export_receipt_sha256"]==pin(member("runtime-evidence/export_receipt.json"))["sha256"]
          and hydration["records_verified"]==runtime_export["file_records"]==5145
          and hydration["regular_files_verified"]==runtime_export["regular_files"]==4672
          and hydration["source_workflow_outcomes"]==runtime_outcomes)
    check("runtime.no_export_acceptance_credit",all(hydration[k]==0 for k in ["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"])
          and all(runtime_export[k]==0 for k in ["p196_compilations","p196_replays","proof_acceptance_credit"])
          and hydration["source_workflow_catalogue_failure_preserved"] is True)
    check("runtime.original_bootstrap_status",runtime_status["status"]=="passed" and all(runtime_status[k]==0 for k in ["parent_exit","download_exit","hydration_exit","native_processes_started"]))
    object_rel=[m.replace(".","/")+".olean" for m in MODULES]
    objpath=PREFIX+"objects/"+object_rel[0];obj=identity("native.whole_first_object",member(objpath),OBJECT_PIN)
    check("native.original_object_mode",rows[objpath]["original_zip_mode"]==33188 and rows[objpath]["original_permission_mode"]==420)
    check("native.only_first_object",{p for p in rows if p.startswith(PREFIX+"objects/")}=={objpath}
          and set(export["allowed_new_objects"])=={PREFIX+"objects/"+p for p in object_rel})
    order=[(MODULES[0],"compile"),(MODULES[0],"official_replay"),(MODULES[0],"imported_audit"),(MODULES[1],"compile")]
    check("native.exact_order",[(s["module"],s["stage"]) for s in run["stages"]]==order)
    compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    flags=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
    times=[136.118677968,8.239120779999979,1.5232354400000077,64.87568666499999]
    cumulative={object_rel[0]:OBJECT_PIN["sha256"]};stages=[]
    for i,s in enumerate(run["stages"]):
        module,stage=order[i];label=module.split(".")[-1];rel=module.replace(".","/")
        cmd=([checker,module] if stage=="official_replay" else [compiler,*flags,"Audits/"+label+".lean"] if stage=="imported_audit"
             else [compiler,*flags,"-o",native_root+"/objects/"+rel+".olean",rel+".lean"])
        check("native.exact_command_status."+str(i),s["command"]==cmd and s["cwd"]==native_root+"/lean" and s["seconds"]==times[i]
              and s["returncode"]==(1 if i==3 else 0) and s["status"]==("failed" if i==3 else "passed")
              and not s.get("timeout",False) and "launch_error" not in s)
        path=PREFIX+"evidence/"+label+"."+stage+".log";data=member(path)
        check("native.exact_stage_log."+str(i),s["log"]==path.split("/")[-1] and pin(data)["sha256"]==s["log_sha256"]
              and rows[path]["original_zip_mode"]==33188)
        if i in (0,2):
            m=re.fullmatch(r"'"+re.escape(endpoints[0]["endpoint"])+r"' depends on axioms:\s*\[(.*?)\]\s*",data.decode(),re.DOTALL)
            check("native.full_axioms."+str(i),m is not None and [x.strip() for x in m.group(1).split(",")]==AXIOMS
                  and b"sorryAx" not in data and len(data)==219 and pin(data)["sha256"]=="2472792d86a17b0d5d3b15c87e8c74580b1cda31f0cfce0dc49727034e97719f")
        elif i==1:check("native.empty_same_object_replay",data==b"")
        else:
            identity("native.complete_failed_compile",data,{"bytes":2005,"sha256":"3dd03ec468bd0a85f8efbcd6a60dc1861d477d61a99f9aa8bb15fe735bb5fb7d"},("bytes","sha256"))
            check("native.failure_not_promoted",b".lean:270:13: error: application type mismatch" in data and b"  output q" in data
                  and b".lean:312:18: error: unknown identifier 'growth_identity'" in data and b"sorryAx" in data)
        pc=s["postcheck"]
        check("native.cumulative54_boundary."+str(i),pc["status"]=="passed" and pc["accepted_import_count"]==pc["actual_link_count"]==54
              and pc["new_object_hashes"]==cumulative and pc["failures"]==[]
              and pc["restored_objects"]=={"status":"passed","count":54} and pc["mode_failures"]==[])
        runtime_guard("runtime.after_stage."+str(i),pc["runtime"],inv_sha,record_sha)
        stages.append({"index":i,**s,"whole_log":pin(data)})
    check("native.single_complete_target",run["targets"]==[{"module":MODULES[0],"status":"passed",
          "source_sha256":pins["targets"][0]["source_sha256"],"audit_sha256":pins["targets"][0]["audit_sha256"],
          "object_sha256":OBJECT_PIN["sha256"],"trace_sha256":None,"canonical_replay_key":None,
          "endpoint_axioms":{endpoints[0]["endpoint"]:AXIOMS}}])
    check("native.failed_aggregate_boundary",run["failure"]=="Actual stage failure: "+LABELS[1]+".compile"
          and run["failure_postcheck"]=={"status":"passed","accepted_import_count":54,"actual_link_count":54,"new_object_hashes":cumulative,"failures":[]}
          and run["failure_import_modes"]=={"status":"passed"} and run["latest_postcheck"]==run["stages"][-1]["postcheck"])
    runtime_guard("runtime.failure_boundary",run["failure_runtime_postcheck"],inv_sha,record_sha)
    check("native.same_project_object_root",run["lean_path"]==native_root+"/objects" and run["project_lean_roots"]==[native_root+"/objects"])
    check("native.second_stages_absent",all(PREFIX+"evidence/"+LABELS[1]+"."+s+".log" not in rows for s in ("official_replay","imported_audit")))
    DERIVED["native"]={"aggregate":"failed","stages":stages,"successful_targets":run["targets"],
        "successful_first_object":{**obj,"original_zip_mode":33188,"original_permission_mode":420},
        "failed_second":{"module":MODULES[1],"compile":"failed","object":None,"official_replay":"not_attempted","imported_audit":"not_attempted","trace":None,"canonical_replay_key":None},
        "restored_input_count":54,"runtime_declared":5145,"runtime_actual":5151,"runtime_record_sha256":record_sha,
        "old_source_compilations":0,"old_replays":0,"version_probes":0,"canonical_activation":False}
    DERIVED["evidence_limits"]={"both_complete_original_archives_read":True,"all3095_inner_members_inflated_crc_sha_git_checked":True,
        "all54_accepted_source_bodies_and_provider_records_verified":True,"old_import_object_roots_exported":False,
        "all54_old_object_bodies_freshly_rehashed":False,"runtime_binaries_freshly_rehashed":False,
        "runtime_complete_manifest_and_original_initial_four_postcheck_failure_guards_verified":True,
        "raw_zip_modes_retained_separately_from_permission_bits":True,"original_job_log_unavailable_closed":True,
        "first_complete_endpoint_recommended_only":MODULES[0],"failed_second_and_aggregate_preserved":True,
        "root_native_acceptance_required":True,"native_acceptance_issued_by_reviewer":False,
        "provider_original_requests_by_reviewer":0,"native_project_controller_helper_model_execution_by_reviewer":0,"ref_actions_by_reviewer":0}
    z.close()

def main():
    if len(sys.argv)!=4:raise SystemExit("usage: VERIFY_ORIGINAL54.py CONTEXT_DIR ORIGINAL_DIR OUTPUT_DIR")
    out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True);error=None
    try:verify(sys.argv[1],sys.argv[2])
    except Exception as exc:
        error={"type":type(exc).__name__,"message":str(exc)}
        check("verifier.input_or_selector_exception",False,error)
    failures=[r for r in CHECKS if not r["passed"]]
    report={"schema":1,"status":"PASS_ORIGINAL54_FIRST_DEPARTURE_DATA_REVIEW_FAILED_AGGREGATE_PRESERVED" if not failures else "FAILED_DATA_REVIEW",
        "check_count":len(CHECKS),"failed":len(failures),"original_head":HEAD,"run_id":RUN,"job_id":JOB,"custody_commit":CUSTODY,
        "execution":"Standalone saved-DATA Python only; no project/controller/helper/native/model/network/ref execution.","checks":CHECKS}
    for name,data in [("INDEPENDENT_DATA_REPORT.json",report),("INDEPENDENT_DERIVED_EVIDENCE.json",DERIVED),("WHOLE_INPUT_READS.json",READS)]:
        (out/name).write_bytes(dump(data))
    print(json.dumps({"status":report["status"],"checks":len(CHECKS),"failed":len(failures),"failures":failures[:12],"report":pin(dump(report)),"error":error}))
    return bool(failures)
if __name__=="__main__":raise SystemExit(main())

