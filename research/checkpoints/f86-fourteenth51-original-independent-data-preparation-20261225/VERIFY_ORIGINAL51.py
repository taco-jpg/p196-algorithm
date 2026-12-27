#!/usr/bin/env python3
"""Independent Fourteenth51 saved-original DATA verifier. No network or project execution.
Generic helpers are copied exactly from c874ce96 / VERIFY_ORIGINAL54.py.
The current success-specific selectors, type joins and evidence conclusions are independent.
"""
import base64, binascii, collections, copy, gzip, hashlib, json, re, stat, struct, sys, zipfile
from pathlib import Path, PurePosixPath
HEAD="78602a7260efe05a601aa4c582a787e002592a2a"
RUN,JOB,ARTIFACT,WORKFLOW=52046390431,160926893612,17950238690,469829660
CUSTODY="220e09752364cc1d8f3cb6f97da0a7c815aa7b11"
DISABLED="9b4a8f095f144cafbe3d0d0f99a51451ed5b571f"
CONTROL_COMMIT="d0465fa934b69c688cc1ad94a56c81c96b4b5cff"
ROOT="research/checkpoints/f86-eight18-fourteenth-unused-parameters-native-20261225"
CROOT="research/checkpoints/f86-fourteenth-unused51-original-intake-20261225"
STEM="r64-eight18-fourteenth-equalities"
BOOT=STEM+"-bootstrap/"
PREFIX=STEM+"-native/"
EXPORT=STEM+"-native-export-manifest.json"
LABEL="OuterElevenTenEightEighteenFourteenthSupport"
MODULE="P196.Actual196NongrowthAdjacency."+LABEL
ENDPOINT=MODULE+".actual196_0001000_ten_eight_eighteen_fourteenth_support"
SCOPE={"accepted_inputs":51,"new_modules":1,"new_endpoints":1,"native_stages":3}
LIMITS={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
AXIOMS=["propext","Classical.choice","Quot.sound"]
OUTER_NAME="P196_Root64_Fourteenth51_Original_52046390431.zip"
OUTER_PIN={"bytes":52370561,"sha256":"9acdf35c6927380c337f69882cfc62a9b9d4244b4132a2dcf8fa4a6b858aa3f0","git_blob_sha1":"c3f00976ee3f2879a0a1f2e960306f9e532f1f15"}
INNER_PIN={"bytes":53478415,"sha256":"b496609515cce9d0ccd8c8a1d71cb924c72ab0be0fc0a792f251e81b8ac585ed","git_blob_sha1":"bc79cd456ea655bbd424d3e8a46072bdf8d212dc"}
SOURCE_PIN={"bytes":77780,"sha256":"22877a0c76c987ad380f5ec53f6231640312e53ff5552376200f1764d6f89a14","git_blob_sha1":"36ccb0f7c57cc6992aca63663f898c8a87270aca"}
AUDIT_PIN={"bytes":8441,"sha256":"fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9","git_blob_sha1":"3dae2c1c8457d1e1f8a501a3882aa3b30fe1462a"}
OBJECT_PIN={"bytes":5224416,"sha256":"83dfa07fe488360e8650b2aa3befd849e3a2c64a3d4a60266b6b185967b519ce","git_blob_sha1":"ee49122acb856d15f223bca56051151ad4dbd97e"}
PINS_SHA="8f933518fad1707f3cec62d35fbf4b65d0d82fe286e8f92f8753a4c15c78b310"
CONTROL_SHA="ab85a56f313aadadd4e2293e6cd667f024dbaf13b3ada18d0235669969dea30a"
WORKFLOW_SHA="8b36b5f134225d4bca5e3e547d1d01f7ad6fccd4b5be53a9e275fbcf581c1e83"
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

def directory_records(path,z,label):
    """Join bounded local ZIP headers to central records; no path extraction."""
    spans=[]
    with Path(path).open("rb") as f:
        for i in z.infolist():
            f.seek(i.header_offset);h=f.read(30)
            if len(h)!=30:raise ValueError("Truncated local ZIP header")
            sig,ver,flags,method,mtime,mdate,crc,csize,usize,nlen,xlen=struct.unpack("<4s5H3I2H",h)
            nb=f.read(nlen);extra=f.read(xlen)
            name=nb.decode("utf-8" if flags&0x800 else "cp437")
            check(label+".local_central."+i.filename,sig==b"PK\x03\x04" and name==i.filename and flags==i.flag_bits
                  and method==i.compress_type and ver==i.extract_version and len(nb)==nlen and len(extra)==xlen
                  and ((flags&8)!=0 or (crc==i.CRC and csize==i.compress_size and usize==i.file_size)))
            start=i.header_offset;end=start+30+nlen+xlen+i.compress_size
            check(label+".local_bounds."+i.filename,0<=start<end<=z.start_dir);spans.append((start,end,i.filename))
    spans.sort()
    check(label+".no_member_overlap",all(a[1]<=b[0] for a,b in zip(spans,spans[1:])))
    check(label+".no_prepended_bytes",spans[0][0]==0)

def verify(context,original):
    context,original=Path(context),Path(original);git=context/"git"
    for kind in ("active","custody","prior_data"):
        commit=load(git/(kind+"_commit.json"));names=[kind+"_"+s for s in ("whole","research","checkpoints","packet")]
        trees=[load(git/(n+".json")) for n in names]
        for name,t in zip(names,trees):check_tree(name,t,name.endswith("_packet"))
        target={"active":HEAD,"custody":CUSTODY,"prior_data":"c874ce962d807b7ae0206566c6525b74837b88d0"}[kind]
        parent={"active":CONTROL_COMMIT,"custody":HEAD,"prior_data":"aad1c7e0ab3ca841381f715a79fca25493834c59"}[kind]
        root={"active":ROOT,"custody":CROOT,"prior_data":"research/checkpoints/f86-first-departure-output-original-independent-data-review-20261225"}[kind]
        check(kind+".raw_commit",commit["sha"]==target and [r["sha"] for r in commit["parents"]]==[parent]
              and commit["tree"]["sha"]==trees[0]["sha"])
        for j,part in enumerate(("research","checkpoints",root.split("/")[-1])):
            check(kind+".actual_path_spine."+part,next(r for r in trees[j]["tree"] if r["path"]==part)["sha"]==trees[j+1]["sha"])
    prior=load(git/"prior_data_packet.json");pr=next(r for r in prior["tree"] if r["path"]=="VERIFY_ORIGINAL54.py")
    old=raw(context/"prior_verifier/VERIFY_ORIGINAL54.py");bind_git("reuse.complete_prior_DATA_verifier",old,pr)
    me=raw(Path(__file__));start=b"CHECKS,IDS,DERIVED,READS="
    check("reuse.exact_generic_helpers",old[old.index(start):old.index(b"\ndef verify(context,original):")]
          ==me[me.index(start):me.index(b"\ndef directory_records(")].rstrip()+b"\n")
    at,ct=load(git/"active_packet.json"),load(git/"custody_packet.json")
    ar={r["path"]:r for r in at["tree"] if r["type"]=="blob"};cr={r["path"]:r for r in ct["tree"] if r["type"]=="blob"}
    check("active.packet_census",len(ar)==3409 and len(at["tree"])==4091 and at["sha"]=="8fcafd2cc764d97c5cc328df0757e163b480fd3f")
    check("custody.packet_census",len(cr)==29 and len(ct["tree"])==41 and ct["sha"]=="570cf26c369034d7e05e4ac33f52e0f08c9c7453")
    for name,row in sorted(cr.items()):
        check("custody.safe_path."+name,safe(name) and "PRIVATE" not in name.upper())
        x=bind_git("custody.complete."+name,raw(original/name),row)
        READS.append({"source":"complete_local_body_bound_to_fresh_immutable_Git_tree","path":name,**x,"mode":row["mode"]})
    delta=load(git/"custody_compare.json")
    check("custody.exact29_additions",delta["status"]=="ahead" and delta["ahead_by"]==delta["total_commits"]==1
          and delta["behind_by"]==0 and len(delta["files"])==29 and all(r["status"]=="added" for r in delta["files"])
          and {r["filename"] for r in delta["files"]}=={CROOT+"/"+n for n in cr})
    for level,key in (("whole","research"),("research","checkpoints")):
        a=load(git/("active_"+level+".json"));c=load(git/("custody_"+level+".json"))
        check("custody.outside_unchanged."+level,{r["path"]:r for r in a["tree"] if r["path"]!=key}
              =={r["path"]:r for r in c["tree"] if r["path"]!=key})
    a=load(git/"active_checkpoints.json");c=load(git/"custody_checkpoints.json")
    check("custody.sole_new_subtree",{r["path"]:r for r in c["tree"] if r["path"]!=CROOT.split("/")[-1]}
          =={r["path"]:r for r in a["tree"]})
    op=file_pin(original/OUTER_NAME,OUTER_PIN);ip=file_pin(original/"ORIGINAL_INNER_EVIDENCE.zip",INNER_PIN)
    with zipfile.ZipFile(original/OUTER_NAME) as oz:
        outer,ototal=inventory(oz,"outer",67108864,67108864);directory_records(original/OUTER_NAME,oz,"outer")
    om=STEM+"-native-evidence.zip"
    check("outer.single_inner",set(outer)=={om} and ototal==INNER_PIN["bytes"] and all(outer[om][k]==v for k,v in INNER_PIN.items())
          and outer[om]["crc32"]=="b3d83c97" and outer[om]["original_zip_mode"]==33188 and outer[om]["original_permission_mode"]==420)
    z=zipfile.ZipFile(original/"ORIGINAL_INNER_EVIDENCE.zip")
    rows,total=inventory(z,"inner",33554432,536870912);directory_records(original/"ORIGINAL_INNER_EVIDENCE.zip",z,"inner")
    check("inner.exact_census",len(rows)==3514 and total==294399215)
    check("inner.exact_modes",dict(collections.Counter(r["original_zip_mode"] for r in rows.values()))=={33188:3418,33060:95,33152:1})
    enc=load(original/"ORIGINAL_ALL_MEMBERS_ENCODING.json");encbytes=raw(original/"ORIGINAL_ALL_MEMBERS.json.gz.base64")
    identity("custody.inventory_encoded",encbytes,enc["encoded"])
    check("custody.inventory_encoding",enc["codec"]=="gzip-base64-with-one-terminal-LF" and encbytes.endswith(b"\n") and encbytes.count(b"\n")==1)
    packed=base64.b64decode(encbytes[:-1],validate=True);identity("custody.inventory_compressed",packed,enc["compressed"])
    decoded=gzip.decompress(packed);identity("custody.inventory_decoded",decoded,enc["decoded"]);recorded=parse(decoded)
    check("custody.inventory_exact3514",recorded["schema"]==1 and len(recorded["members"])==enc["members"]==3514)
    for r in recorded["members"]:
        check("custody.inventory_member."+r["path"],r["path"] in rows and r["repository_mode"]=="100644"
              and all(rows[r["path"]][k]==v for k,v in r.items() if k!="repository_mode"))
    check("custody.inventory_unique_complete",{r["path"] for r in recorded["members"]}==set(rows))
    def member(name):
        if name not in rows or not safe(name):raise ValueError("Missing safe member: "+name)
        return z.read(name)
    def boot(name):return member(BOOT+name)

    pinsraw,controlraw=boot("gate_pins.json"),boot("INDEPENDENT_CONTROL_REVIEW.json")
    pins,control=parse(pinsraw),parse(controlraw)
    check("active.pins_exact",pin(pinsraw)["sha256"]==PINS_SHA)
    check("active.genuine_control_exact",pin(controlraw)["sha256"]==CONTROL_SHA and controlraw==raw(context/"authority/genuine_controls.json"))
    loc=load(context/"authority/IMMUTABLE_LOCATORS.json")
    for k in loc:
        data=raw(context/("authority/"+k+".json"))
        check("authority.fresh_saved_Git_body."+k,pin(data)["git_blob_sha1"]==loc[k]["sha"])
        READS.append({"source":"fresh_complete_immutable_Git_file","path":loc[k]["path"],"commit":loc[k]["ref"],**pin(data)})
    check("active.enabled_scope",pins["enabled"] is True and pins["activation_blockers"]==[] and pins["new_scope"]==SCOPE
          and pins["limits"]==LIMITS and pins["native_task_fence"]==1)
    check("active.exact_descriptor",pins["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":CONTROL_SHA})
    check("active.genuine_controls_schema",control["schema"]==1 and control["status"]=="PASS_EIGHT18_FOURTEENTH_UNUSED_PARAMETERS51_SOURCE_CONTROL_REVIEW_INACTIVE"
          and control["candidate_commit"]==control["candidate"]["commit"]==DISABLED and control["candidate"]["files"]==3409
          and control["approved_scope"]==SCOPE and control["approved_limits"]==LIMITS
          and control["reviewer"]=="root/uniform_gluing" and control["current_gate_author"]=="root/audit_existing"
          and control["current_historical_scope_correction_author"]=="root" and control["execution"]["native_admission_claimed"] is False)
    claim=parse(boot("ACTUAL_NATIVE_CLAIM.json"))
    expected_claim={"taskId":"p196-r64-fourteenth-unused-native-51-1-1","agentNumber":64,"owner":"bowen","fence":1,
        "expiresAt":1798337133086,"status":"active","resultEventId":None,"updatedAt":1798336233086}
    check("active.genuine_issuance_snapshot",claim["task"]==control["authority"]["frozen_claim"]==expected_claim
          and claim["snapshot_not_live_lease_assertion"] is True and claim["scope"]==SCOPE)
    disabled=load(context/"authority/disabled/gate_pins.json");expected=copy.deepcopy(disabled)
    expected["enabled"]=True;expected["activation_blockers"]=[];expected["control_review"]["sha256"]=CONTROL_SHA
    expected["files"]["INDEPENDENT_CONTROL_REVIEW.json"]=CONTROL_SHA
    check("active.only_allowed_finalization",pins==expected and disabled["enabled"] is False)
    dt=load(git/"disabled_packet.json");check_tree("disabled.packet",dt,True);dr={r["path"]:r for r in dt["tree"] if r["type"]=="blob"}
    dc=load(git/"disabled_commit.json")
    check("disabled.exact_identity",dc["sha"]==DISABLED and dc["tree"]["sha"]==control["candidate"]["tree"]
          and dt["sha"]==control["candidate"]["packet_tree"])
    bind_git("disabled.whole_pins",raw(context/"authority/disabled/gate_pins.json"),dr["gate_pins.json"])
    check("active.same_complete_paths",set(ar)==set(dr));changed=[]
    for n,r in sorted(ar.items()):
        same=all(r[k]==dr[n][k] for k in ("sha","mode","size","type"))
        if not same:changed.append(n)
        check("active.finalization_row."+n,same or n in ("INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"))
    check("active.two_packet_changes",changed==["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"])
    ad=load(git/"active_compare.json");wf=raw(context/"authority/ACTIVE_WORKFLOW.yml")
    check("active.three_finalization_paths",ad["status"]=="ahead" and ad["total_commits"]==ad["ahead_by"]==1 and ad["behind_by"]==0
          and {(r["filename"],r["status"]) for r in ad["files"]}=={
              (ROOT+"/gate_pins.json","modified"),(ROOT+"/INDEPENDENT_CONTROL_REVIEW.json","modified"),(pins["proposed_workflow"],"added")})
    wfr=next(r for r in ad["files"] if r["status"]=="added")
    check("active.whole_workflow",wf==boot("WORKFLOW.yml") and pin(wf)["git_blob_sha1"]==wfr["sha"]
          and pin(wf)["sha256"]==WORKFLOW_SHA==control["approved_workflow_sha256"])
    check("active.route",pins["proposed_branch"]=="research/f86-eight18-fourteenth-unused-parameters-native-20261225"
          and pins["proposed_workflow"]==".github/workflows/research-f86-eight18-fourteenth-unused-parameters-native-20261225.yml")

    check("active.complete_pin_domain",len(pins["files"])==3408 and set(pins["files"])==set(ar)-{"gate_pins.json"})
    approved={k:v for k,v in pins["files"].items() if k!="INDEPENDENT_CONTROL_REVIEW.json"}
    check("active.genuine_immutable_map",len(approved)==3407 and control["approved_immutable_input_sha256"]==approved)
    check("active.current19_code_domain",len(control["approved_code_sha256"])==19)
    for n,sha in sorted(control["approved_code_sha256"].items()):
        check("active.current_code_pin."+n,pin(boot(n))["sha256"]==pins["files"][n]==sha)
    code=boot("run_gate.py").decode();native=code[code.index("        def stage("):code.index('        need(len(record["targets"])')].encode()
    identity("active.native3921",native,{"bytes":3921,"sha256":"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4","git_blob_sha1":"d360d103c9ef569e6400ca7ed617f8c46566187d"})
    export=parse(member(EXPORT));members=export["members"];omitted=export["omitted_regular_files"]
    check("export.complete3513",export["schema"]=="p196-r64-eight18-fourteenth-equalities-evidence-export-v1"
          and export["job_status"]=="success" and len(members)==3513 and set(members)==set(rows)-{EXPORT}
          and all(export[k] is False for k in ("old_import_roots_exported","provider_cache_exported","runtime_binary_archive_exported")))
    for n,m in sorted(members.items()):
        check("export.whole_member."+n,set(m)=={"bytes","sha256"} and {k:rows[n][k] for k in m}==m)
    omitted_rel={r["path"][len(BOOT):] for r in omitted}
    check("export.nine_omissions",len(omitted)==len(omitted_rel)==9 and all(r["path"].startswith(BOOT)
          and r["reason"]=="not_the_new_object" and r["path"] not in rows for r in omitted))
    bootset={n[len(BOOT):] for n in rows if n.startswith(BOOT)}
    check("export.bootstrap_domain",len(bootset)==3400 and bootset==set(ar)-omitted_rel)
    for n,r in sorted(ar.items()):
        if n in omitted_rel:
            check("bootstrap.omitted_object."+n,n.endswith(".olean") and n in pins["files"] and r["mode"]=="100644" and r["size"]>0)
        else:
            x=rows[BOOT+n];sha=PINS_SHA if n=="gate_pins.json" else pins["files"][n]
            check("bootstrap.complete_body_pin."+n,r["type"]=="blob" and r["mode"]=="100644" and x["bytes"]==r["size"]
                  and x["git_blob_sha1"]==r["sha"] and x["sha256"]==sha and x["original_permission_mode"]==420)
    for n in sorted(cr):
        if n.startswith("selected_originals/"):
            m=n[len("selected_originals/"):];data=raw(original/n)
            check("custody.complete_selected_join."+m,m in rows and pin(data)=={k:rows[m][k] for k in ("bytes","sha256","git_blob_sha1","crc32")})
    rm=load(original/"ACTUAL_RUN_METADATA.json");jm0=load(original/"ACTUAL_JOB_METADATA.json");am0=load(original/"ARTIFACT_METADATA.json")
    check("metadata.run",rm["id"]==RUN and rm["head_sha"]==HEAD and rm["head_branch"]==pins["proposed_branch"]
          and rm["path"]==pins["proposed_workflow"] and rm["run_attempt"]==1 and rm["workflow_id"]==WORKFLOW
          and rm["event"]=="push" and rm["status"]=="completed" and rm["conclusion"]=="success")
    check("metadata.wrapper_schemas",set(jm0)=={"jobs"} and len(jm0["jobs"])==1 and set(am0)=={"artifacts"} and len(am0["artifacts"])==1)
    jm,am=jm0["jobs"][0],am0["artifacts"][0]
    check("metadata.job",jm["id"]==JOB and jm["run_id"]==RUN and jm["name"]=="verify" and jm["logs_url"] is None
          and jm["status"]=="completed" and jm["conclusion"]=="success" and len(jm["steps"])==9
          and all(s["status"]=="completed" and s["conclusion"]=="success" for s in jm["steps"]))
    check("metadata.artifact",am["id"]==ARTIFACT and am["name"]=="f86-eight18-zero-tail-52046390431-1"
          and am["size_in_bytes"]==OUTER_PIN["bytes"] and am["digest"]=="sha256:"+OUTER_PIN["sha256"]
          and am["workflow_run"]["id"]==RUN and am["workflow_run"]["head_sha"]==HEAD and am["expired"] is False)
    slots=load(original/"ORIGINAL_REQUEST_SLOTS.json")
    check("metadata.closed_slots",slots["head"]==HEAD and slots["run"]==RUN and slots["job"]==JOB and slots["attempt"]==1
          and slots["workflow_id"]==WORKFLOW and slots["aggregate_conclusion"]=="success"
          and slots["LOG"]["attempts"]==slots["ART"]["attempts"]==1
          and slots["LOG"]["status"]=="CLOSED_PROVIDER_TRANSPORT_ERROR_RAW_RESPONSE_RETAINED"
          and slots["ART"]["status"]=="COMPLETE_CLOSED_WHOLE_OUTER_INNER_AND3514_MEMBERS_VERIFIED"
          and slots["ART"]["artifact_id"]==ARTIFACT and slots["ART"]["outer"]==OUTER_PIN and slots["ART"]["inner"]==INNER_PIN)
    error=load(original/"ORIGINAL_LOG_RAW_ERROR.json")
    check("metadata.raw_closed_log_failure",error["isError"] is True and len(error["content"])==1
          and error["content"][0]["type"]=="text" and error["content"][0]["text"].endswith("\n\nCaused by:\n    Transport closed"))
    check("metadata.no_fabricated_original_log",not any("ORIGINAL_JOB_LOG" in n or "ROOT_ORIGINAL_JOB_LOG" in n for n in cr))
    DERIVED["original_identity"]={"head":HEAD,"run_id":RUN,"job_id":JOB,"attempt":1,"workflow_id":WORKFLOW,"artifact_id":ARTIFACT,
        "aggregate_conclusion":"success","LOG":slots["LOG"],"ART":slots["ART"]}

    eps=parse(boot("ENDPOINTS.json"))["endpoints"]
    check("source.single_full_endpoint",len(eps)==len(pins["targets"])==1 and eps[0]["module"]==MODULE and eps[0]["endpoint"]==ENDPOINT)
    ep,target=eps[0],pins["targets"][0];auth=pins["source_authorities"][MODULE]
    reviewraw=boot(auth["file"]);review=parse(reviewraw)
    identity("source.genuine_review_pin",reviewraw,auth,("bytes","sha256"))
    check("source.genuine_review_original_bytes",reviewraw==raw(context/"authority/genuine_source_review.json")
          and auth["review_commit"]=="33408c72f4e448ed09b5b16be001fa1895bb5bfd"
          and auth["candidate_commit"]=="68734c56359dfce5433e1661fba8cf7e5e65661b")
    source=member(PREFIX+"lean/"+MODULE.replace(".","/")+".lean");audit=member(PREFIX+"lean/Audits/"+LABEL+".lean")
    identity("source.actual_source",source,SOURCE_PIN);identity("source.actual_literal_audit",audit,AUDIT_PIN)
    check("source.bootstrap_to_installed",source==boot(target["source_file"]) and audit==boot(target["audit_file"])
          and target["source_bytes"]==len(source) and target["audit_bytes"]==len(audit)
          and target["source_sha256"]==SOURCE_PIN["sha256"] and target["audit_sha256"]==AUDIT_PIN["sha256"])
    check("source.current_review_schema",review["schema"]==1 and review["status"]=="PASS_UNCOMPILED"
          and review["candidate"]["commit"]==review["candidate_commit"]==auth["candidate_commit"]
          and review["module"]==MODULE and review["endpoint"]==ENDPOINT
          and review["exact_source_scope"]=={"new_modules":1,"endpoints":1}
          and review["native_acceptance"] is False and review["control_approval"] is False
          and review["static_verification"]["check_count"]==422 and review["static_verification"]["failed"]==0)
    identity("source.review_source",source,review["source"]);identity("source.review_audit",audit,review["audit"])
    telescope=ep["public_telescope"]
    check("source.complete_type_bindings",review["complete_source_type"]==review["full_type"]==ep["literal_type"]
          and review["complete_literal_audit_type"]==review["full_literal_type"]==ep["audit_literal_type"]
          and review["public_telescope"]==telescope)
    s,au=source.decode(),audit.decode();mark="theorem "+ENDPOINT.split(".")[-1]
    i=s.index(mark)+len(mark);actual_type=s[i:s.index(" := by",i)]
    ai=au.index("\nexample")+len("\nexample");actual_audit=au[ai:au.index(" := by",ai)]
    check("source.actual_full_type_not_abbreviated",actual_type==ep["literal_type"] and actual_audit==ep["audit_literal_type"])
    five=" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →"
    names=binders(telescope)
    check("source.original17_14_five",names==["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]
          and sum(n.startswith("h") for n in names)==14
          and ep["original_binders"]==review["original_binders"]==17
          and ep["original_premises"]==review["original_premises"]==14
          and ep["conclusion_implications"]==review["conclusion_implications"]==5
          and review["new_universal_premises"]==review["new_public_premises"]==0
          and actual_type.startswith(telescope+five) and actual_audit.startswith(telescope+five))
    check("source.literal_type_hashes",actual_type.startswith("\n") and actual_audit.startswith("\n")
          and pin(actual_type.encode())["sha256"]==ep["literal_type_sha256"]
          and pin(actual_audit.encode())["sha256"]==ep["audit_literal_type_sha256"])
    check("source.audit_exact_application",("  exact "+ENDPOINT+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree") in au
          and au.count("#print axioms "+ENDPOINT)==1 and au.count("\nexample")==1 and "sorry" not in au and "admit" not in au)
    check("source.exact_imports",re.findall(r"^import\s+(\S+)\s*$",s,re.MULTILINE)==target["source_imports"]==review["source_imports"]
          and re.findall(r"^import\s+(\S+)\s*$",au,re.MULTILINE)==target["audit_imports"]==review["audit_imports"]==[MODULE])
    check("source.exact_strict_options",re.findall(r"^set_option.*$",s,re.MULTILINE)==[
        "set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])
    rootraw=boot("unused_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");ra=parse(rootraw)
    check("source.genuine_Root_authentication",rootraw==raw(context/"authority/root_source_authentication.json")
          and ra["schema"]==1 and ra["status"]=="PASS_ROOT_GENUINE_FOURTEENTH_UNUSED_PARAMETER_SOURCE_AUTHENTICATION"
          and ra["source_commit"]==auth["candidate_commit"] and ra["genuine_review"]["commit"]==auth["review_commit"]
          and ra["genuine_review"]["sha256"]==pin(reviewraw)["sha256"]
          and ra["native_acceptance"] is False and ra["native_execution"]==0 and ra["ref_changes"]==0)
    check("source.Root_full_type_join",ra["complete_source_type"]==actual_type and ra["complete_literal_audit_type"]==actual_audit
          and ra["original_binders"]==17 and ra["original_premises"]==14 and ra["conclusion_implications"]==5 and ra["new_public_premises"]==0)
    contract=control["full_target_contract"]
    check("source.genuine_control_full_type",contract["module"]==MODULE and contract["endpoint"]==ENDPOINT
          and contract["complete_source_type"]==actual_type and contract["complete_literal_audit_type"]==actual_audit
          and contract["public_telescope"]==telescope and contract["additional_public_premises"]==0)
    DERIVED["complete_public_type"]={"module":MODULE,"endpoint":ENDPOINT,"source":pin(source),"audit":pin(audit),
        "source_candidate":auth["candidate_commit"],"source_review_commit":auth["review_commit"],
        "root_source_authentication_commit":loc["root_source_authentication"]["ref"],"original_binders":17,"original_premises":14,
        "conclusion_implications":5,"new_public_premises":0,"complete_source_type":actual_type,
        "complete_literal_audit_type":actual_audit,"public_telescope":telescope}

    run=parse(member(PREFIX+"evidence/run.json"));manifest=parse(boot("accepted_imports.json"));inputs=manifest["imports"]
    check("native.actual_scope",run["schema"]=="p196-r64-eight18-fourteenth-unused-parameters-native-v1-receipt"
          and run["source_commit"]==HEAD and run["pins_sha256"]==PINS_SHA and run["scope"]==SCOPE
          and run["status"]=="passed" and run["native_processes_started"]==run["native_launch_attempts"]==3
          and len(run["stages"])==3 and len(run["targets"])==1 and not any(k.startswith("failure") for k in run))
    check("native.old_execution_zero",all(run[k]==0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes"))
          and run["canonical_activation"] is False)
    check("native.original_unknowns",run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
          and run["original_unknown_runtime_fields_preserved"] is True)
    check("imports.exact51",manifest["enabled"] is True and len(inputs)==len({r["module"] for r in inputs})==51
          and manifest["records"]==manifest["pending_roots"]==manifest["pending_producers"]==manifest["context_conflicts"]==[]
          and manifest["old_source_compilations"]==manifest["old_replays"]==manifest["canonical_key_updates"]==0
          and pin(boot("accepted_imports.json"))["sha256"]==pins["closure"]["sha256"]==control["approved_operative_closure"]["sha256"]
          and pins["closure"]["expected_import_count"]==51)
    check("imports.exact_original_manifest_copy",member(PREFIX+"evidence/imports/accepted_imports.json")==boot("accepted_imports.json"))
    snapshot={r["module"].replace(".","/")+".olean":r["object"]["sha256"] for r in inputs}
    check("imports.original_snapshot",run["accepted_import_snapshot"]==snapshot and run["accepted_import_count"]==51)
    native_root="/home/runner/work/_temp/"+STEM+"-native";imports_root=native_root+"-imports/"
    check("imports.original_links",run["accepted_import_links"]=={p:{"target":imports_root+p,"object_sha256":sha} for p,sha in snapshot.items()})
    counts={k:run[k] for k in run if k.endswith("_count") and k!="accepted_import_count"}
    check("imports.original_cohorts",counts=={"original35_count":35,"accepted91_count":3,"accepted_prior_ten_count":2,
        "accepted_boundary_count":1,"accepted_eight_count":1,"accepted_eight49_count":1,"accepted_eight18_count":1,
        "accepted_tenth_count":1,"accepted_qfive_count":1,"accepted_zero_tail_count":1,"accepted_seven_count":1,
        "accepted_twelfth_zero_count":1,"accepted_thirteenth_count":1,"accepted_fourteen_exclusion_count":1} and sum(counts.values())==51)
    intake_raw=member(PREFIX+"evidence/imports/intake.json");intake=parse(intake_raw)
    check("imports.original_intake",pin(intake_raw)["sha256"]==run["intake_sha256"]=="462e8df0fdb082926d56f44f230d30d13b0dbaddfe2192c585b21bcf4ef211b3"
          and intake["schema"]=="p196-r71-import-intake-v1" and intake["status"]=="passed"
          and intake["manifest_sha256"]==pins["closure"]["sha256"] and intake["records"]==intake["context_conflicts"]==[]
          and intake["native_commands_run"]==0 and intake["object_snapshot"]==snapshot and len(intake["modules"])==51)
    graph={};providers=[]
    for r,ir in zip(inputs,intake["modules"]):
        module=r["module"];rel=module.replace(".","/");sp,ob=r["source"],r["object"]
        data=member(PREFIX+"evidence/imports/"+rel+".lean");identity("imports.whole_source."+module,data,sp,("bytes","sha256"))
        actual_imports=re.findall(r"^import\s+(\S+)\s*$",data.decode(),re.MULTILINE);graph[module]=actual_imports
        check("imports.source_graph."+module,actual_imports==r["imports"] and module!=MODULE)
        check("imports.same_provider_row."+module,ir=={"module":module,"imports":r["imports"],
            "source_path":native_root+"/evidence/imports/"+rel+".lean","source_sha256":sp["sha256"],"source_bytes":sp["bytes"],
            "object_path":imports_root+rel+".olean","object_sha256":ob["sha256"],"object_bytes":ob["bytes"],
            "original_acceptance":r["original_acceptance"],"source_provider":sp,"object_provider":ob})
        for kind,p in (("source",sp),("object",ob)):
            check("imports.provider_identity."+kind+"."+module,p["kind"] in ("archive_member","repository_file")
                  and p["bytes"]>0 and re.fullmatch(r"[0-9a-f]{64}",p["sha256"]) is not None)
        providers.append({"module":module,"imports":actual_imports,"source_provider":sp,"object_provider":ob,"original_acceptance":r["original_acceptance"]})
    check("imports.acceptance_authority",run["original_acceptance_authority"]==manifest["authority"])
    for i,r in enumerate(intake["receipts"]):
        n=r["path"].removeprefix("/home/runner/work/_temp/")
        check("imports.receipt_pointer."+str(i),pointer(manifest,r["manifest_pointer"])==r["provider"]
              and n==PREFIX+"evidence/imports/original-receipts/"+r["sha256"]+".bin")
        identity("imports.whole_original_receipt."+str(i),member(n),r,("bytes","sha256"))
        check("imports.receipt_pin."+str(i),r["bytes"]==r["provider"]["bytes"] and r["sha256"]==r["provider"]["sha256"])
    check("imports.receipt_and_download_counts",len(intake["receipts"])==51 and len(intake["downloads"])==31)
    for i,r in enumerate(intake["downloads"]):
        check("imports.original_download_receipt."+str(i),r["bytes"]==r["provider"]["bytes"] and r["sha256"]==r["provider"]["sha256"])
    graph[MODULE]=target["source_imports"];closure=parse(boot("EXACT_SOURCE_CLOSURE.json"))
    check("closure.actual52_graph",graph==run["source_graph"]==closure["graph"] and len(graph)==52
          and sum(x in graph for ds in graph.values() for x in ds)==88 and sum(x=="Std" for ds in graph.values() for x in ds)==5
          and closure["accepted_inputs"]==51 and closure["pending_inputs"]==0 and closure["new_modules"]==closure["endpoints"]==1
          and closure["native_stages"]==3 and closure["total_nodes"]==52 and closure["project_edges"]==88 and closure["standard_edges"]==5)
    seen=set();active=set()
    def walk(m):
        if m=="Std":return
        if m in active:raise ValueError("Cycle in exact source graph")
        if m in seen:return
        if m not in graph:raise ValueError("Missing exact source graph node")
        active.add(m)
        for dep in graph[m]:walk(dep)
        active.remove(m);seen.add(m)
    walk(MODULE)
    check("closure.all51_inputs_reachable",seen==set(graph) and seen-{MODULE}=={r["module"] for r in inputs})
    for r in omitted:
        n=r["path"];rel=n[len(BOOT):];matching=[p for p in inputs if n.endswith(p["module"].replace(".","/")+".olean")]
        if not matching:
            basename=n.rsplit("/",1)[-1];matching=[p for p in inputs if p["module"].split(".")[-1]+".olean"==basename]
        check("closure.omitted_historical_object."+rel,len(matching)==1 and matching[0]["object"]["sha256"]==pins["files"][rel]
              and matching[0]["object"]["bytes"]==ar[rel]["size"])
    preseed=[parse(x.encode()) for x in member(STEM+"-bootstrap.log").decode().splitlines() if x]
    check("bootstrap.preflight_and_cache_count",len(preseed)==10 and preseed[0]=={"status":"preflight_passed","scope":SCOPE,"native_processes_started":0})
    for i,r in enumerate(preseed[1:],1):
        check("bootstrap.saved_cache_success."+str(i),r["status"]=="passed" and r["native_processes_started"]==r["new_provider_requests"]==0
              and r["module"] in graph and r["module"]!=MODULE)
    DERIVED["source_closure"]={"nodes":52,"accepted_inputs":51,"project_edges":88,"standard_edges":5,"all_inputs_reachable":True,"graph":graph}
    DERIVED["accepted51_provider_rows"]=providers;DERIVED["accepted51_snapshot"]=snapshot;DERIVED["bootstrap_preseed_receipts"]=preseed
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

    object_rel=MODULE.replace(".","/")+".olean";objpath=PREFIX+"objects/"+object_rel
    obj=identity("native.complete_new_object",member(objpath),OBJECT_PIN)
    check("native.object_mode",rows[objpath]["original_zip_mode"]==33188 and rows[objpath]["original_permission_mode"]==420 and rows[objpath]["crc32"]=="6eef07a8")
    check("native.only_one_new_object",{n for n in rows if n.startswith(PREFIX+"objects/")}=={objpath} and export["allowed_new_objects"]==[objpath])
    order=[(MODULE,"compile"),(MODULE,"official_replay"),(MODULE,"imported_audit")]
    check("native.exact_three_stage_order",[(s["module"],s["stage"]) for s in run["stages"]]==order)
    compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    flags=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
    times=[27.23553115499999,10.040583066999943,0.8712295120000135]
    cumulative={object_rel:OBJECT_PIN["sha256"]};stages=[]
    for i,sr in enumerate(run["stages"]):
        stage=order[i][1];rel=MODULE.replace(".","/")
        cmd=([checker,MODULE] if stage=="official_replay" else [compiler,*flags,"Audits/"+LABEL+".lean"] if stage=="imported_audit"
             else [compiler,*flags,"-o",native_root+"/objects/"+rel+".olean",rel+".lean"])
        check("native.command_cwd_status."+str(i),sr["command"]==cmd and sr["cwd"]==native_root+"/lean"
              and sr["seconds"]==times[i] and sr["seconds"]<LIMITS["wall_seconds"] and sr["returncode"]==0 and sr["status"]=="passed"
              and not sr.get("timeout",False) and "launch_error" not in sr)
        path=PREFIX+"evidence/"+LABEL+"."+stage+".log";data=member(path)
        check("native.whole_stage_log."+str(i),sr["log"]==path.split("/")[-1] and pin(data)["sha256"]==sr["log_sha256"]
              and rows[path]["original_zip_mode"]==33188)
        if stage!="official_replay":
            m=re.fullmatch(r"'"+re.escape(ENDPOINT)+r"' depends on axioms:\s*\[(.*?)\]\s*",data.decode(),re.DOTALL)
            check("native.only_allowed_three_axioms."+str(i),m is not None and [x.strip() for x in m.group(1).split(",")]==AXIOMS
                  and b"sorryAx" not in data and len(data)==197 and pin(data)["sha256"]=="7ac58a12a4c86f91522b56cc2a988b3dde53e1d45536ca9832787ec93a03b6ce")
        else:check("native.empty_successful_same_object_replay",data==b"")
        pc=sr["postcheck"]
        check("native.all51_and_same_new_object."+str(i),pc["status"]=="passed" and pc["accepted_import_count"]==pc["actual_link_count"]==51
              and pc["new_object_hashes"]==cumulative and pc["failures"]==pc["mode_failures"]==[]
              and pc["restored_objects"]=={"status":"passed","count":51})
        runtime_guard("runtime.after_stage."+str(i),pc["runtime"],inv_sha,record_sha)
        stages.append({"index":i,**sr,"whole_log":pin(data)})
    console=[parse(l.encode()) for l in member(STEM+"-native-controller.log").decode().splitlines() if l]
    check("native.controller_log_exact_receipt_rows",console==run["stages"])
    check("native.one_complete_target",run["targets"]==[{"module":MODULE,"status":"passed",
        "source_sha256":SOURCE_PIN["sha256"],"audit_sha256":AUDIT_PIN["sha256"],"object_sha256":OBJECT_PIN["sha256"],
        "trace_sha256":None,"canonical_replay_key":None,"endpoint_axioms":{ENDPOINT:AXIOMS}}])
    check("native.final_boundary_exact",run["latest_postcheck"]==run["stages"][-1]["postcheck"])
    check("native.single_project_object_root",run["lean_path"]==native_root+"/objects" and run["project_lean_roots"]==[native_root+"/objects"])
    selected=load(original/"ORIGINAL_SELECTED_CUSTODY.json")
    check("root_custody.selected_census",selected["schema"]==1 and selected["status"]=="PASS_COMPLETE_ORIGINAL51_ARCHIVES_ALL_MEMBERS_AND_THREE_STAGES"
          and selected["outer"]==OUTER_PIN and selected["inner"]==INNER_PIN and selected["inner_members"]==3514
          and selected["sealed_manifest_members"]==3513 and selected["total_inner_uncompressed_bytes"]==total
          and selected["selected_members"]==18 and selected["selected_bytes"]==9555775)
    check("root_custody.selected_members",len(selected["selected"])==18 and sum(r["bytes"] for r in selected["selected"])==9555775
          and {"selected_originals/"+r["path"] for r in selected["selected"]}=={n for n in cr if n.startswith("selected_originals/")})
    for r in selected["selected"]:
        check("root_custody.selected_identity."+r["path"],all(rows[r["path"]][k]==v for k,v in r.items() if k!="repository_mode")
              and r["repository_mode"]=="100644")
    DERIVED["carriers"]={"outer":op,"inner":ip,"outer_members":list(outer.values()),"inner_member_count":3514,"expanded_bytes":total,
        "whole_inflate_crc_sha_git_verified":True,"local_and_central_headers_joined":True}
    DERIVED["complete_archive_members"]=list(rows.values())
    DERIVED["bootstrap"]={"actual_git_files":3409,"operative_pins":3408,"exported_bootstrap_bodies":3400,"omitted_pins":9,
        "omitted":omitted,"complete_actual_Git_and_pin_comparison":True}
    DERIVED["native"]={"aggregate":"success","stages":stages,"successful_targets":run["targets"],
        "new_object":{**obj,"original_zip_mode":33188,"original_permission_mode":420},
        "restored_input_count":51,"runtime_declared":5145,"runtime_actual":5151,"runtime_record_sha256":record_sha,
        "runtime_record_counts":counts,"old_source_compilations":0,"old_replays":0,"version_probes":0,"canonical_activation":False}
    DERIVED["evidence_limits"]={"both_complete_original_archives_read":True,"all3514_inner_members_inflated_crc_sha_git_checked":True,
        "all51_accepted_source_bodies_and_provider_records_verified":True,"old_import_object_roots_exported":False,
        "all51_old_object_bodies_freshly_rehashed":False,"runtime_binaries_freshly_rehashed":False,
        "runtime_complete_manifest_and_original_initial_three_postcheck_guards_verified":True,
        "raw_zip_modes_retained_separately_from_permission_bits":True,"original_job_log_unavailable_closed":True,
        "complete_endpoint_recommended_only":MODULE,"root_native_acceptance_required":True,"native_acceptance_issued_by_reviewer":False,
        "provider_original_requests_by_reviewer":0,"native_project_controller_helper_model_execution_by_reviewer":0,"ref_actions_by_reviewer":0}
    z.close()

def main():
    if len(sys.argv)!=4:raise SystemExit("usage: VERIFY_ORIGINAL51.py CONTEXT_DIR SAVED_ORIGINAL_DIR OUTPUT_DIR")
    out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True);error=None
    try:verify(sys.argv[1],sys.argv[2])
    except Exception as exc:
        error={"type":type(exc).__name__,"message":str(exc)}
        check("verifier.input_or_selector_exception",False,error)
    failed=[r for r in CHECKS if not r["passed"]]
    report={"schema":1,"status":"PASS_ORIGINAL51_FOURTEENTH_COMPLETE_DATA_REVIEW" if not failed else "FAILED_DATA_REVIEW",
        "check_count":len(CHECKS),"failed":len(failed),"original_head":HEAD,"run_id":RUN,"job_id":JOB,"custody_commit":CUSTODY,
        "execution":"Standalone saved-DATA Python only; no network, project/controller/helper/native/model/ref execution.",
        "checks":CHECKS}
    for name,value in (("INDEPENDENT_DATA_REPORT.json",report),("INDEPENDENT_DERIVED_EVIDENCE.json",DERIVED),("WHOLE_INPUT_READS.json",READS)):
        (out/name).write_bytes(dump(value))
    print(json.dumps({"status":report["status"],"checks":len(CHECKS),"failed":len(failed),"failures":failed[:12],"report":pin(dump(report)),"error":error}))
    return bool(failed)
if __name__=="__main__":raise SystemExit(main())
