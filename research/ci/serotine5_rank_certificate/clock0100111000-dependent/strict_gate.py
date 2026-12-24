#!/usr/bin/env python3
"""Finite dependent clock gate: two accepted imports, two new modules, two endpoints."""
import argparse,hashlib,importlib.util,io,json,os,re,resource,signal,stat,subprocess,sys,tarfile,time
from pathlib import Path,PurePosixPath
SOURCE_COMMIT=os.environ["GITHUB_SHA"]
TOOLCHAIN="leanprover/lean4:v4.19.0"
LEAN_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
ARCHIVE_SHA="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
POLICY_SHA="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
AX=re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
ALLOWED={"propext","Classical.choice","Quot.sound"}
CANDIDATES=json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.Clock0100111000ElevenControl","source":"research/checkpoints/serotine5-clock0100111000/dependent-source-packet/P196/Actual196NongrowthAdjacency/Clock0100111000ElevenControl.lean.txt","sha256":"dbe4522eefd11f0ea854a766a2135fb8f32e4f04d35c5ab28da5cceb841deeec","bytes":10252,"audit":{"path":"audits/Clock0100111000ElevenControl.lean","sha256":"8d318b9d97437068c67bf272efcda687d8f3189643491dab8aa554b891cc1d9a","bytes":4911},"endpoints":["P196.Actual196NongrowthAdjacency.Clock0100111000ElevenControl.eleven_divisible_ordinary_control"]},{"module":"P196.Actual196NongrowthAdjacency.Clock0100111000NongrowthPredecessor","source":"research/checkpoints/serotine5-clock0100111000/dependent-source-packet/P196/Actual196NongrowthAdjacency/Clock0100111000NongrowthPredecessor.lean.txt","sha256":"113939aad6eff54e7693829a0571445786c7f22c97f8ef2b954b83288fae8797","bytes":7116,"audit":{"path":"audits/Clock0100111000NongrowthPredecessor.lean","sha256":"4a6e5a4af19104db6debdc1a4092dac0835f896f862e55d36d00bfd40e29c390","bytes":2371},"endpoints":["P196.Actual196NongrowthAdjacency.Clock0100111000NongrowthPredecessor.nongrowing_predecessor_control"]}]''')
def need(ok,message):
    if not ok: raise ValueError(message)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def unique(pairs):
    out={}
    for k,v in pairs:
        need(k not in out,"Repeated JSON key");out[k]=v
    return out
def js(raw): return json.loads(raw.decode("utf-8"),object_pairs_hook=unique)
def safe(name):
    need(isinstance(name,str) and bool(name),"Empty path")
    p=PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in name and str(p)==name,"Unsafe path")
    return name
def read(path):
    path=Path(os.path.abspath(path))
    need(all(not p.is_symlink() for p in (path,*path.parents)),"Symlink input")
    st=path.stat();need(stat.S_ISREG(st.st_mode) and st.st_size<=256*1024**2,"Invalid input file")
    raw=path.read_bytes();need(len(raw)==st.st_size,"Input changed");return raw
def pin(raw,row):
    need(type(row["bytes"]) is int and len(raw)==row["bytes"],"Byte count mismatch")
    need(re.fullmatch(r"[0-9a-f]{64}",row["sha256"]) is not None and sha(raw)==row["sha256"],"SHA256 mismatch")
    return raw
def write(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:f.write(raw)
def save(path,value):
    tmp=path.with_name(path.name+".pending");tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n");os.replace(tmp,path)
def pointer(value,path):
    need(isinstance(path,str) and (path=="" or path.startswith("/")),"Invalid JSON pointer")
    for k in path[1:].split("/") if path else []:
        k=k.replace("~1","/").replace("~0","~")
        if isinstance(value,list):
            need(re.fullmatch(r"0|[1-9][0-9]*",k) is not None,"Invalid array index");value=value[int(k)]
        else:value=value[k]
    return value
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
def native(command,cwd,env,log):
    start=time.monotonic();timeout=False
    with log.open("xb") as f:
        p=subprocess.Popen(command,cwd=cwd,env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT,
                           start_new_session=True,preexec_fn=limits)
        try:p.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timeout=True
            try:os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError:pass
        finally:
            try:os.killpg(p.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:p.wait(timeout=5)
            except subprocess.TimeoutExpired:pass
            try:os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            p.wait()
    gone=False
    for _ in range(100):
        try:os.killpg(p.pid,0)
        except ProcessLookupError:gone=True;break
        time.sleep(.01)
    raw=read(log)
    return {"command":command,"cwd":str(cwd),"LEAN_PATH":env["LEAN_PATH"],"LEAN_NUM_THREADS":"1",
            "memory_bytes":8*1024**3,"cpu_seconds":1200,"wall_seconds":1200,"exit_code":p.returncode,
            "cpu_affinity":[min(os.sched_getaffinity(0))],
            "timed_out":timeout,"parent_reaped":True,"process_group_gone":gone,"seconds":time.monotonic()-start,
            "log":log.name,"log_sha256":sha(raw),"log_bytes":len(raw),
            "status":"PASS" if p.returncode==0 and not timeout and gone else "FAIL"}

FOUNDATION="P196.Foundations.LychrelDigitSums"
CLOCK="P196.Actual196NongrowthAdjacency.Clock0100111000Control"
CLOCK_RECEIPT="79ec1f62a6eff86cefa5d9cc46dbd163aa62f022"
ORIGINAL_RECEIPT="fe957dc781a172e73ced728f21e2f10a62d5a337"
EXPECTED_IMPORTS={
 FOUNDATION:("ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
             "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"),
 CLOCK:("7bab7f1ffb52281c693267d21ab3cd60f671c8361846209b240f3a7481fadeda",
        "0a906f70b3bf2c74363165bc7925fd4ebedd0a932e90f58aa43a3f62f2e05104")}
FOUNDATION_TRACE="9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea"
FOUNDATION_KEY="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"

def original_receipt(raw):
    blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if blob!=ORIGINAL_RECEIPT:return False
    doc=js(raw)
    need(sha(raw)=="8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",
         "Original canonical report identity mismatch")
    need(doc["status"]=="passed" and doc["errors"]==[] and doc["toolchain"]==TOOLCHAIN and
         doc["source_commit"]=="92af573a93dc23479019fd189ca711318fb086a1",
         "Original canonical report acceptance mismatch")
    need(doc["verification_script_sha256"]=="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9" and
         doc["verification_support_sha256"]["lean_source.py"]==POLICY_SHA,
         "Original canonical verifier identity mismatch")
    need(all(doc["phases"][stage]["status"]=="passed" for stage in ("rules","build","kernel_replay","axioms")) and
         doc["phases"]["kernel_replay"]["incomplete_count"]==0,
         "Original canonical phases incomplete")
    need(set(doc["allowed_axioms"])==ALLOWED and
         doc["source_modules_sha256"][FOUNDATION]==EXPECTED_IMPORTS[FOUNDATION][0] and
         doc["phases"]["kernel_replay"]["accepted_module_keys"][FOUNDATION]==FOUNDATION_KEY,
         "Original Foundation report binding mismatch")
    return True


def clock_receipt(raw):
    blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if blob!=CLOCK_RECEIPT:return False
    need(len(raw)==7424 and sha(raw)=="56978eb873a25e17d6162d3a3986410a9defaba98fd81bff9826b175b85d05b1","Original Clock receipt identity")
    doc=js(raw)
    need(doc["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS" and
         doc["source_commit"]=="ca25a674b6f053c892d6c1a11317586d4a981bdf" and doc["errors"]==[],"Original Clock acceptance status/source")
    need(doc["inputs_sha256"]=="794683ca1ad1787e5d0694f2e65f8577784f7f6121cc173b78207532ec0f1210" and
         doc["controller_sha256"]=="14ec74ea3a8afb72315289264524de1124498ef07a738aa36cba7a238322ac29","Original Clock gate binding")
    need(doc["native_proof_invocations"]==3 and doc["expected_endpoint_count"]==2 and
         doc["old_dependency_builds"]==doc["old_dependency_replays"]==0 and
         doc["original_receipt_git_blob"]==ORIGINAL_RECEIPT,"Original Clock proof scope")
    need(set(doc["imports"])=={FOUNDATION},"Original Clock import scope")
    bound=doc["imports"][FOUNDATION]
    need((bound["source_sha256"],bound["object_sha256"])==EXPECTED_IMPORTS[FOUNDATION] and
         bound["trace_sha256"]==FOUNDATION_TRACE and bound["accepted_key"]==FOUNDATION_KEY,"Original Clock Foundation binding")
    expected_axioms={CLOCK+".ordinary_control":["propext","Quot.sound"],
                     CLOCK+".row_one_third_coefficient_eq_fourteen":["propext","Quot.sound"]}
    need(doc["axioms"]==expected_axioms,"Original Clock complete axiom audit")
    expected_target={"source_sha256":EXPECTED_IMPORTS[CLOCK][0],"object_sha256":EXPECTED_IMPORTS[CLOCK][1],
        "object_bytes":251744,"audit_source_sha256":"0d269683bddda9dc740fc6ba5c69994c0b7930bea479a95a804b5018ede65ae4",
        "axioms":expected_axioms,"status":"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"}
    need(doc["accepted_targets"]=={CLOCK:expected_target},"Original Clock accepted-target binding")
    records=doc["records"]
    need([r["stage"] for r in records]==["compile","replay","audit"],"Original Clock stage order")
    for r in records:
        need(r["module"]==CLOCK and r["status"]=="PASS" and r["exit_code"]==0 and
             r["timed_out"] is False and r["parent_reaped"] is True and r["process_group_gone"] is True,"Original Clock native outcome")
        need((r["source_sha256"],r["object_sha256"])==EXPECTED_IMPORTS[CLOCK] and r["object_bytes"]==251744 and
             r["audit_source_sha256"]==expected_target["audit_source_sha256"],"Original Clock source/object/audit identity")
        need(r["input_object_sha256"]==(None if r["stage"]=="compile" else EXPECTED_IMPORTS[CLOCK][1]),"Original Clock same-object binding")
    return True


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("packet","source-root","carrier-root","output"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--expected-inputs",required=True)
    parser.add_argument("--prepare-only",action="store_true")
    for name in ("lean","checker","runtime-receipt"):parser.add_argument("--"+name,type=Path)
    parser.add_argument("--expected-runtime-receipt")
    a=parser.parse_args()
    for k,v in vars(a).items():
        if isinstance(v,Path):setattr(a,k,Path(os.path.abspath(v)))
    out=a.output
    need(not out.exists() and not out.is_symlink() and all(not p.is_symlink() for p in out.parents) and
         all(not out.is_relative_to(p) for p in (a.packet,a.source_root,a.carrier_root)),"Fresh external output required")
    out.mkdir(parents=True);frozen={};carriers={}
    result={"status":"INPUT_BINDING","source_commit":SOURCE_COMMIT,"expected_endpoint_count":2,
            "old_dependency_builds":0,"old_dependency_replays":0,"native_proof_invocations":0,
            "records":[],"axioms":{},"accepted_targets":{},"errors":[],
            "scope":"Two dependent clock certificates; six new native stages only. Foundation and Clock are never built or replayed. P196 remains undecided."}
    try:
        def remember(path,raw):frozen[path]=sha(raw);return raw
        def snapshot():
            for path,digest in frozen.items():need(sha(read(path))==digest,"Bound file changed: "+str(path))
        raw=remember(a.packet/"inputs.json",read(a.packet/"inputs.json"))
        need(sha(raw)==a.expected_inputs,"Input manifest identity mismatch");control=js(raw)
        need(control["schema"]=="r93-archival-inputs-v1" and len(control["import_manifests"])==1,"Input scope mismatch")
        result["inputs_sha256"]=sha(raw);result["controller_sha256"]=sha(read(Path(__file__)))
        need(set(control["control_files"])=={"strict_gate.py","runtime_setup.sh","lean_source.py"},
             "Exact controller/runtime/policy bindings required")
        need(Path(__file__).resolve()==(a.packet/"strict_gate.py").resolve(),"Controller path mismatch")
        for name,binding in control["control_files"].items():
            path=a.packet/safe(name);remember(path,pin(read(path),binding))
        need(control["import_manifests"][0]["path"]=="accepted_inputs.json","Accepted manifest path mismatch")
        result["control_files"]=control["control_files"]
        write(out/"controls/inputs.json",raw);write(out/"controls/strict_gate.py",read(Path(__file__)))
        policy_path=a.packet/"lean_source.py";policy_raw=remember(policy_path,read(policy_path))
        need(sha(policy_raw)==POLICY_SHA,"Unchanged shared source policy required")
        write(out/"controls/lean_source.py",policy_raw)
        spec=importlib.util.spec_from_file_location("prior11_source_policy",policy_path)
        policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)
        total=0
        for name,row in control["carriers"].items():
            safe(name);archive=pin(read(a.carrier_root/safe(row["path"])),row)
            tar=tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz");inventory={}
            for item in tar:
                key=item.name
                while key.startswith("./"):key=key[2:]
                if item.isdir():key=key.rstrip("/")
                if not key and item.isdir():continue
                safe(key);need(key not in inventory and (item.isdir() or item.isfile()),"Unsafe/repeated tar member")
                total+=item.size;need(total<=512*1024**2 and len(inventory)<10000,"Carrier expansion limit")
                inventory[key]=item
            carriers[name]=(tar,inventory)
        evidence_written={}
        def input_file(row):
            if "path" in row:
                need("carrier" not in row and "member" not in row,"Ambiguous file reference")
                path=a.packet/safe(row["path"]);return pin(remember(path,read(path)),row)
            tar,inventory=carriers[row["carrier"]];item=inventory[safe(row["member"])]
            need(item.isfile(),"Referenced member is not regular")
            return pin(tar.extractfile(item).read(256*1024**2+1),row)
        imported={};original_receipt_seen=False;clock_receipt_seen=False
        for entry in control["import_manifests"]:
            path=a.packet/safe(entry["path"]);raw=pin(remember(path,read(path)),entry)
            write(out/"controls"/safe(entry["path"]),raw);manifest=js(raw)
            need(manifest["schema"]=="r93-accepted-imports-v1" and manifest["modules"],"Invalid import manifest")
            for row in manifest["modules"]:
                module=row["module"];need(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",module) is not None,"Invalid module")
                stem=module.replace(".","/")
                need(row["source"]["member"].endswith(stem+".lean") and row["object"]["member"].endswith(stem+".olean"),
                     "Module filename mismatch")
                source,obj=input_file(row["source"]),input_file(row["object"])
                trace=input_file(row["trace"]) if "trace" in row else None
                if trace is not None:
                    need(sha(TOOLCHAIN.encode()+obj+trace)==row["accepted_key"],"Original accepted key mismatch")
                need(row.get("evidence"),"Original acceptance evidence required");assertion_values=[]
                for evidence in row["evidence"]:
                    eraw=input_file(evidence["file"]);document=js(eraw)
                    original_receipt_seen=original_receipt(eraw) or original_receipt_seen
                    clock_receipt_seen=clock_receipt(eraw) or clock_receipt_seen
                    need(evidence["assertions"],"Empty evidence assertions")
                    for check in evidence["assertions"]:
                        value=pointer(document,check["pointer"])
                        need(type(value) is type(check["equals"]) and value==check["equals"],"Acceptance assertion mismatch")
                        assertion_values.append(value)
                    ep=out/"evidence"/(sha(eraw)+".json")
                    if ep not in evidence_written:write(ep,eraw);evidence_written[ep]=True
                identity=(sha(source),sha(obj),sha(trace) if trace is not None else None)
                if module in imported:need(imported[module]["identity"]==identity,"Conflicting accepted import")
                else:imported[module]={"source":source,"object":obj,"trace":trace,
                                      "identity":identity,"accepted_key":row.get("accepted_key")}
        need(set(imported)==set(EXPECTED_IMPORTS),"Exactly the accepted Foundation and Clock imports are required")
        need(original_receipt_seen,"Exact original Foundation canonical report was not bound")
        need(clock_receipt_seen,"Exact original Clock receipt was not bound")
        for module,expected in EXPECTED_IMPORTS.items():
            need(imported[module]["identity"][:2]==expected,"Frozen accepted source/object changed")
        need(imported[FOUNDATION]["identity"][2]==FOUNDATION_TRACE and
             imported[FOUNDATION]["accepted_key"]==FOUNDATION_KEY,"Original Foundation trace/key changed")
        need(imported[CLOCK]["trace"] is None and imported[CLOCK]["accepted_key"] is None,"No synthetic Clock trace or Lake key")
        result["original_receipt_git_blob"]=ORIGINAL_RECEIPT
        result["accepted_clock_receipt_git_blob"]=CLOCK_RECEIPT
        new={}
        for row in CANDIDATES:
            need(row["module"] not in imported,"Candidate cannot be reused as an accepted import")
            path=a.source_root/safe(row["source"]);src=pin(remember(path,read(path)),row)
            path=a.packet/safe(row["audit"]["path"]);audit=pin(remember(path,read(path)),row["audit"])
            for text in (src.decode("utf-8"),audit.decode("utf-8")):
                clean=policy.strip(text)
                need(not list(policy.banned_matches(clean)) and not list(policy.meta_matches(clean)),"Source-policy violation")
            need(re.findall(r"(?m)^#print axioms (\S+)\s*$",audit.decode())==row["endpoints"],"Audit endpoint mismatch")
            need(audit.decode().count("#check (")==len(row["endpoints"]),"Expected type count mismatch")
            need(list(policy.imports(audit.decode("utf-8")))==[row["module"]],"Audit must import exactly its target")
            new[row["module"]]={"source":src,"audit":audit}
        sources={n:r["source"] for n,r in imported.items()};sources.update({n:r["source"] for n,r in new.items()})
        work=out/"work";work.mkdir();external=set()
        for module,src in sources.items():
            for dep in policy.imports(src.decode("utf-8")):
                if dep.startswith("P196."):need(dep in sources,"Unbound P196 import: "+dep)
                else:
                    need(dep.split(".")[0] in {"Init","Std","Lean","Lake"},"Unexpected external import");external.add(dep)
            dest=work/(module.replace(".","/")+".lean");write(dest,src);remember(dest,src)
            if module in imported:
                for suffix,raw in ((".olean",imported[module]["object"]),(".trace",imported[module]["trace"])):
                    if raw is not None:
                        path=work/(module.replace(".","/")+suffix);write(path,raw);remember(path,raw)
        for row in CANDIDATES:
            path=out/safe(row["audit"]["path"]);write(path,new[row["module"]]["audit"]);remember(path,new[row["module"]]["audit"])
        result["imports"]={n:{"source_sha256":r["identity"][0],"object_sha256":r["identity"][1],
                              "trace_sha256":r["identity"][2],"accepted_key":r["accepted_key"]} for n,r in sorted(imported.items())}
        result["status"]="PREFLIGHT_INPUTS_BOUND";save(out/"result.json",result)
        if a.prepare_only:snapshot();return 0

        need(all((a.lean,a.checker,a.runtime_receipt,a.expected_runtime_receipt)),"Pinned runtime required")
        rr=remember(a.runtime_receipt,read(a.runtime_receipt))
        need(sha(rr)==a.expected_runtime_receipt,"Runtime receipt identity mismatch");rt=js(rr)
        need(rt["schema"]=="p196-hosted-pinned-runtime-v1" and rt["workflow_commit"]==SOURCE_COMMIT,
             "Runtime workflow binding mismatch")
        need(rt["install_provenance"]["release_tag"]=="v4.19.0" and
             rt["install_provenance"]["source_git_commit"]=="6caaee842e9495688c1567e78c0e68dbb96942aa" and
             rt["install_provenance"]["archive_bytes"]==343842845 and
             rt["install_provenance"]["actual_lean_version"]==
               "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
             "Official release metadata mismatch")
        lean_raw,checker_raw=read(a.lean),read(a.checker)
        need(sha(lean_raw)==LEAN_SHA==rt["lean_binary"]["sha256"],"Compiler identity mismatch")
        need(sha(checker_raw)==rt["checker_binary"]["sha256"] and rt["checker_source_commit"]==CHECKER_COMMIT and
             rt["install_provenance"]["archive_sha256"]==ARCHIVE_SHA,"Official runtime provenance mismatch")
        need(Path(rt["lean_binary"]["path"])==a.lean and Path(rt["checker_binary"]["path"])==a.checker,"Runtime path mismatch")
        remember(a.lean,lean_raw);remember(a.checker,checker_raw);toolchain=a.lean.parent.parent
        need(not (toolchain/"lib/lean/P196").exists(),"Runtime P196 shadowing")
        for dep in external:
            need((toolchain/"lib/lean"/(dep.replace(".","/")+".olean")).is_file(),"Missing external runtime import: "+dep)
        write(out/"controls/runtime-receipt.json",rr);result["runtime_receipt_sha256"]=sha(rr)
        env={k:os.environ[k] for k in ("HOME","USER","LANG","TMPDIR") if k in os.environ}
        env.update(PATH=str(toolchain/"bin")+os.pathsep+os.defpath,LEAN_PATH=str(work),LEAN_SYSROOT=str(toolchain),LEAN_NUM_THREADS="1")
        for row in CANDIDATES:
            module=row["module"];src=work/(module.replace(".","/")+".lean");obj=src.with_suffix(".olean")
            audit=out/safe(row["audit"]["path"])
            for stage in ("compile","replay","audit"):
                snapshot();need(stage!="compile" or not obj.exists(),"Candidate object must be fresh")
                command=([str(a.lean),"-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false","-j1","-o",str(obj),str(src)] if stage=="compile" else
                         [str(a.checker),"-v",module] if stage=="replay" else
                         [str(a.lean),"-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false","-j1",str(audit)])
                before=sha(read(obj)) if obj.exists() else None
                log=out/(module.rsplit(".",1)[1]+"-"+stage+".log")
                result["status"]="RUNNING_"+stage.upper();result["pending"]={"module":module,"command":command,"log":log.name}
                save(out/"result.json",result)
                rec=native(command,work,env,log)
                rec.update(module=module,stage=stage,source_sha256=row["sha256"],
                           audit_source_sha256=row["audit"]["sha256"],input_object_sha256=before)
                result["native_proof_invocations"]+=1
                if obj.exists():rec.update(object_sha256=sha(read(obj)),object_bytes=obj.stat().st_size)
                result["records"].append(rec);save(out/"result.json",result);snapshot()
                need(rec["status"]=="PASS","Native stage failed: "+module+":"+stage)
                need(obj.is_file(),"Missing candidate object")
                if stage=="compile":remember(obj,read(obj))
                else:need(rec["object_sha256"]==before,"Candidate object changed")
                text=read(log).decode("utf-8")
                if stage=="replay":
                    need(re.findall(r"(?m)^replaying\s+(\S+)\s*$",text)==[module],"Official replay marker mismatch")
                if stage=="audit":
                    found={}
                    for ep,axioms in AX.findall(text.replace("\n "," ")):
                        need(ep not in found,"Repeated axiom result")
                        found[ep]=[x.strip() for x in axioms.split(",") if x.strip()]
                    need(set(found)==set(row["endpoints"]),"Missing or extra imported axiom result")
                    need(all(set(v)<=ALLOWED for v in found.values()),"Unapproved axiom")
                    result["axioms"].update(found)
                    result["accepted_targets"][module]={
                        "source_sha256":row["sha256"],"object_sha256":rec["object_sha256"],
                        "object_bytes":rec["object_bytes"],"audit_source_sha256":row["audit"]["sha256"],
                        "axioms":found,"status":"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"}
                save(out/"result.json",result)
        snapshot();need(result["native_proof_invocations"]==6 and len(result["axioms"])==2 and
                        set(result["accepted_targets"])=={r["module"] for r in CANDIDATES},"Incomplete gate scope")
        result.pop("pending",None);result["status"]="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"
        save(out/"result.json",result);return 0
    except BaseException as error:
        result["status"]="FAILED";result["errors"].append({"type":type(error).__name__,"message":str(error)})
        save(out/"result.json",result);print(type(error).__name__+": "+str(error),file=sys.stderr,flush=True);return 1
    finally:
        for tar,_ in carriers.values():tar.close()
if __name__=="__main__":raise SystemExit(main())
