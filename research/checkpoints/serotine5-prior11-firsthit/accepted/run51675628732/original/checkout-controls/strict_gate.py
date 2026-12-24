#!/usr/bin/env python3
"""Finite prior11 continuation: three accepted imports, two new modules, four endpoints."""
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
CANDIDATES=json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport","source":"research/checkpoints/serotine5-prior11-firsthit/source-packet/P196/Actual196NongrowthAdjacency/BoundedReverseProductTransport.lean.txt","sha256":"ba74c9ad7c0a85867d7d24156cf9fc43120c8e450afa4b5f347db5f2e2405b7e","bytes":2953,"audit":{"path":"audits/BoundedReverseProductTransport.lean","sha256":"66e1bf8f9bc77d20ed2d38e6d191f0f6a1c4b4c54627033c7533185d4ecba471","bytes":1900},"endpoints":["P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport.orbit_mul_of_reverse_product","P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport.palindrome_iff_of_reverse_product","P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport.first_hit_iff_of_reverse_product"]},{"module":"P196.Actual196NongrowthAdjacency.PriorElevenDivisibleActual196Boundary","source":"research/checkpoints/serotine5-prior11-firsthit/source-packet/P196/Actual196NongrowthAdjacency/PriorElevenDivisibleActual196Boundary.lean.txt","sha256":"45d871f5010274c51153002c64965ec1c99d39fd7068fa664a294f2103509224","bytes":2601,"audit":{"path":"audits/PriorElevenDivisibleActual196Boundary.lean","sha256":"cb32ab769e234b1b822dcb7da028ef0520698146d0eac23d139b84b105a21b63","bytes":439},"endpoints":["P196.Actual196NongrowthAdjacency.PriorElevenDivisibleActual196Boundary.witness_not_in_actual196_orbit"]}]''')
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
CONTROL="P196.Actual196NongrowthAdjacency.TenEightTenFirstHitControl"
DIVISIBLE="P196.Actual196NongrowthAdjacency.PriorElevenDivisibleFirstHitCounterexample"
DIVISIBLE_RECEIPT="423951edbf079d139a4b8b20adde13dbdb5befd8"
ORIGINAL_RECEIPT="d9b015e6b58fcb8f48b3b1677c2a6cbb1d71a4f7"
EXPECTED_IMPORTS={
 FOUNDATION:("ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
             "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"),
 CONTROL:("868e75ffea6bcc05405d21a0b2ab3f90c5abe75c7858167fafc3b235b15bcd5f",
          "d76d92737531e7400b3bbadf643c6508bcaf21875fdd92044a852c23a5f5aad8"),
 DIVISIBLE:("7fcc69350c58a5ecd5815086da16138cd6790729dda03dcfa7847e2d8985a5e1",
            "cd7b3c2306b446e175494d3efd32555a9f1f8c7426ac753a04280d11796edd5b")}
FOUNDATION_TRACE="9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea"
FOUNDATION_KEY="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"

def original_receipt(raw):
    blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if blob!=ORIGINAL_RECEIPT:return False
    doc=js(raw)
    need(doc["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS",
         "Original acceptance status mismatch")
    need(doc["source_commit"]=="e3db666bf83aaca3e7da4b6cb17d04968a7b1229" and
         doc["native_proof_invocations"]==3 and doc["expected_endpoint_count"]==4 and
         doc["old_dependency_builds"]==0 and doc["old_dependency_replays"]==0 and
         doc["errors"]==[],"Original acceptance scope mismatch")
    bound=doc["imports"][FOUNDATION]
    need((bound["source_sha256"],bound["object_sha256"])==EXPECTED_IMPORTS[FOUNDATION] and
         bound["trace_sha256"]==FOUNDATION_TRACE and bound["accepted_key"]==FOUNDATION_KEY,
         "Original Foundation binding mismatch")
    records=doc["records"]
    need([r["stage"] for r in records]==["compile","replay","audit"],"Original stage order mismatch")
    for r in records:
        need(r["module"]==CONTROL and r["status"]=="PASS" and r["exit_code"]==0 and
             r["timed_out"] is False and r["parent_reaped"] is True and
             r["process_group_gone"] is True,"Original native result mismatch")
        need((r["source_sha256"],r["object_sha256"])==EXPECTED_IMPORTS[CONTROL] and
             r["object_bytes"]==178576,"Original Control object binding mismatch")
        if r["stage"]!="compile":
            need(r["input_object_sha256"]==r["object_sha256"],"Original same-object binding mismatch")
    expected={CONTROL+"."+x for x in ("trace","canonical_clock","first_hit","late_prefix_and_postgrowth_word")}
    need(set(doc["axioms"])==expected and
         all(set(v)<=ALLOWED for v in doc["axioms"].values()),"Original axiom evidence mismatch")
    return True



def divisible_receipt(raw):
    blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if blob!=DIVISIBLE_RECEIPT:return False
    doc=js(raw)
    need(doc["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS" and
         doc["source_commit"]=="5ff8402188a34b0a00ea4d8a0f5868776bb6bab0" and
         doc["native_proof_invocations"]==6 and len(doc["records"])==6 and
         doc["expected_endpoint_count"]==4 and doc["old_dependency_builds"]==0 and
         doc["old_dependency_replays"]==0 and doc["errors"]==[],
         "Original Divisible producer acceptance mismatch")
    need(set(doc["imports"])=={FOUNDATION,CONTROL},"Original producer import scope mismatch")
    for module in (FOUNDATION,CONTROL):
        bound=doc["imports"][module]
        need((bound["source_sha256"],bound["object_sha256"])==EXPECTED_IMPORTS[module],
             "Original producer passive import changed")
    foundation=doc["imports"][FOUNDATION]
    need(foundation["trace_sha256"]==FOUNDATION_TRACE and foundation["accepted_key"]==FOUNDATION_KEY,
         "Original producer Foundation trace/key changed")
    records=[r for r in doc["records"] if r["module"]==DIVISIBLE]
    need([r["stage"] for r in records]==["compile","replay","audit"],"Original Divisible stage order mismatch")
    for r in records:
        need(r["status"]=="PASS" and r["exit_code"]==0 and r["timed_out"] is False and
             r["parent_reaped"] is True and r["process_group_gone"] is True,
             "Original Divisible native result mismatch")
        need((r["source_sha256"],r["object_sha256"])==EXPECTED_IMPORTS[DIVISIBLE] and
             r["object_bytes"]==207560 and
             r["audit_source_sha256"]=="9feb561339ec1c24345dc2206df5e4e1cefe78f92c0f871263726977047c8d6e",
             "Original Divisible source/object/audit binding mismatch")
        if r["stage"]!="compile":
            need(r["input_object_sha256"]==r["object_sha256"],"Original Divisible same-object binding mismatch")
    target=doc["accepted_targets"][DIVISIBLE]
    endpoints={DIVISIBLE+"."+x for x in ("counterexample","not_eleven_divisible_universal_pullback")}
    need(target["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS" and
         (target["source_sha256"],target["object_sha256"])==EXPECTED_IMPORTS[DIVISIBLE] and
         target["object_bytes"]==207560 and
         target["audit_source_sha256"]=="9feb561339ec1c24345dc2206df5e4e1cefe78f92c0f871263726977047c8d6e" and
         set(target["axioms"])==endpoints and
         all(doc["axioms"].get(ep)==values and set(values)<=ALLOWED for ep,values in target["axioms"].items()),
         "Original Divisible accepted endpoint evidence mismatch")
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
    result={"status":"INPUT_BINDING","source_commit":SOURCE_COMMIT,"expected_endpoint_count":4,
            "old_dependency_builds":0,"old_dependency_replays":0,"native_proof_invocations":0,
            "records":[],"axioms":{},"accepted_targets":{},"errors":[],
            "scope":"Bounded reverse-product transport and actual196 witness boundary; six new native stages only. Three accepted imports are never built or replayed. P196 remains undecided."}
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
        imported={};original_receipt_seen=False;divisible_receipt_seen=False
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
                    divisible_receipt_seen=divisible_receipt(eraw) or divisible_receipt_seen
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
        need(set(imported)==set(EXPECTED_IMPORTS),"Exactly the three accepted imports are required")
        need(original_receipt_seen,"Exact original Control receipt was not bound")
        need(divisible_receipt_seen,"Exact original Divisible producer receipt was not bound")
        for module,expected in EXPECTED_IMPORTS.items():
            need(imported[module]["identity"][:2]==expected,"Frozen accepted source/object changed")
        need(imported[FOUNDATION]["identity"][2]==FOUNDATION_TRACE and
             imported[FOUNDATION]["accepted_key"]==FOUNDATION_KEY,"Original Foundation trace/key changed")
        for module in (CONTROL,DIVISIBLE):
            need(imported[module]["trace"] is None and imported[module]["accepted_key"] is None,
                 "Unexpected synthetic accepted cache record")
        result["original_receipt_git_blob"]=ORIGINAL_RECEIPT
        result["divisible_receipt_git_blob"]=DIVISIBLE_RECEIPT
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
        snapshot();need(result["native_proof_invocations"]==6 and len(result["axioms"])==4 and
                        set(result["accepted_targets"])=={r["module"] for r in CANDIDATES},"Incomplete gate scope")
        result.pop("pending",None);result["status"]="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"
        save(out/"result.json",result);return 0
    except BaseException as error:
        result["status"]="FAILED";result["errors"].append({"type":type(error).__name__,"message":str(error)})
        save(out/"result.json",result);print(type(error).__name__+": "+str(error),file=sys.stderr,flush=True);return 1
    finally:
        for tar,_ in carriers.values():tar.close()
if __name__=="__main__":raise SystemExit(main())
