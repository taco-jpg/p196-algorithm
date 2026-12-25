#!/usr/bin/env python3
"""Archival three-module strict gate; never builds or replays accepted imports."""
import argparse,hashlib,importlib.util,io,json,os,re,resource,signal,stat,subprocess,sys,tarfile,time,zipfile
from pathlib import Path,PurePosixPath
SOURCE_COMMIT=os.environ["GITHUB_SHA"]
TOOLCHAIN="leanprover/lean4:v4.19.0"
LEAN_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
ARCHIVE_SHA="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
POLICY_SHA="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
AX=re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
ALLOWED={"propext","Classical.choice","Quot.sound"}
CANDIDATES=json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.TenEightTenCycleFrontierEscape","source":"research/checkpoints/serotine93-ten-eight-ten-ancestry/sources/TenEightTenCycleFrontierEscape.lean.txt","bytes":5882,"sha256":"e6f729a2b3f77ac781c07fc6fe0fdd7b2c5aa8243eae81d18ddef468ea07a6a1","audit":{"path":"audits/TenEightTenCycleFrontierEscape.lean","bytes":1057,"sha256":"a7f97927a468ebb8621d2b7b34f757504835de4d1e25bb1894142a51ba74317b"},"endpoints":["P196.Actual196NongrowthAdjacency.TenEightTenCycleFrontierEscape.eighteen_step_path_reaches_frontier"]},{"module":"P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExitExpansion","source":"research/checkpoints/serotine93-ten-eight-ten-ancestry/sources/TenEightTenFiveCycleExitExpansion.lean.txt","bytes":24739,"sha256":"05b223ba3a4e64a488866fd237b6ae7172da84a2ca94b430078fa47fbe285674","audit":{"path":"audits/TenEightTenFiveCycleExitExpansion.lean","bytes":10570,"sha256":"6e4590797269ee6a6a1878966a98ff43e81396c3a89f4152faff877fba169275"},"endpoints":["P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExitExpansion.new_rows_and_carry_ports","P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExitExpansion.terminal_exit_rank_zero"]},{"module":"P196.Actual196NongrowthAdjacency.TenEightTenExpandedFrontierEscape","source":"research/checkpoints/serotine93-ten-eight-ten-ancestry/sources/TenEightTenExpandedFrontierEscape.lean.txt","bytes":7177,"sha256":"b0ad352acc81102e00e2aa14a29a8fe32848697f19dcdab5a3919873411f7c3d","audit":{"path":"audits/TenEightTenExpandedFrontierEscape.lean","bytes":1652,"sha256":"1ece28415f2544e7b708a9d7832fab5d8c698179f939e3dc3302ccbcb58235a8"},"endpoints":["P196.Actual196NongrowthAdjacency.TenEightTenExpandedFrontierEscape.eighteen_step_path_reaches_expanded_frontier"]}]''')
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
    need(isinstance(name,str) and bool(name) and "\x00" not in name,"Empty or NUL path")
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
        except subprocess.TimeoutExpired:timeout=True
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
            "timed_out":timeout,"parent_reaped":True,"process_group_gone":gone,"seconds":time.monotonic()-start,
            "log":log.name,"log_sha256":sha(raw),"log_bytes":len(raw),
            "status":"PASS" if p.returncode==0 and not timeout and gone else "FAIL"}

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
    need(not out.exists() and not out.is_symlink() and
         all(not out.is_relative_to(p) for p in (a.packet,a.source_root,a.carrier_root)),"Fresh external output required")
    out.mkdir(parents=True);frozen={};carriers={}
    result={"status":"INPUT_BINDING","source_commit":SOURCE_COMMIT,"expected_endpoint_count":4,
            "old_dependency_builds":0,"old_dependency_replays":0,"native_proof_invocations":0,
            "records":[],"axioms":{},"errors":[],
            "scope":"Archival cycle-frontier bundle: five accepted imports, three ordered new modules, four endpoints, nine new native stages; P196 unresolved."}
    try:
        def remember(path,raw):frozen[path]=sha(raw);return raw
        def snapshot():
            for path,digest in frozen.items():need(sha(read(path))==digest,"Bound file changed: "+str(path))
        raw=remember(a.packet/"inputs.json",read(a.packet/"inputs.json"))
        need(sha(raw)==a.expected_inputs,"Input manifest identity mismatch");control=js(raw)
        need(control["schema"]=="r93-archival-inputs-v1" and len(control["import_manifests"])==1,"Input scope mismatch")
        result["inputs_sha256"]=sha(raw);result["controller_sha256"]=sha(read(Path(__file__)))
        write(out/"controls/inputs.json",raw);write(out/"controls/strict_gate.py",read(Path(__file__)))
        policy_path=a.packet/"lean_source.py";policy_raw=remember(policy_path,read(policy_path))
        need(sha(policy_raw)==POLICY_SHA,"Unchanged shared source policy required")
        write(out/"controls/lean_source.py",policy_raw)
        spec=importlib.util.spec_from_file_location("r93_source_policy",policy_path)
        policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)
        total=0
        for name,row in control["carriers"].items():
            safe(name);archive=pin(read(a.carrier_root/safe(row["path"])),row)
            fmt=row.get("format","tar.gz")
            need(fmt in {"tar.gz","zip"},"Unsupported carrier format")
            handle=(tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz") if fmt=="tar.gz" else
                    zipfile.ZipFile(io.BytesIO(archive),mode="r"))
            inventory={};carriers[name]=(handle,inventory,fmt)
            items=handle if fmt=="tar.gz" else handle.infolist()
            for item in items:
                if fmt=="tar.gz":
                    key=item.name;isdir=item.isdir();isfile=item.isfile();size=item.size
                    need(isdir or isfile,"Nonregular tar member")
                else:
                    key=item.filename;isdir=item.is_dir();size=item.file_size
                    mode=stat.S_IFMT(item.external_attr>>16)
                    need(item.orig_filename==key and not (item.flag_bits & 1),"NUL or encrypted ZIP member")
                    need(mode in ({0,stat.S_IFDIR} if isdir else {0,stat.S_IFREG}),"Nonregular ZIP member")
                    need(item.compress_type in {zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED},"Unsupported ZIP compression")
                while key.startswith("./"):key=key[2:]
                if isdir:key=key.rstrip("/")
                if not key and isdir:continue
                safe(key);need(key not in inventory,"Repeated carrier member")
                need(type(size) is int and 0<=size and (not isdir or size==0),"Invalid member size")
                total+=size;need(total<=512*1024**2 and len(inventory)<10000,"Carrier expansion limit")
                inventory[key]=item
        evidence_written={}
        def input_file(row):
            if "path" in row:
                need("carrier" not in row and "member" not in row,"Ambiguous file reference")
                path=a.packet/safe(row["path"]);return pin(remember(path,read(path)),row)
            handle,inventory,fmt=carriers[row["carrier"]];item=inventory[safe(row["member"])]
            if fmt=="tar.gz":
                need(item.isfile(),"Referenced member is not regular")
                size=item.size
            else:
                need(not item.is_dir(),"Referenced ZIP member is not regular")
                size=item.file_size
            need(size==row["bytes"] and size<=256*1024**2,"Referenced member size mismatch")
            stream=(handle.extractfile(item) if fmt=="tar.gz" else handle.open(item,"r"))
            with stream:
                return pin(stream.read(256*1024**2+1),row)
        imported={}
        for entry in control["import_manifests"]:
            path=a.packet/safe(entry["path"]);raw=pin(remember(path,read(path)),entry)
            write(out/"controls"/safe(entry["path"]),raw);manifest=js(raw)
            need(manifest["schema"]=="r93-accepted-imports-v1" and manifest["modules"],"Invalid import manifest")
            for row in manifest["modules"]:
                module=row["module"];need(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",module) is not None,"Invalid module")
                stem=module.replace(".","/")
                source_name=row["source"].get("member",row["source"].get("path"))
                object_name=row["object"].get("member",row["object"].get("path"))
                need(isinstance(source_name,str) and isinstance(object_name,str) and
                     source_name.endswith(stem+".lean") and object_name.endswith(stem+".olean"),
                     "Module filename mismatch")
                source,obj=input_file(row["source"]),input_file(row["object"])
                trace=input_file(row["trace"]) if "trace" in row else None
                if trace is not None:
                    need(sha(TOOLCHAIN.encode()+obj+trace)==row["accepted_key"],"Original accepted key mismatch")
                need(row.get("evidence"),"Original acceptance evidence required");assertion_values=[]
                for evidence in row["evidence"]:
                    eraw=input_file(evidence["file"]);document=js(eraw)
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
        expected_imports={"P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.PrefixCertificate","P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift","P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExits","P196.PrefixTruncation.Truncation"}
        need(set(imported)==expected_imports,"Exactly five accepted cycle-frontier imports required")
        for module,source_sha,object_sha,trace_sha,accepted_key in (
            ("P196.Agent104P620Witness.PrefixInverse","0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e","d779a5706f135900b3e3020bfa39db83b1a95714706f1433af64befa24ed95cc","72eeecb87d084a2c3d7bd2158643fdc8a50019a8cc3fc5387d51305f02124389","aad7008aab415789415c78eda6a656eae79acb4a4727cda7b91bc15cbd95f963"),
            ("P196.Agent104P620Witness.PrefixCertificate","2b125b95c61604da41821eee4e58ce9a50f4039a7e43117a42194e6560adfca9","3e3da072918e47138b09d3844b06d6d8945620805b5516a47c3ccdc1bcc11278","96393d7016d24c7c55325d32040f1747770d4fe8d5602702fd22687c5af28f5f","46775de1b3a2808ee09a9c38b828558be619af62528c10491f20cfbb24f92be9")):
            need(imported[module]["identity"]==(source_sha,object_sha,trace_sha) and
                 imported[module]["accepted_key"]==accepted_key,
                 "Original accepted prefix source/object/trace/key changed")
        lift="P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift"
        need(imported[lift]["identity"]==("3ec8832f2ca6761a60c5046f6c1397754b3f2dfc1f8dc3ee11cfd5f56e0bdc36","bddd31477e763eb5d796cf9f5a81930d1c56bfa48629fb1eb7f3e4b2b0c2e820",None) and
             imported[lift]["accepted_key"] is None,
             "Original accepted SixthLift54 source/object/receipt identity changed")
        for module,source_sha,object_sha in (
            ("P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleExits","b443a8a68f7091efa33793600c1f5b4f71e9f64e527b9d2d79bfaabce0605bf7","f8284f674c4d132afbfa0c49964af34b984d3aeb381ea31ffccbb59504c3525c"),
            ("P196.PrefixTruncation.Truncation","963b7ea5299508ad711575b83462a7cf3dd7932165608770d5741578d5eeda59","674230ff59004a0c9f65fef1ebcddc1681ce5a08f8c62101cf39f5d6accd7a18")):
            need(imported[module]["identity"]==(source_sha,object_sha,None) and
                 imported[module]["accepted_key"] is None,
                 "Actual Cycle64 or restored Truncation66 receipt identity changed")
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
                save(out/"result.json",result)
        snapshot();need(result["native_proof_invocations"]==9 and len(result["axioms"])==4,"Incomplete gate scope")
        result.pop("pending",None);result["status"]="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"
        save(out/"result.json",result);return 0
    except BaseException as error:
        result["status"]="FAILED";result["errors"].append({"type":type(error).__name__,"message":str(error)})
        save(out/"result.json",result);print(type(error).__name__+": "+str(error),file=sys.stderr,flush=True);return 1
    finally:
        for handle,_,_ in carriers.values():handle.close()
if __name__=="__main__":raise SystemExit(main())
