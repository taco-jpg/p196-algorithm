#!/usr/bin/env python3
"""Archival two-module strict gate; never builds or replays accepted imports."""
import argparse,hashlib,importlib.util,io,json,os,re,resource,signal,stat,subprocess,sys,tarfile,time
from pathlib import Path,PurePosixPath
SOURCE_COMMIT=os.environ["GITHUB_SHA"]
RESUME_FILES=json.loads(r'''{"r93-evidence/gate/result.json":{"bytes":8375,"sha256":"e36359f781b33d40161b7f38960df6a89e1a6513d6b55d28e4cf19b2a795e562"},"r93-evidence/gate/TenEightTenAncestry-compile.log":{"bytes":1035,"sha256":"5f37d1ac488a6bc5d29e24484863f56926b2ef9d6deaf6c407d39ebcc5948dcf"},"r93-evidence/gate/TenEightTenAncestry-replay.log":{"bytes":63,"sha256":"eac557aa5aa6a71b16d3cdfe8c49af7809eaf1b30a04556468c41d8d27277368"},"r93-evidence/gate/TenEightTenAncestry-audit.log":{"bytes":6684,"sha256":"d784e2bc985efa077f18b19166e0546bef9f2074e5fef0b79e10b42df9d6e5da"},"r93-evidence/gate/work/P196/Actual196NongrowthAdjacency/TenEightTenAncestry.lean":{"bytes":12665,"sha256":"879d22869cf113f8a4cce403b429af35d529d4c3cebcdb585f5b1bdb8d49646a"},"r93-evidence/gate/work/P196/Actual196NongrowthAdjacency/TenEightTenAncestry.olean":{"bytes":836728,"sha256":"35d976399cf96052ae9bc86308921428b644da37f7053ad7f4b90fd0994d14e2"},"r93-evidence/gate/controls/runtime-receipt.json":{"bytes":1152,"sha256":"35e6bae6955d224c565cf07bc48723e35440d6c26c3386de1db3ddfde90ee4b3"},"r93-evidence/source-binding.json":{"bytes":319,"sha256":"78eca02f1e593ce994b90b41b6c68b1d41577b70c3af7156750cced157121ea2"},"r93-evidence/gate/controls/strict_gate.py":{"bytes":18770,"sha256":"5c58d007787c9dde725dc8c1142092853291245d32269c0e286a14ee32e2afac"}}''')
TOOLCHAIN="leanprover/lean4:v4.19.0"
LEAN_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
ARCHIVE_SHA="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
POLICY_SHA="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
AX=re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",re.M)
ALLOWED={"propext","Classical.choice","Quot.sound"}
CANDIDATES=json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.TenEightTenAncestry","source":"research/checkpoints/serotine93-ten-eight-ten-ancestry/sources/TenEightTenAncestry.lean.txt","sha256":"879d22869cf113f8a4cce403b429af35d529d4c3cebcdb585f5b1bdb8d49646a","bytes":12665,"audit":{"path":"audits/Ancestry.lean","sha256":"d56a97f954b3a6771511426ba5db62b94d6fe273d532f20188d176d5f7c4cc86","bytes":3147},"endpoints":["P196.Actual196NongrowthAdjacency.TenEightTenAncestry.ten_eight_ten_nongrowth_inverse","P196.Actual196NongrowthAdjacency.TenEightTenAncestry.five_four_five_inverse","P196.Actual196NongrowthAdjacency.TenEightTenAncestry.two_twelve_two_inverse","P196.Actual196NongrowthAdjacency.TenEightTenAncestry.no_nongrowth_fourth_step","P196.Actual196NongrowthAdjacency.TenEightTenAncestry.numeric_fourth_step_nongrowth_no_prefix","P196.Actual196NongrowthAdjacency.TenEightTenAncestry.numeric_after_four_nongrowth_no_prefix","P196.Actual196NongrowthAdjacency.TenEightTenAncestry.actual196_after_four_nongrowth_no_prefix"]},{"module":"P196.Actual196NongrowthAdjacency.TenEightTenGrowth","source":"research/checkpoints/serotine93-ten-eight-ten-ancestry/sources/TenEightTenGrowth.lean.txt","sha256":"dea0b8a83a0e4fda9a4aafda2344bf11b1da3a614f3b4fbcbce22016090a0352","bytes":8741,"audit":{"path":"audits/Growth.lean","sha256":"2e9fcc7efd0b67c5977f9878cec4c9fc66ed2eb97b228743def1321c6d61663c","bytes":3229},"endpoints":["P196.Actual196NongrowthAdjacency.TenEightTenGrowth.growth_inverse","P196.Actual196NongrowthAdjacency.TenEightTenGrowth.previous_growth","P196.Actual196NongrowthAdjacency.TenEightTenGrowth.canonical_two_step_growth","P196.Actual196NongrowthAdjacency.TenEightTenGrowth.numeric_after_four_two_growth","P196.Actual196NongrowthAdjacency.TenEightTenGrowth.actual196_after_four_two_growth"]}]''')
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
    result={"status":"INPUT_BINDING","source_commit":SOURCE_COMMIT,"expected_endpoint_count":12,
            "old_dependency_builds":0,"old_dependency_replays":0,"native_proof_invocations":0,
            "records":[],"axioms":{},"errors":[],
            "scope":"Archival two-module verification; no active-tree, canonical-ledger, or P196 verdict."}
    try:
        def remember(path,raw):frozen[path]=sha(raw);return raw
        def snapshot():
            for path,digest in frozen.items():need(sha(read(path))==digest,"Bound file changed: "+str(path))
        raw=remember(a.packet/"inputs.json",read(a.packet/"inputs.json"))
        need(sha(raw)==a.expected_inputs,"Input manifest identity mismatch");control=js(raw)
        need(control["schema"]=="r93-archival-inputs-v1" and len(control["import_manifests"])==3,"Input scope mismatch")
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
        imported={}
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
        need(len(imported)==7,"Exactly seven accepted imports required")
        incoming="P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"
        need(imported[incoming]["identity"][0]=="f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6",
             "Frozen incoming-prefix source changed")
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
        resumed=False
        if "resume" in control:
            resume=control["resume"]
            need(resume["schema"]=="r93-core-compile-replay-continuation-v1","Wrong continuation schema")
            carrier=resume["carrier"];carrier_row=control["carriers"][carrier]
            need(carrier_row["bytes"]==20260998 and
                 carrier_row["sha256"]=="a91eec31989a482799ffd557313e2ffff978eb42a222013443cf01ff5e099158",
                 "Wrong original run2 evidence carrier")
            prior={}
            for name,expected in RESUME_FILES.items():
                prior[name]=input_file(dict(expected,carrier=carrier,member=name))
                destination=out/"continuation"/safe(name)
                write(destination,prior[name]);remember(destination,prior[name])
            prefix="r93-evidence/gate/"
            original=js(prior[prefix+"result.json"])
            old_runtime=js(prior[prefix+"controls/runtime-receipt.json"])
            binding=js(prior["r93-evidence/source-binding.json"])
            origin="51c5ea61abce656d8f482b7d5901791e05076706"
            need(original["status"]=="FAILED" and original["source_commit"]==origin
                 and original["native_proof_invocations"]==3 and len(original["records"])==3,
                 "Original result is not the exact failed-audit continuation point")
            need(original["imports"]==result["imports"],"Original/current dependency identities differ")
            need(original["old_dependency_builds"]==original["old_dependency_replays"]==0,
                 "Unexpected original dependency execution")
            need(binding["workflow_commit"]==origin and str(binding["workflow_run_id"])=="51662153501"
                 and binding["inputs_sha256"]==original["inputs_sha256"],"Original workflow binding mismatch")
            need(old_runtime["workflow_commit"]==origin and str(old_runtime["workflow_run_id"])=="51662153501"
                 and old_runtime["lean_binary"]["sha256"]==LEAN_SHA
                 and old_runtime["checker_source_commit"]==CHECKER_COMMIT
                 and old_runtime["install_provenance"]["archive_sha256"]==ARCHIVE_SHA,
                 "Original runtime provenance mismatch")
            need(sha(prior[prefix+"controls/runtime-receipt.json"])==original["runtime_receipt_sha256"]
                 and sha(prior[prefix+"controls/strict_gate.py"])==original["controller_sha256"],
                 "Original controls differ from recorded identities")
            core=CANDIDATES[0];module=core["module"];stem=module.replace(".","/")
            old_source=prior[prefix+"work/"+stem+".lean"]
            old_object=prior[prefix+"work/"+stem+".olean"]
            need(old_source==new[module]["source"] and sha(old_source)==core["sha256"],"Core source changed")
            need(sha(old_object)=="35d976399cf96052ae9bc86308921428b644da37f7053ad7f4b90fd0994d14e2"
                 and len(old_object)==836728,"Core object identity mismatch")
            for index,stage in enumerate(("compile","replay","audit")):
                rec=original["records"][index]
                need(rec["module"]==module and rec["stage"]==stage and rec["source_sha256"]==core["sha256"]
                     and rec["object_sha256"]==sha(old_object) and rec["object_bytes"]==len(old_object),
                     "Original stage/source/object mismatch")
                need(rec["timed_out"] is False and rec["parent_reaped"] is True and rec["process_group_gone"] is True,
                     "Original stage did not finish cleanly")
                need(rec["status"]==("FAIL" if stage=="audit" else "PASS")
                     and rec["exit_code"]==(1 if stage=="audit" else 0),"Original stage outcome mismatch")
                need(rec["input_object_sha256"]==(None if stage=="compile" else sha(old_object)),
                     "Original replay/audit object differs")
                need(rec["log"]=="TenEightTenAncestry-"+stage+".log","Original log filename mismatch")
                raw_log=prior[prefix+rec["log"]]
                need(sha(raw_log)==rec["log_sha256"] and len(raw_log)==rec["log_bytes"],"Original raw log mismatch")
                need(rec["LEAN_NUM_THREADS"]=="1" and rec["LEAN_PATH"]==rec["cwd"],"Original Lean environment mismatch")
            compiled,replayed,failed=original["records"]
            old_work=Path(compiled["cwd"]);old_obj=old_work/(stem+".olean");old_src=old_work/(stem+".lean")
            need(compiled["command"]==[old_runtime["lean_binary"]["path"],"-DwarningAsError=true",
                 "-DautoImplicit=false","-DElab.async=false","-j1","-o",str(old_obj),str(old_src)],
                 "Original compile was not the strict bound command")
            need(replayed["command"]==[old_runtime["checker_binary"]["path"],"-v",module]
                 and replayed["cwd"]==compiled["cwd"],"Original replay command mismatch")
            replay_text=prior[prefix+"TenEightTenAncestry-replay.log"].decode("utf-8")
            need(re.findall(r"(?m)^replaying\s+(\S+)\s*$",replay_text)==[module],"Original official replay marker mismatch")
            destination=work/(stem+".olean");write(destination,old_object);remember(destination,old_object)
            result["resume"]={"status":"CORE_COMPILE_REPLAY_BOUND_AUDIT_PENDING","origin_run_id":"51662153501",
                              "origin_source_commit":origin,"origin_evidence_commit":"b16ee511e60dc25279dbf98ef7a023dbfb436089",
                              "original_result_sha256":sha(prior[prefix+"result.json"]),
                              "reused_records":original["records"][:2],"prior_failed_audit":failed,
                              "reused_native_stage_count":2}
            resumed=True
        result["expected_new_native_proof_invocations"]=4 if resumed else 6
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
            for stage in (("audit",) if resumed and module==CANDIDATES[0]["module"] else ("compile","replay","audit")):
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
                    if resumed and module==CANDIDATES[0]["module"]:
                        result["resume"]["status"]="CORE_TYPED_AUDIT_PASS_AFTER_REUSED_COMPILE_REPLAY"
                save(out/"result.json",result)
        snapshot();need(result["native_proof_invocations"]==result["expected_new_native_proof_invocations"]
                        and len(result["axioms"])==12,"Incomplete gate scope")
        expected_stages=[(r["module"],s) for r in CANDIDATES for s in
                         (("audit",) if resumed and r["module"]==CANDIDATES[0]["module"] else ("compile","replay","audit"))]
        need([(r["module"],r["stage"]) for r in result["records"]]==expected_stages
             and all(r["status"]=="PASS" for r in result["records"]),"Unexpected continuation stage sequence")
        result.pop("pending",None);result["status"]="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS"
        save(out/"result.json",result);return 0
    except BaseException as error:
        result["status"]="FAILED";result["errors"].append({"type":type(error).__name__,"message":str(error)})
        save(out/"result.json",result);print(type(error).__name__+": "+str(error),file=sys.stderr,flush=True);return 1
    finally:
        for tar,_ in carriers.values():tar.close()
if __name__=="__main__":raise SystemExit(main())
