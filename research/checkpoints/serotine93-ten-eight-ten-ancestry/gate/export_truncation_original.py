#!/usr/bin/env python3
"""Export three original accepted modules from one exact cache; execute no Lean."""
import argparse,hashlib,json,os,re,stat,subprocess,sys
from pathlib import Path,PurePosixPath

SOURCE_COMMIT="92af573a93dc23479019fd189ca711318fb086a1"
MODULES=("P196.Agent104P620Witness.PrefixInverse",
         "P196.Agent104P620Witness.PrefixCertificate",
         "P196.PrefixTruncation.Truncation")
CACHE_KEY="lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-92af573a93dc23479019fd189ca711318fb086a1-51571338698-1"
OWNED_BRANCH="research/serotine93-ten-eight-ten-archive-verify-20261224"
MAX_FILE=32*1024**2
MAX_TREE=64*1024**2

def need(ok,message):
    if not ok:raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def unique(pairs):
    result={}
    for key,value in pairs:
        need(key not in result,"Repeated JSON key")
        result[key]=value
    return result

def document(raw):
    return json.loads(raw.decode("utf-8"),object_pairs_hook=unique)

def safe(name):
    need(isinstance(name,str) and name and "\x00" not in name and ":" not in name,"Invalid relative path")
    p=PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in name and str(p)==name,"Unsafe relative path")
    return name

def read_regular(path):
    path=Path(os.path.abspath(path))
    need(all(not p.is_symlink() for p in (path,*path.parents)),"Symlink input")
    with path.open("rb") as stream:
        before=os.fstat(stream.fileno())
        need(stat.S_ISREG(before.st_mode) and 0<=before.st_size<=MAX_FILE,"Invalid input file")
        raw=stream.read(MAX_FILE+1)
        after=os.fstat(stream.fileno())
    need(len(raw)==before.st_size==after.st_size and before.st_ino==after.st_ino,"Input changed during read")
    return raw

def pin(raw,row):
    need(type(row["bytes"]) is int and len(raw)==row["bytes"],"Byte count mismatch")
    need(re.fullmatch(r"[0-9a-f]{64}",row["sha256"]) is not None and digest(raw)==row["sha256"],"SHA256 mismatch")
    return raw

def metadata(raw):
    return {"bytes":len(raw),"sha256":digest(raw)}

def encode(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()

def save(path,value):
    temp=path.with_name(path.name+".pending")
    temp.write_bytes(encode(value))
    os.replace(temp,path)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("packet","repo-root","output","restore-receipt"):
        parser.add_argument("--"+key,type=Path,required=True)
    parser.add_argument("--expected-plan",required=True)
    parser.add_argument("--expected-exporter",required=True)
    args=parser.parse_args()
    for key,value in vars(args).items():
        if isinstance(value,Path):setattr(args,key,Path(os.path.abspath(value)))
    repo,packet,out=args.repo_root,args.packet,args.output
    need(out==Path(os.path.abspath(os.environ["RUNNER_TEMP"]))/"r93-evidence"/"truncation-original-export",
         "Fixed isolated export directory required")
    need(not out.exists() and not out.is_symlink() and not out.is_relative_to(repo),"Fresh external export directory required")
    out.mkdir(parents=True)
    result={"schema":"r93-original-object-custody-result-v1","status":"INPUT_BINDING",
            "workflow_source_commit":os.environ.get("GITHUB_SHA"),
            "original_accepted_source_commit":SOURCE_COMMIT,
            "native_proof_invocations":0,"old_dependency_builds":0,"old_dependency_replays":0,
            "fresh_common_context_acceptance":False,"modules":[],"errors":[],
            "p196":"UNRESOLVED"}
    save(out/"result.json",result)
    bound={};absent=set();files={};total=0

    def remember(path,raw):
        path=Path(os.path.abspath(path))
        bound[path]=digest(raw)
        return raw

    def read_bound(path):
        return remember(path,read_regular(path))

    def git(*arguments):
        # Every call is a fixed Git read. There is no build, compiler or checker call.
        return subprocess.check_output(["git","-C",str(repo),*arguments],stderr=subprocess.PIPE,timeout=180)

    def git_file(commit,row):
        need(re.fullmatch(r"[0-9a-f]{40}",commit) is not None,"Immutable original commit required")
        path=safe(row["path"])
        expression=commit+":"+path
        need(git("rev-parse",expression).decode().strip()==row["git_blob"],"Original Git blob mismatch")
        return pin(git("show",expression),row)

    def put(name,raw):
        nonlocal total
        name=safe(name)
        need(name not in files and len(raw)<=MAX_FILE,"Repeated or oversized export file")
        total+=len(raw)
        need(total<=MAX_TREE,"Selected export exceeds finite size limit")
        path=out/name
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as stream:stream.write(raw)
        files[name]=metadata(raw)
        return files[name]

    def carrier_file(name):
        return {"carrier":"Truncation92af",
                "member":"r93-evidence/truncation-original-export/"+name,**files[name]}

    def snapshot():
        for path,sha in bound.items():
            need(digest(read_regular(path))==sha,"Bound original file changed")
        for path in absent:
            need(not os.path.lexists(path),"Originally absent trace appeared")

    try:
        need(os.environ.get("GITHUB_REF_NAME")==OWNED_BRANCH and
             os.environ.get("GITHUB_REF")=="refs/heads/"+OWNED_BRANCH,"Owned serial branch required")
        candidate=os.environ.get("GITHUB_SHA","")
        need(re.fullmatch(r"[0-9a-f]{40}",candidate) is not None and
             git("rev-parse","HEAD").decode().strip()==candidate,"Immutable candidate checkout required")
        self_raw=read_bound(Path(__file__))
        need(digest(self_raw)==args.expected_exporter,"Exporter identity mismatch")
        plan_raw=read_bound(packet/"truncation-original-export-plan.json")
        need(digest(plan_raw)==args.expected_plan,"Export plan identity mismatch")
        plan=document(plan_raw)
        need(plan["schema"]=="r93-original-truncation-reuse-export-v1" and
             plan["source_commit"]==SOURCE_COMMIT,"Original acceptance scope mismatch")
        need(tuple(row["module"] for row in plan["modules"])==MODULES,"Exactly three selected original modules required")
        need(plan["cache"]["key"]==CACHE_KEY and plan["cache"]["path"]=="lean/.lake" and
             plan["cache"]["ledger_path"]=="lean/.lake/kernel-replay-ok.json" and
             plan["cache"]["restore_keys"]==[] and
             plan["cache"]["source_build_fallback"] is False and
             plan["cache"]["exact_hit_required"] is True,"Exact original cache scope required")
        need(plan["owned_branch"]==OWNED_BRANCH and plan["carrier_name"]=="Truncation92af" and
             plan["archive_member_prefix"]=="r93-evidence/truncation-original-export" and
             plan["output_name"]=="truncation-original-export","Export location scope mismatch")
        need(plan["limits"]=={"individual_file_bytes":MAX_FILE,"exported_tree_bytes":MAX_TREE},"Fixed export limits required")
        restore_raw=read_bound(args.restore_receipt)
        restore=document(restore_raw)
        need(restore["cache_outcome"]=="success" and restore["cache_hit"]=="true" and
             restore["cache_primary_key"]==CACHE_KEY and restore["cache_matched_key"]==CACHE_KEY and
             restore["requested_key"]==CACHE_KEY and restore["restore_keys"]==[] and
             restore["action"]==plan["cache"]["restore_action"],"Exact successful original cache restoration required")
        need(restore["workflow_source_commit"]==candidate,"Restoration receipt belongs to another candidate")
        cache=repo/"lean"/".lake"
        need(cache.is_dir() and all(not p.is_symlink() for p in (cache,*cache.parents)),"Original cache directory missing or linked")
        need(git("cat-file","-t",SOURCE_COMMIT).decode().strip()=="commit","Original source commit missing")

        report_path=repo/safe(plan["report"]["repository_path"])
        need(git("rev-parse",candidate+":"+plan["report"]["repository_path"]).decode().strip()==plan["report"]["git_blob"],
             "Original report Git identity mismatch")
        report_raw=pin(read_bound(report_path),plan["report"])
        report=document(report_raw)
        need(report["status"]=="passed" and report["errors"]==[] and report["source_commit"]==SOURCE_COMMIT and
             report["phases"]["kernel_replay"]["status"]=="passed","Original full verification is not accepted")
        originals={name:git_file(SOURCE_COMMIT,row) for name,row in plan["original_files"].items()}
        need(set(originals)=={"toolchain","verifier","workflow"},"Exact original provenance files required")
        toolchain=originals["toolchain"].decode("utf-8").strip()
        need(toolchain==plan["toolchain"]==report["toolchain"]=="leanprover/lean4:v4.19.0","Original toolchain mismatch")
        need(digest(originals["verifier"])==report["verification_script_sha256"],"Original key algorithm source mismatch")
        original_axioms=report["endpoint_audits"]["PrefixTruncation"]["observed_axioms"]
        for theorem,axioms in plan["original_truncation_axioms"].items():
            need(original_axioms[theorem]==axioms,"Original endpoint evidence mismatch")

        prior=plan["prior54"]
        prior_raw=git_file(prior["commit"],prior)
        prior_report=document(prior_raw)
        need(prior_report["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS" and
             prior_report["source_commit"]==prior["source_commit"] and prior_report["errors"]==[],
             "Original54 receipt is not accepted")
        need(set(prior_report["imports"])==set(MODULES[:2]),"Original54 prefix import scope changed")
        need(len(prior_report["records"])==3 and
             all(row["stage"]==stage and row["status"]=="PASS" and row["exit_code"]==0
                 for row,stage in zip(prior_report["records"],("compile","replay","audit"))),
             "Original54 stage evidence mismatch")
        ledger_path=repo/safe(plan["cache"]["ledger_path"])
        ledger_raw=read_bound(ledger_path)
        ledger=document(ledger_raw)
        need(isinstance(ledger,dict),"Original replay ledger must be an object")

        put("provenance/original-92af-verification.json",report_raw)
        put("provenance/original-kernel-replay-ok.json",ledger_raw)
        put("provenance/original-verify.py",originals["verifier"])
        put("provenance/original-lean-toolchain",originals["toolchain"])
        put("provenance/original-verify-workflow.yml",originals["workflow"])
        put("provenance/original-sixth54-result.json",prior_raw)
        put("provenance/cache-restore.json",restore_raw)
        manifest={"schema":"r93-accepted-imports-v1","modules":[]}
        for index,row in enumerate(plan["modules"]):
            module=row["module"]
            stem=module.replace(".","/")
            need(row["source"]["path"]=="lean/"+stem+".lean","Original source path mismatch")
            source=git_file(SOURCE_COMMIT,row["source"])
            need(digest(source)==report["source_modules_sha256"][module],"Original source report binding mismatch")
            imports=re.findall(r"(?m)^import[ \t]+(\S+)[ \t]*$",source.decode("utf-8"))
            need(imports==row["imports"] and
                 all(not dep.startswith("P196.") or dep in MODULES for dep in imports),
                 "Exact original three-module source closure changed")
            object_path=cache/"build"/"lib"/"lean"/(stem+".olean")
            trace_path=object_path.with_suffix(".trace")
            obj=read_bound(object_path)
            trace=read_bound(trace_path) if os.path.lexists(trace_path) else None
            if trace is None:absent.add(trace_path)
            key_hash=hashlib.sha256(toolchain.encode())
            key_hash.update(obj)
            if trace is not None:key_hash.update(trace)
            actual_key=key_hash.hexdigest()
            need(actual_key==row["accepted_key"]==report["phases"]["kernel_replay"]["accepted_module_keys"][module]==ledger.get(module),
                 "Original selected object/trace acceptance key mismatch")
            if index<2:
                pin(obj,row["expected_object"])
                need(trace is not None and row["trace_policy"]=="required_original54_identity","Original prefix trace required")
                pin(trace,row["expected_trace"])
                prior_identity=prior_report["imports"][module]
                need(prior_identity=={"source_sha256":digest(source),"object_sha256":digest(obj),
                                      "trace_sha256":digest(trace),"accepted_key":actual_key},
                     "Selected prefix bytes differ from accepted54 identities")
            else:
                need(row["expected_object"] is None and row["expected_trace"] is None and
                     row["trace_policy"]=="original_cache_presence_observed_and_key_bound",
                     "Unknown Truncation object/trace pins must not be invented in advance")
            source_name="actual-files/"+stem+".lean"
            object_name="actual-files/"+stem+".olean"
            trace_name="actual-files/"+stem+".trace"
            put(source_name,source);put(object_name,obj)
            if trace is not None:put(trace_name,trace)
            proof_entry={"module":module,"original_source_git_blob":row["source"]["git_blob"],
                         "source":carrier_file(source_name),"object":carrier_file(object_name),
                         "trace":carrier_file(trace_name) if trace is not None else None,
                         "trace_present":trace is not None,"original_accepted_key":actual_key,
                         "original_key_recomputed":True,"original_ledger_matches":True,
                         "original_report_matches":True,"matches_prior54_identity":index<2}
            result["modules"].append(proof_entry)
            import_entry={"module":module,"source":carrier_file(source_name),"object":carrier_file(object_name),
                          "accepted_key":actual_key,
                          "evidence":[{"file":carrier_file("provenance/original-92af-verification.json"),
                          "assertions":[{"pointer":"/status","equals":"passed"},
                           {"pointer":"/source_commit","equals":SOURCE_COMMIT},
                           {"pointer":"/phases/kernel_replay/status","equals":"passed"},
                           {"pointer":"/errors","equals":[]},
                           {"pointer":"/source_modules_sha256/"+module,"equals":digest(source)},
                           {"pointer":"/phases/kernel_replay/accepted_module_keys/"+module,"equals":actual_key}]}]}
            if trace is not None:import_entry["trace"]=carrier_file(trace_name)
            manifest["modules"].append(import_entry)
            save(out/"result.json",result)

        put("controls/export_truncation_original.py",self_raw)
        put("controls/truncation-original-export-plan.json",plan_raw)
        workflow_raw=read_bound(repo/safe(plan["workflow_path"]))
        put("controls/workflow.yml",workflow_raw)
        publisher_raw=read_bound(repo/safe(plan["persistence"]["path"]))
        need(digest(publisher_raw)==plan["persistence"]["sha256"],"Unchanged owned evidence publisher required")
        put("controls/persist_evidence.py",publisher_raw)
        put("accepted-imports.json",encode(manifest))
        snapshot()
        for name,expected in files.items():
            pin(read_regular(out/name),expected)
        result.update(status="ORIGINAL_ACCEPTED_OBJECTS_EXPORTED_WITHOUT_PROOF_EXECUTION",
                      original_cache_key=CACHE_KEY,original_toolchain=toolchain,
                      original_report=files["provenance/original-92af-verification.json"],
                      original_ledger=files["provenance/original-kernel-replay-ok.json"],
                      prior54_receipt=files["provenance/original-sixth54-result.json"],
                      original_truncation_axioms=plan["original_truncation_axioms"],
                      accepted_import_manifest=manifest,selected_file_inventory=files,
                      selected_file_bytes=total,selected_module_count=3,
                      export_plan_sha256=digest(plan_raw),exporter_sha256=digest(self_raw),
                      workflow_sha256=digest(workflow_raw),
                      acceptance_scope="Original accepted objects only. No new proof or shared-context replay was executed.")
        save(out/"result.json",result)
        inventory={**files,"result.json":metadata(read_regular(out/"result.json"))}
        need(sum(row["bytes"] for row in inventory.values())<=MAX_TREE,"Final export exceeds finite size limit")
        save(out/"SHA256SUMS.json",inventory)
        snapshot()
        print(json.dumps({"status":result["status"],"modules":3,"native_proof_invocations":0,
                          "result":metadata(read_regular(out/"result.json"))},sort_keys=True),flush=True)
        return 0
    except BaseException as error:
        result["status"]="FAILED_ORIGINAL_OBJECT_EXPORT"
        result["errors"].append({"type":type(error).__name__,"message":str(error)})
        save(out/"result.json",result)
        print(type(error).__name__+": "+str(error),file=sys.stderr,flush=True)
        return 1

if __name__=="__main__":
    raise SystemExit(main())
