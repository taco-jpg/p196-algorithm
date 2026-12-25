#!/usr/bin/env python3
"""One inactive-by-default cold verification of the original eleven modules.
No cache restore/save, remote ref update, publication, retry, or ledger synthesis.
Only the temporary registry selector is added to an isolated historical checkout.
"""
import argparse,gzip,hashlib,importlib.util,json,os,re,shutil,stat,subprocess,sys,traceback
from pathlib import Path
from cache_import import need,sha,file_sha,member,checked,write_json,replay_key,merged_registry
from process_capture import run_once

PACKET=Path(__file__).resolve().parent
PROFILE_PATH=PACKET/"PROFILE.json"
PROFILE=json.loads(PROFILE_PATH.read_bytes())
BASE=PROFILE["original_source_commit"]
MODULES=PROFILE["modules"]
ENDPOINTS=PROFILE["endpoints"]
PROJECT=PROFILE["temporary_project"]
SELECTOR=PROFILE["temporary_selector_path"]

def git(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args],text=True).strip()

def git_bytes(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args])

def pin(path):
    return {"sha256":file_sha(path),"bytes":path.stat().st_size,
            "mode":stat.S_IMODE(path.stat().st_mode)}

def copy_exact(src,dst):
    need(src.is_file() and not src.is_symlink(),"Cannot preserve nonregular source: "+str(src))
    before=pin(src)
    dst.parent.mkdir(parents=True,exist_ok=True)
    need(shutil.disk_usage(dst.parent).free>=PROFILE["limits"]["minimum_free_bytes"]+before["bytes"],
         "Preservation requires the unchanged 64 MiB free-space reserve.")
    with src.open("rb") as a,dst.open("xb") as b:
        shutil.copyfileobj(a,b,1<<20);b.flush();os.fsync(b.fileno())
    os.chmod(dst,before["mode"])
    need(pin(src)==before==pin(dst),"Source or copy changed during preservation: "+str(src))
    return before

def exact_environment():
    env=dict(os.environ)
    for name in ("LEAN4CHECKER","LEAN_PATH","LEAN_SRC_PATH","LAKE_HOME","LAKE_PACKAGE_URL_MAP",
                 "KERNEL_REPLAY_CHUNK_SIZE","ELAN_TOOLCHAIN"):
        need(not env.get(name),"Unsupported environment override: "+name)
        env.pop(name,None)
    for key,value in PROFILE["environment"].items():
        need(env.get(key)==value,"Missing exact canonical resource setting: "+key)
    env["PYTHONDONTWRITEBYTECODE"]="1"
    return env

def bootstrap_guard(bootstrap):
    ready=json.loads(member(PACKET,"READINESS.json").read_bytes())
    need(ready["ready"] is True,"FRESH11 remains inactive; no verification is authorized.")
    need(os.environ.get("GITHUB_REPOSITORY")==PROFILE["repository"],"Wrong repository.")
    need(os.environ.get("GITHUB_EVENT_NAME")=="push","Only the reviewed push event is allowed.")
    need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","A repeated workflow attempt is not allowed.")
    need(os.environ.get("GITHUB_REF")==ready["expected_ref"],"Wrong finite CI route.")
    head=git(bootstrap,"rev-parse","HEAD")
    need(head==os.environ.get("GITHUB_SHA") and re.fullmatch("[0-9a-f]{40}",head),
         "Bootstrap checkout does not match the actual run.")
    need(git_bytes(bootstrap,"status","--porcelain=v1","--untracked-files=all")==b"",
         "Bootstrap checkout is not clean.")
    need(PACKET.is_relative_to(bootstrap),"Packet is outside the authenticated bootstrap.")
    manifest_path=member(PACKET,"source_manifest.json")
    need(file_sha(manifest_path)==ready["source_manifest_sha256"],"Unreviewed source manifest.")
    manifest=json.loads(manifest_path.read_bytes())
    need(manifest["status"]=="SOURCE_ONLY_INACTIVE_NO_RUNTIME","Wrong packet status.")
    need(isinstance(manifest["files"],dict) and len(manifest["files"])==manifest["file_count"],
         "Malformed packet inventory.")
    for relative,row in manifest["files"].items():
        p=checked(PACKET,dict(row,path=relative))
        need(stat.S_IMODE(p.stat().st_mode)==row["mode"],"Packet mode mismatch: "+relative)
    workflow=checked(bootstrap,ready["workflow"])
    need(workflow.relative_to(bootstrap).as_posix()==ready["workflow_path"],"Workflow binding mismatch.")
    reviews={}
    permitted=set(manifest["files"])|{"source_manifest.json","READINESS.json"}
    for field in ("independent_source_review","root_activation_review"):
        evidence=checked(bootstrap,ready[field])
        parsed=json.loads(evidence.read_bytes())
        need(parsed.get("status")==ready[field]["required_status"],"Missing positive "+field+".")
        reviews[field]=dict(pin(evidence),path=ready[field]["path"])
        if evidence.is_relative_to(PACKET):permitted.add(evidence.relative_to(PACKET).as_posix())
    observed=set()
    for path in PACKET.rglob("*"):
        need(not path.is_symlink(),"Symlink in bootstrap packet.")
        if path.is_file():observed.add(path.relative_to(PACKET).as_posix())
    need(observed==permitted,"Unexpected or missing bootstrap packet file.")
    exact_environment()
    return {"bootstrap":head,"bootstrap_tree":git(bootstrap,"rev-parse","HEAD^{tree}"),
            "readiness":pin(PACKET/"READINESS.json"),"source_manifest":pin(manifest_path),
            "workflow":dict(pin(workflow),path=ready["workflow_path"]),"reviews":reviews,
            "run_id":os.environ.get("GITHUB_RUN_ID"),"run_attempt":1,
            "repository":PROFILE["repository"],"ref":os.environ["GITHUB_REF"],
            "event":"push","genuine_acceptance":False}

def old_report():
    raw=gzip.decompress(member(PACKET,PROFILE["old_report"]["packet_path"]).read_bytes())
    need(len(raw)==PROFILE["old_report"]["uncompressed_bytes"] and
         sha(raw)==PROFILE["old_report"]["uncompressed_sha256"],"Original full55 report changed.")
    report=json.loads(raw)
    need(report["status"]=="passed" and report["errors"]==[],"Original report is not a four-phase PASS.")
    need(report["source_commit"]==BASE,"Historical report source mismatch.")
    for phase in ("rules","build","kernel_replay","axioms"):
        need(report["phases"][phase]["status"]=="passed","Original phase did not pass: "+phase)
    return report

def source_inventory(repo):
    result={}
    for path in sorted((repo/"lean/P196").rglob("*.lean")):
        relative=path.relative_to(repo).as_posix()
        p=member(repo,relative)
        result[relative[5:-5].replace("/",".")]=file_sha(p)
    return result

def check_original_sources(repo,report):
    for relative,row in PROFILE["policy"].items():
        checked(repo,dict(row,path=relative))
    need(member(repo,"lean/lean-toolchain").read_text().strip()==PROFILE["toolchain"],"Toolchain mismatch.")
    need(source_inventory(repo)==report["source_modules_sha256"],"Complete original P196 source inventory changed.")
    closure=json.loads(member(PACKET,PROFILE["closure_packet_path"]).read_bytes())
    need(len(closure["modules"])==11 and sorted(r["module"] for r in closure["modules"])==MODULES,
         "Original closure no longer contains exactly eleven modules.")
    spec=importlib.util.spec_from_file_location("fresh11_exact_original_lean_source",repo/"tools/lean_source.py")
    parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
    observed={}
    for row in closure["modules"]:
        source=checked(repo,row)
        need(report["source_modules_sha256"][row["module"]]==row["sha256"],"Original report source mismatch.")
        need(report["phases"]["kernel_replay"]["accepted_module_keys"][row["module"]]==row["accepted_module_key"],
             "Historical report key provenance changed.")
        imports=list(parser.imports(source.read_text()))
        need(imports==row["imports"],"Original direct import list changed: "+row["module"])
        observed[row["module"]]=imports
    todo=list(closure["roots"]);found=set();external=set()
    while todo:
        m=todo.pop()
        if m in found:continue
        need(m in observed,"Missing original P196 import: "+m);found.add(m)
        for dep in observed[m]:
            if dep.startswith("P196."):todo.append(dep)
            else:external.add(dep)
    need(found==set(MODULES) and external=={"Std"},"Closure or external imports changed.")
    return closure

def cold_guard(repo):
    lake=repo/"lean/.lake"
    need(not lake.exists() and not lake.is_symlink(),"Cold gate requires lean/.lake to be absent, not cleared or restored.")
    for suffix in ("*.olean","*.ilean","*.trace"):
        need(not any((repo/"lean").rglob(suffix)),"Old object/trace exists outside the missing .lake directory.")
    return {"status":"ACTUAL_COLD_START_OBSERVED","lean_dot_lake_absent":True,
            "project_objects_absent":True,"original_ledger_absent":True,
            "cache_restore_performed":False,"old_ledger_synthesized":False}

def prepare(repo,out,boot):
    need(git(repo,"rev-parse","HEAD")==BASE,"Historical checkout is not the exact full55 source base.")
    need(git(repo,"rev-parse",BASE+":lean")==PROFILE["original_lean_git_tree"],"Original Lean tree identity changed.")
    need(git_bytes(repo,"status","--porcelain=v1","--untracked-files=all")==b"","Historical checkout is not clean.")
    need(shutil.disk_usage(repo).free>=PROFILE["limits"]["minimum_free_bytes"],"Insufficient free-space reserve.")
    report=old_report();closure=check_original_sources(repo,report)
    cold=cold_guard(repo);write_json(out/"COLD_START.json",cold)
    reg=merged_registry(repo,set())
    need(sha(json.dumps(reg,sort_keys=True).encode())==PROFILE["old_report"]["registry_sha256"],
         "Original merged registry does not match the historical report.")
    need(PROJECT not in reg["projects"],"Temporary selector collides with an original project.")
    frag=json.loads(member(PACKET,PROFILE["selector_packet_path"]).read_bytes())
    need(list(frag)==[PROJECT],"Wrong selector identity.")
    p=frag[PROJECT]
    need(set(p)=={"roots","modules","endpoints"} and p["roots"]==MODULES and p["modules"]==MODULES
         and p["endpoints"]==ENDPOINTS,"Selector would not request exactly eleven roots and nine endpoints.")
    need(len(MODULES)==len(set(MODULES))==11 and len(ENDPOINTS)==len(set(ENDPOINTS))==9,"Duplicated selection.")
    target=repo/SELECTOR
    need(not target.exists() and not target.is_symlink(),"Temporary selector already exists.")
    copy_exact(member(PACKET,PROFILE["selector_packet_path"]),target)
    git(repo,"add","--",SELECTOR)
    git(repo,"-c","user.name=P196 Verification","-c","user.email=verification@invalid",
        "-c","commit.gpgsign=false","commit","-m",
        "Temporary verification selector for unchanged original eleven-module closure")
    head=git(repo,"rev-parse","HEAD")
    need(git(repo,"rev-list","--parents","-n","1",head).split()==[head,BASE],"Unexpected prepared ancestry.")
    need(git_bytes(repo,"diff","--name-status","--no-renames","-z",BASE,head,"--").split(b"\0")
         ==[b"A",SELECTOR.encode(),b""],"Preparation changed more than the one temporary selector.")
    need(git_bytes(repo,"status","--porcelain=v1","--untracked-files=all")==b"","Prepared checkout is not clean.")
    reg["projects"].update(frag)
    reg_sha=sha(json.dumps(reg,sort_keys=True).encode())
    state={"status":"PREPARED_TEMPORARY_SELECTOR_NOT_ACCEPTED","source_commit":head,
           "source_tree":git(repo,"rev-parse","HEAD^{tree}"),"base":BASE,
           "bootstrap":boot["bootstrap"],"run_id":boot["run_id"],"run_attempt":1,
           "source_modules_sha256":report["source_modules_sha256"],"registry_sha256":reg_sha,
           "source_tree_sha256":sha(json.dumps({"modules":report["source_modules_sha256"],
               "registry":reg_sha,"toolchain":PROFILE["toolchain"]},sort_keys=True).encode()),
           "selector_sha256":file_sha(target),"selector_path":SELECTOR,
           "temporary_selector_only":True,"new_mathematical_sources":0,
           "historical_report_sha256":PROFILE["old_report"]["uncompressed_sha256"]}
    write_json(out/"SOURCE_RECEIPT.json",state)
    git(repo,"bundle","create",str(out/"prepared_selector.bundle"),BASE+".."+head)
    copy_exact(target,out/"evidence"/"temporary_selector.json")
    copy_exact(member(PACKET,PROFILE["type_audit_packet_path"]),out/"evidence"/"TypeContracts.lean")
    write_json(out/"EXPECTED_SCOPE.json",{"modules":MODULES,"endpoints":ENDPOINTS,
        "projects":[PROJECT],"new_theorem_credit":False,"new_independent_verification":True})
    check_original_sources(repo,report);cold_guard(repo)
    return state

def guard_prepared(repo,state):
    need(git(repo,"rev-parse","HEAD")==state["source_commit"] and
         git(repo,"rev-parse","HEAD^{tree}")==state["source_tree"],"Prepared commit/tree changed.")
    need(git_bytes(repo,"status","--porcelain=v1","--untracked-files=all")==b"","Prepared checkout was modified.")
    need(file_sha(member(repo,SELECTOR))==state["selector_sha256"],"Temporary selector changed.")
    check_original_sources(repo,old_report())

def object_state(repo):
    ledger_path=member(repo,"lean/.lake/kernel-replay-ok.json")
    ledger=json.loads(ledger_path.read_bytes())
    need(set(ledger)==set(MODULES),"Fresh official replay ledger has missing or unexpected module entries.")
    records={}
    for m in MODULES:
        rel="lean/.lake/build/lib/lean/"+m.replace(".","/")
        obj=member(repo,rel+".olean");trace=member(repo,rel+".trace")
        key=replay_key(repo,m,PROFILE["toolchain"])
        need(ledger[m]==key,"Fresh official ledger/object/trace key mismatch: "+m)
        records[m]={"olean":dict(pin(obj),path=rel+".olean"),"trace":dict(pin(trace),path=rel+".trace"),
                    "accepted_module_key":key}
    return {"ledger":dict(pin(ledger_path),path="lean/.lake/kernel-replay-ok.json"),
            "module_objects":records}

def validate_report(repo,out,state):
    report_path=member(out,"official_verify/verification.json")
    report=json.loads(report_path.read_bytes())
    finish=json.loads(member(out,"official_verify/exit_receipt.json").read_bytes())
    need(finish["operation"]=="fresh11_official_verify" and finish["source_commit"]==state["source_commit"]
         and finish["exit_code"]==0 and finish["termination_reason"] is None
         and finish["timed_out"] is False and finish["error"] is None,"No successful observed official verifier exit.")
    log=member(out,"official_verify/output.log")
    need(file_sha(log)==finish["log_sha256"] and log.stat().st_size==finish["log_bytes"],"Official log mismatch.")
    need(report["status"]=="passed" and report["errors"]==[] and report["mode"]=="changed"
         and report["base"]==BASE,"The unchanged official gate did not pass the exact bounded selection.")
    need(report["source_commit"]==state["source_commit"],"Official source commit mismatch.")
    need(report["requested_build_modules"]==MODULES and report["requested_audit_projects"]==[PROJECT],
         "Official selection did not equal eleven modules and the one temporary project.")
    need(report["source_modules_sha256"]==state["source_modules_sha256"] and
         report["registry_sha256"]==state["registry_sha256"] and
         report["source_tree_sha256"]==state["source_tree_sha256"],"Official complete source/registry binding mismatch.")
    need(report["toolchain"]==PROFILE["toolchain"] and report["compiler_version"]==PROFILE["compiler_version"],
         "Wrong actual Lean toolchain.")
    need(report["verification_script_sha256"]==PROFILE["policy"]["tools/verify.py"]["sha256"]
         and report["verification_support_sha256"]=={"lean_source.py":PROFILE["policy"]["tools/lean_source.py"]["sha256"]},
         "Official verifier or source checker changed.")
    need(report["allowed_axioms"]==PROFILE["allowed_axioms"] and report["kernel_replay_batch_size"]==1,
         "Axiom or replay policy mismatch.")
    for phase in ("rules","build","kernel_replay","axioms"):
        need(report["phases"][phase]["status"]=="passed","Official phase failed or was skipped: "+phase)
    b=report["phases"]["build"]; k=report["phases"]["kernel_replay"]; a=report["phases"]["axioms"]
    need(b["returncode"]==0 and b["selected_module_count"]==11,"Fresh build scope mismatch.")
    need(k["module_count"]==11 and k["requested_replay_count"]==11 and k["accepted_unchanged_count"]==0
         and k["batch_size"]==1 and k["incomplete_count"]==0 and k["errors"]==[],
         "Eleven actual fresh official replays are required.")
    need(a["endpoint_entries_checked"]==9 and a["errors"]==[],"Nine official endpoint audits are required.")
    need(set(report["endpoint_audits"])=={PROJECT},"Unexpected official endpoint project.")
    audit=report["endpoint_audits"][PROJECT]
    need(audit["requested"]==ENDPOINTS and set(audit["observed_axioms"])==set(ENDPOINTS),
         "Official endpoint identity set changed.")
    for endpoint,axioms in audit["observed_axioms"].items():
        need(set(axioms)<=set(PROFILE["allowed_axioms"]),"Disallowed axiom: "+endpoint)
    objects=object_state(repo)
    need(k["accepted_module_keys"]=={m:r["accepted_module_key"] for m,r in objects["module_objects"].items()},
         "Fresh report and genuine new ledger keys differ.")
    guard_prepared(repo,state)
    return report,objects

def preserve_success(repo,out,state,acceptance,objects):
    dest=out/"fresh11_objects"
    dest.mkdir(exist_ok=False)
    wanted={SELECTOR,"lean/.lake/kernel-replay-ok.json",*PROFILE["policy"]}
    closure=json.loads(member(PACKET,PROFILE["closure_packet_path"]).read_bytes())
    for row in closure["modules"]:
        wanted.add(row["path"])
        stem=row["module"].replace(".","/")
        for prefix,suffixes in [
            ("lean/.lake/build/lib/lean/",(".olean",".ilean",".trace",".hash",".olean.hash",
                ".ilean.hash",".olean.trace",".ilean.trace")),
            ("lean/.lake/build/ir/",(".c",".c.hash",".c.trace",".trace"))]:
            for suffix in suffixes:
                p=repo/(prefix+stem+suffix)
                if p.exists() or p.is_symlink():
                    member(repo,p.relative_to(repo).as_posix());wanted.add(p.relative_to(repo).as_posix())
    copied=[]
    for rel in sorted(wanted):
        dst=dest/"payload"/rel
        copied.append(dict(copy_exact(member(repo,rel),dst),path=dst.relative_to(dest).as_posix()))
    for rel in ["BOOTSTRAP_BINDINGS.json","COLD_START.json","SOURCE_RECEIPT.json","EXPECTED_SCOPE.json",
                "ACCEPTANCE.json","prepared_selector.bundle","official_verify/intent.json",
                "official_verify/exit_receipt.json","official_verify/verification.json","official_verify/output.log",
                "type_audit/intent.json","type_audit/exit_receipt.json","type_audit/output.log",
                "evidence/temporary_selector.json","evidence/TypeContracts.lean","OBJECTS_AFTER_OFFICIAL.json",
                "OBJECTS_AFTER_TYPE_AUDIT.json"]:
        dst=dest/"evidence"/rel
        copied.append(dict(copy_exact(member(out,rel),dst),path=dst.relative_to(dest).as_posix()))
    for src in sorted((out/"bootstrap_evidence").iterdir()):
        dst=dest/"evidence/bootstrap_evidence"/src.name
        copied.append(dict(copy_exact(src,dst),path=dst.relative_to(dest).as_posix()))
    for rel in ["PROFILE.json","source_manifest.json","READINESS.json","control.py","process_capture.py",
                "cache_import.py",PROFILE["closure_packet_path"],"selector/TYPE_CONTRACTS.json",
                "provenance/HISTORICAL_AUTHORITY.json"]:
        dst=dest/"verification_authority"/rel
        copied.append(dict(copy_exact(member(PACKET,rel),dst),path=dst.relative_to(dest).as_posix()))
    need(object_state(repo)==objects,"Fresh accepted objects or ledger changed during preservation.")
    guard_prepared(repo,state)
    write_json(dest/"FILE_MANIFEST.json",{"schema":"p196-fresh11-acceptance-carrier/v1",
        "status":"NEW_FRESH11_ACCEPTED_OBJECTS_PRESERVED_NOT_CURRENT_EXPORT",
        "source_commit":state["source_commit"],"base":BASE,"bootstrap":state["bootstrap"],
        "run_id":state["run_id"],"run_attempt":1,"selected_modules":MODULES,"endpoints":ENDPOINTS,
        "source_module_count":11,"file_count":len(copied),"total_bytes":sum(r["bytes"] for r in copied),
        "files":copied,"new_acceptance_receipt":pin(out/"ACCEPTANCE.json"),
        "official_ledger_copied_unchanged_after_fresh_replay":True,
        "old_ledger_restored_or_synthesized":False,"historical_object_recovery_claim":False,
        "schema1_or_schema2_current_export":False,"downstream_merge_authorized":False,
        "new_theorem_credit":False,"preserver_build_or_replay_performed":False})
    return {"path":"fresh11_objects","manifest":pin(dest/"FILE_MANIFEST.json"),"file_count":len(copied)}

def preserve_failure_progress(repo,out):
    if not repo.is_dir():return
    dest=out/"unaccepted_partial_progress"
    dest.mkdir(exist_ok=False)
    files=[];errors=[]
    wanted=["lean/.lake/kernel-replay-ok.json"]
    for m in MODULES:
        stem="lean/.lake/build/lib/lean/"+m.replace(".","/")
        wanted.extend(stem+s for s in (".olean",".ilean",".trace",".olean.hash",".ilean.hash"))
    for rel in wanted:
        p=repo/rel
        if not p.exists() and not p.is_symlink():continue
        try:
            member(repo,rel);dst=dest/"payload"/rel
            files.append(dict(copy_exact(p,dst),path=dst.relative_to(dest).as_posix()))
        except Exception as exc:
            errors.append({"path":rel,"type":type(exc).__name__,"message":str(exc)})
    write_json(dest/"FILE_MANIFEST.json",{"schema":"p196-fresh11-unaccepted-progress/v1",
        "status":"UNACCEPTED_PARTIAL_BYTES_NO_CARRIER","files":files,"errors":errors,
        "accepted":False,"old_ledger_reconstructed":False,"retry_authorized":False})

def run(repo,out,boot):
    need((out/"BOOTSTRAP_BINDINGS.json").is_file(),"Initial authenticated readiness check is missing.")
    prior=json.loads((out/"BOOTSTRAP_BINDINGS.json").read_bytes())
    need(prior==boot,"Bootstrap/run binding changed between the two steps.")
    write_json(out/"RUN_INTENT.json",{"status":"FRESH11_INTENT_NO_OUTCOME","base":BASE,
        "bootstrap":boot["bootstrap"],"run_id":boot["run_id"],"modules":MODULES,
        "new_mathematical_sources":0,"cold_build_and_new_replay_required":True,"retry_authorized":False})
    state=prepare(repo,out,boot)
    env=exact_environment()
    run_once(["python3","tools/verify.py","--changed",BASE,"--report-json",
              str(out/"official_verify/verification.json")],repo,out/"official_verify",
             "fresh11_official_verify",state["source_commit"],
             PROFILE["limits"]["official_verification_wall_seconds"],env,lean_limits=True)
    report,objects=validate_report(repo,out,state)
    write_json(out/"OBJECTS_AFTER_OFFICIAL.json",objects)
    run_once(["lake","env","lean",str(out/"evidence/TypeContracts.lean")],repo/"lean",out/"type_audit",
             "fresh11_existing_nine_type_contracts",state["source_commit"],
             PROFILE["limits"]["type_audit_wall_seconds"],env,lean_limits=True,forbidden_old_modules=MODULES)
    type_log=member(out,"type_audit/output.log").read_text(errors="replace")
    need("declaration uses 'sorry'" not in type_log and "sorryAx" not in type_log,"Invalid temporary type audit.")
    report,after=validate_report(repo,out,state)
    need(after==objects,"Type assertion audit modified freshly accepted import objects or ledger.")
    write_json(out/"OBJECTS_AFTER_TYPE_AUDIT.json",after)
    old=json.loads(member(PACKET,PROFILE["closure_packet_path"]).read_bytes())
    historical={r["module"]:r["accepted_module_key"] for r in old["modules"]}
    acceptance={"schema":"p196-fresh11-acceptance/v1",
        "status":"ACTUAL_NEW_FRESH11_CANONICAL_AND_TYPE_PASS_NOT_CURRENT_EXPORT",
        "source_commit":state["source_commit"],"source_tree":state["source_tree"],"base":BASE,
        "bootstrap":boot["bootstrap"],"run_id":boot["run_id"],"run_attempt":1,
        "official_report":pin(out/"official_verify/verification.json"),
        "official_exit":pin(out/"official_verify/exit_receipt.json"),
        "type_audit_exit":pin(out/"type_audit/exit_receipt.json"),
        "cold_start":pin(out/"COLD_START.json"),"selected_modules":MODULES,"audited_endpoints":ENDPOINTS,
        "actual_fresh_replay_count":11,"actual_accepted_unchanged_count":0,
        "new_module_keys":report["phases"]["kernel_replay"]["accepted_module_keys"],
        "historical_key_equality_diagnostic":{m:historical[m]==objects["module_objects"][m]["accepted_module_key"] for m in MODULES},
        "historical_keys_required_equal":False,"new_acceptance_separate_from_original_full55":True,
        "old_ledger_restored_or_synthesized":False,"new_theorem_credit":False,
        "temporary_selector_is_publication_contribution":False,"current_source_equivalent_export":False,
        "downstream_integration_approved":False}
    write_json(out/"ACCEPTANCE.json",acceptance)
    preserved=preserve_success(repo,out,state,acceptance,objects)
    write_json(out/"OUTCOME.json",{"status":"NEW_FRESH11_VERIFICATION_AND_PRESERVATION_COMPLETE",
        "acceptance":pin(out/"ACCEPTANCE.json"),"carrier":preserved,
        "current_main_changed":False,"cache_restored_or_saved":False,"remote_ref_changed":False})

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("operation",choices=["check","run"])
    ap.add_argument("--bootstrap",type=Path,required=True)
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    args=ap.parse_args()
    bootstrap=args.bootstrap.resolve();repo=args.repo.resolve();out=args.out.resolve()
    need(out.is_absolute() and not out.is_relative_to(repo) and not repo.is_relative_to(out),
         "Evidence and verification source checkouts must be separate.")
    need(repo!=bootstrap and not repo.is_relative_to(bootstrap) and not bootstrap.is_relative_to(repo),
         "Bootstrap and historical source checkouts must be separate.")
    try:
        boot=bootstrap_guard(bootstrap)
        if args.operation=="check":
            need(not repo.exists() and not repo.is_symlink(),"Historical checkout must not preexist the cold materialization.")
            out.mkdir(parents=True,exist_ok=False)
            write_json(out/"BOOTSTRAP_BINDINGS.json",boot)
            copy_exact(checked(bootstrap,dict(boot["workflow"])),out/"bootstrap_evidence/workflow.yml.txt")
            for field,row in boot["reviews"].items():
                copy_exact(checked(bootstrap,row),out/"bootstrap_evidence"/(field+".json"))
            copy_exact(PACKET/"READINESS.json",out/"bootstrap_evidence/READINESS.json")
            copy_exact(PACKET/"source_manifest.json",out/"bootstrap_evidence/source_manifest.json")
        else:
            need(out.is_dir(),"Initial readiness output missing.")
            run(repo,out,boot)
    except BaseException as exc:
        out.mkdir(parents=True,exist_ok=True)
        failure={"status":"ACTUAL_FRESH11_CONTROL_FAILURE_NO_COMPLETE_CARRIER","operation":args.operation,
            "type":type(exc).__name__,"message":str(exc),"traceback":traceback.format_exc(),
            "bootstrap":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
            "retry_authorized":False}
        if not (out/("FAILURE_"+args.operation+".json")).exists():
            write_json(out/("FAILURE_"+args.operation+".json"),failure)
        if args.operation=="run":
            try:preserve_failure_progress(repo,out)
            except Exception as preserve_exc:
                write_json(out/"FAILURE_PRESERVATION.json",{"type":type(preserve_exc).__name__,
                    "message":str(preserve_exc),"traceback":traceback.format_exc()})
        raise

if __name__=="__main__":
    main()
