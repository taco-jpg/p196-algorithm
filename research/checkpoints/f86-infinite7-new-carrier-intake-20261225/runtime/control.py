#!/usr/bin/env python3
"""One source-equivalent incremental official gate, with genuine old imports.
Draft activation is false. No main/ref publication, full prebuild, retry, or
numerical source rewrite is implemented here.
"""
import ast,hashlib,json,os,re,shutil,subprocess,sys,traceback
from pathlib import Path
from cache_import import need,sha,file_sha,checked,member,write_json,restore,compare_old,merged_registry
from process_capture import run_once

ROOT=Path(__file__).resolve().parent
REPO=Path(os.environ.get("GITHUB_WORKSPACE",".")).resolve()
BASE_POLICY=json.loads(r'''{
  "tools/verify.py": {
    "sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "bytes": 26746
  },
  "tools/lean_source.py": {
    "sha256": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
    "bytes": 2359
  },
  "lean/lean-toolchain": {
    "sha256": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "bytes": 25
  },
  "lean/lakefile.toml": {
    "sha256": "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647",
    "bytes": 105
  },
  "AGENTS.md": {
    "sha256": "3791cfaa15295d0f3c3e833bb7d5cb3a8ee147ef45a1f1760ef84fa773d0ed0b",
    "bytes": 4678
  },
  ".github/workflows/verify.yml": {
    "sha256": "7696c35e1ee240ad5785dcc4ce819c5775050cac64bf0eecc38789ba27c5e559",
    "bytes": 4503
  },
  "tools/audit_checkpoints.py": {
    "sha256": "7d6d6d31238a009aff2cba25e7e21f24f971d8b8aea93d418f29a4d4c343f104",
    "bytes": 117008
  },
  "tools/research_catalog.py": {
    "sha256": "9131ca55f91475c8f12ba96b7ed8c08e6082c18617d40abb50545a504566512b",
    "bytes": 90983
  },
  "tools/check_references.py": {
    "sha256": "db33e519f5f519ef681ed8743c32716ca03a9c76128bbd7e62c9197e611a6c3e",
    "bytes": 14312
  },
  "tools/audit_preservation.py": {
    "sha256": "93f7256e2bbbea09271bf9154836438dce3a6a7ace3b7718ec089b5f080971db",
    "bytes": 5533
  },
  "tools/reference_audit_support.py": {
    "sha256": "c1412f1bf3f090395b0e063c24f0ff152db88d33c02fc2d03d57b6f7d6340934",
    "bytes": 28060
  },
  "tools/check_lean_evidence.py": {
    "sha256": "2589efb2139855ea8a2b6347b33a2285090d15ea3feaf5b72e337ca8c953eb71",
    "bytes": 2060
  }
}''')

def git(*args):
    return subprocess.check_output(["git","-c","core.hooksPath=/dev/null","-C",str(REPO),*args],text=True).strip()

def git_run(*args):
    subprocess.run(["git","-c","core.hooksPath=/dev/null","-C",str(REPO),*args],check=True)

def git_paths(*args):
    raw=subprocess.check_output(["git","-C",str(REPO),*args])
    return set(filter(None,raw.decode().split("\0")))

def tree(ref):
    rows={}
    for row in subprocess.check_output(["git","-C",str(REPO),"ls-tree","-rz",ref]).split(b"\0"):
        if row:
            meta,path=row.split(b"\t",1);rows[path.decode()]=meta.decode()
    return rows

def clean():
    git_run("diff","--exit-code");git_run("diff","--cached","--exit-code")
    need(not git("ls-files","--others","--exclude-standard"),"Untracked repository input.")

def copy_exact(source,target):
    need(source.is_file() and not source.is_symlink(),"Missing copy source.")
    target.parent.mkdir(parents=True,exist_ok=True)
    before=(source.stat().st_size,file_sha(source))
    with source.open("rb") as src,target.open("xb") as dst:
        shutil.copyfileobj(src,dst,1<<20);dst.flush();os.fsync(dst.fileno())
    need(before==(target.stat().st_size,file_sha(target))==
         (source.stat().st_size,file_sha(source)),"Exact copy changed.")

def inventory(root):
    rows=[]
    for path in sorted(root.rglob("*")):
        need(not path.is_symlink(),"Original artifact contains a symlink.")
        if path.is_file():
            rows.append({"path":path.relative_to(root).as_posix(),"bytes":path.stat().st_size,
                         "sha256":file_sha(path),"mode":path.stat().st_mode&0o777})
    return rows

def pin_policy(config):
    need(config["policy"]==BASE_POLICY,"Reviewed source policy changed.")
    need(not (REPO/"lean/lakefile.lean").exists(),"Unexpected alternative Lake configuration.")
    for relative,pin in config["policy"].items(): checked(REPO,dict(pin,path=relative))
    need(member(REPO,"lean/lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0",
         "Pinned Lean toolchain mismatch.")

def check_profile(config):
    profile=json.loads(checked(REPO,config["profile"]).read_bytes())
    need(profile["name"]==config["profile_name"],"Wrong inventory profile.")
    need(profile["official_verify_invocations"]==1 and profile["separate_full_build"] is False,
         "Wrong verification contract.")
    own=profile["source_modules"]
    need(len(own)==profile["module_count"],"Wrong new module count.")
    for module,pin in own.items():
        need(pin["path"]=="lean/"+module.replace(".","/")+".lean","Canonical source path mismatch.")
        checked(REPO,pin)
        origin=checked(REPO,pin["preserved_source"])
        need(member(REPO,pin["path"]).read_bytes()==origin.read_bytes(),"Mathematical source rewrite.")
    projects={}
    for pin in profile["registries"]:
        raw=checked(REPO,pin).read_bytes();value=json.loads(raw)
        need(raw==checked(REPO,pin["preserved_source"]).read_bytes(),"Registry source rewrite.")
        name=Path(pin["path"]).stem
        need(list(value)==[name] and name not in projects,"Project ownership collision.")
        projects.update(value)
    need(set(profile["registry_paths"])=={p["path"] for p in profile["registries"]},
         "Registry inventory mismatch.")
    need({m for project in projects.values() for m in project["modules"]}==set(own),
         "New registry owns the wrong modules.")
    endpoints=[e for p in projects.values() for e in p["endpoints"]]
    need(len(endpoints)==len(set(endpoints))==profile["endpoint_count"],"Endpoint collision/count.")
    for project in projects.values():
        need(set(project["endpoint_modules"])==set(project["endpoints"]),"Missing endpoint mapping.")
        need(set(project["endpoint_modules"].values())<=set(own),"Audit would select an old module.")
    for note in profile["notes"]:
        need(checked(REPO,note).read_bytes()==checked(REPO,note["preserved_source"]).read_bytes(),
             "Result note source rewrite.")
        need(len(checked(REPO,note).read_text().splitlines())<=15,"Result note exceeds15 lines.")
    return profile,projects

def authenticate_bootstrap(config,out):
    need(config["schema"]=="p196-accepted-import-incremental-gate-v1" and config["ready"] is True,
         "Draft is unactivated: genuine accepted provenance is still required.")
    need(os.environ.get("GITHUB_EVENT_NAME")=="push" and os.environ.get("GITHUB_RUN_ATTEMPT")=="1",
         "Only the first push attempt is permitted.")
    need(os.environ.get("GITHUB_REPOSITORY")==config["repository"]=="taco-jpg/p196-algorithm",
         "Repository mismatch.")
    need(os.environ.get("GITHUB_REF")=="refs/heads/"+config["branch"],"Wrong finite CI branch.")
    head=git("rev-parse","HEAD");base=config["source_equivalent_base"]
    need(re.fullmatch("[0-9a-f]{40}",base) is not None,"Missing authentic source-equivalent baseline.")
    need(head==os.environ["GITHUB_SHA"] and git("show","-s","--format=%P",head)==base,
         "Bootstrap must be a single additive child of the reviewed equivalent baseline.")
    need(git("rev-parse",base+"^{tree}")==config["source_equivalent_base_tree"],"Baseline tree mismatch.")
    before,after=tree(base),tree(head)
    added=set(after)-set(before)
    need(added==set(config["added_paths"]) and all(after.get(p)==v for p,v in before.items()),
         "Old source/control/evidence bytes or modes changed.")
    need(git_paths("diff","--name-only","--no-renames","-z",base,head)==added,
         "Unexpected bootstrap delta.")
    need(not (added&{"tools/verify.py","tools/lean_source.py","lean/lean-toolchain",
         "lean/lakefile.toml","lean/lakefile.lean","lean/lake-manifest.json","lean/registry.json"}),
         "A verification-policy input would force a full old-proof gate.")
    clean();pin_policy(config)
    for relative,pin in config["source_files"].items():
        checked(REPO,dict(pin,path=relative))
    need(set(config["runtime"])=={"control","cache_import","process_capture","preserver"},
         "Incomplete runtime source inventory.")
    for role,pin in config["runtime"].items(): checked(REPO,pin)
    activation_relative=Path(sys.argv[1]).resolve().relative_to(REPO).as_posix()
    need(set(config["source_files"])|{activation_relative}==added,
         "Every additive source/control/evidence path must have a reviewed byte pin.")
    need(config["runtime"]["control"]["path"]==Path(__file__).resolve().relative_to(REPO).as_posix(),
         "Wrong controller path.")
    review=json.loads(checked(REPO,config["independent_control_review"]).read_bytes())
    need(review["status"]=="PASS_INCREMENTAL_GATE_SOURCE_REVIEW" and
         review["runtime_source_sha256"]=={k:v["sha256"] for k,v in config["runtime"].items()},
         "Final control review does not bind these exact runtime sources.")
    need(review["profile_sha256"]==config["profile"]["sha256"] and
         review["source_equivalent_base"]==base and
         review["upstream_manifest_sha256"]==config["upstream"]["manifest"]["sha256"] and
         review["upstream_artifact"]==config["upstream"]["artifact"],
         "Final review does not bind this exact inventory and genuine upstream artifact.")
    write_json(out/"BOOTSTRAP.json",{"status":"AUTHENTICATED_SOURCE_NOT_YET_COMPILED",
        "bootstrap":head,"tree":git("rev-parse","HEAD^{tree}"),"base":base,"added_paths":sorted(added),
        "ready_configuration_sha256":file_sha(Path(sys.argv[1]).resolve()),
        "main_read_or_written":False,"P196_resolved":False})
    return head,base

def authenticate_artifact(config,original,out,head):
    u=config["upstream"];a=u["artifact"]
    need(u["ready"] is True and type(a["id"]) is int and type(a["run_id"]) is int,"Missing actual export artifact.")
    for name,endpoint in (
        ("artifact",f"repos/{config['repository']}/actions/artifacts/{a['id']}"),
        ("run",f"repos/{config['repository']}/actions/runs/{a['run_id']}")):
        run_once(["gh","api",endpoint],REPO,out/"processes"/("read_"+name),
                 "read_actual_"+name,head,120)
    artifact=json.loads((out/"processes/read_artifact/output.log").read_bytes())
    run=json.loads((out/"processes/read_run/output.log").read_bytes())
    need(artifact["id"]==a["id"] and artifact["name"]==a["name"] and artifact["expired"] is False,
         "Wrong or expired original artifact.")
    need(artifact["size_in_bytes"]==a["bytes"] and artifact.get("digest")==a["github_digest"],
         "Original artifact metadata changed.")
    need(artifact["workflow_run"]["id"]==run["id"]==a["run_id"] and
         artifact["workflow_run"]["head_sha"]==run["head_sha"]==u["bootstrap"],
         "Original artifact belongs to a different source run.")
    need(run["status"]=="completed" and run["conclusion"]=="success" and run["run_attempt"]==1,
         "Upstream gate has no successful first-attempt outcome.")
    need(original.is_dir() and original.resolve().is_relative_to(out.resolve()),
         "Original artifact must remain in the retained output tree.")
    rows=inventory(original)
    write_json(out/"ORIGINAL_ARTIFACT_BEFORE.json",{"files":rows,"github_artifact":artifact,
        "github_run":{"id":run["id"],"head_sha":run["head_sha"],"conclusion":run["conclusion"],
                      "run_attempt":run["run_attempt"]},
        "official_download_action_expected":True,
        "compressed_zip_digest_independently_checked_by_this_controller":False})
    return rows

def historical_inputs(config,out,head):
    nodes=ast.parse(member(REPO,"tools/audit_checkpoints.py").read_text()).body
    found={}
    for node in nodes:
        if isinstance(node,ast.Assign):
            for target in node.targets:
                if isinstance(target,ast.Name) and target.id in (
                    "HISTORICAL_TRANSPORT_BINDINGS","HISTORICAL_CHECKPOINT_DOCUMENTS"):
                    found[target.id]=ast.literal_eval(node.value)
    need(set(found)=={"HISTORICAL_TRANSPORT_BINDINGS","HISTORICAL_CHECKPOINT_DOCUMENTS"},
         "Historical auditor schema changed.")
    required={binding[field] for name,field in (
        ("HISTORICAL_TRANSPORT_BINDINGS","output_commit"),
        ("HISTORICAL_CHECKPOINT_DOCUMENTS","source_commit")) for binding in found[name].values()}
    need(required=={row["commit"] for row in config["required_historical_commits"]},
         "Historical source inventory changed.")
    for index,row in enumerate(config["required_historical_commits"]):
        need(re.fullmatch("[0-9a-f]{40}",row["commit"]) is not None,"Invalid historical commit.")
        probe=subprocess.run(["git","-C",str(REPO),"cat-file","-e",row["commit"]+"^{commit}"],
                             stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        if probe.returncode:
            run_once(["git","fetch","--no-tags","origin",row["commit"]],REPO,
                     out/"processes"/("history_"+str(index)),"read_exact_historical_object",head,300)
        need(git("rev-parse",row["commit"]+"^{tree}")==row["tree"],"Historical tree mismatch.")
    need(git("rev-parse","HEAD")==head,"History read changed HEAD.")
    clean()
    write_json(out/"HISTORICAL_INPUTS.json",{"status":"EXACT_REQUIRED_HISTORY_PRESENT",
        "rows":config["required_historical_commits"],"auditor_modified":False,"new_Lean_process":False})

def prepare_catalog(config,out,head,base):
    sys.path.insert(0,str(REPO/"tools"))
    import research_catalog
    generated=set(research_catalog.OUTPUTS);initial_tree=tree(head)
    for label,command in (
        ("maintenance_tests",["python3","-B","-m","unittest","discover","-s","tools","-p","test_*.py"]),
        ("u44_tests",["python3","calculation/new_structures/U44/test_alert_check.py"]),
        ("catalog_write",["python3","tools/research_catalog.py","--write"])):
        run_once(command,REPO,out/"processes"/label,label,head,1200)
    git_run("add","--",*sorted(generated));git_run("diff","--check")
    staged=tree(git("write-tree"))
    need(all(initial_tree.get(p)==staged.get(p) for p in (set(initial_tree)|set(staged))-generated),
         "Catalog preparation changed noncatalog bytes.")
    need(git_paths("diff","--cached","--name-only","-z")<=generated,"Unexpected staged change.")
    for relative,pin in config["source_files"].items(): checked(REPO,dict(pin,path=relative))
    pin_policy(config)
    for index,path in enumerate(("tools/research_catalog.py","tools/check_references.py",
                                 "tools/audit_checkpoints.py","tools/audit_preservation.py")):
        run_once(["python3",path,"--check"],REPO,out/"processes"/("maintenance_"+str(index)),
                 path,head,1200)
    git_run("config","user.name","github-actions[bot]")
    git_run("config","user.email","41898282+github-actions[bot]@users.noreply.github.com")
    git_run("commit","--allow-empty","-m","Prepare exact incremental sparse-interface source")
    prepared=git("rev-parse","HEAD")
    need(git("show","-s","--format=%P",prepared)==head,"Prepared parent mismatch.")
    clean()
    round_dir=out/"round_0001";round_dir.mkdir(exist_ok=False)
    write_json(round_dir/"source_receipt.json",{"status":"SOURCE_PREPARED_NOT_YET_VERIFIED",
        "bootstrap":head,"base":base,"commit":prepared,"tree":git("rev-parse","HEAD^{tree}"),
        "source_equivalent_acceptance":config["upstream"]["source_commit"],
        "source_equivalence_from_complete_old_source_and_registry_hashes":True,
        "main_read_merged_or_written":False})
    bundle=round_dir/"checked_source.bundle"
    git_run("bundle","create",str(bundle),"HEAD","^"+base)
    write_json(round_dir/"bundle_receipt.json",{"sha256":file_sha(bundle),"bytes":bundle.stat().st_size,
        "prerequisite":base,"head":prepared,"remote_ref_write":False})
    return prepared

def accept(config,profile,projects,out,head,base):
    clean();pin_policy(config);check_profile(config)
    source=json.loads((out/"round_0001/source_receipt.json").read_bytes())
    report_path=out/"round_0001/verification.json"
    report=json.loads(report_path.read_bytes())
    finish=json.loads((out/"round_0001/verification_exit.json").read_bytes())
    need(source["commit"]==report["source_commit"]==finish["source_commit"]==head==git("rev-parse","HEAD"),
         "Observed verifier source changed.")
    need(source["tree"]==git("rev-parse","HEAD^{tree}"),"Observed source tree changed.")
    need(finish["exit_code"]==0 and finish["termination_reason"] is None and finish["timed_out"] is False,
         "Official process did not succeed within the unchanged limits.")
    need(report["status"]=="passed" and report["errors"]==[] and report["mode"]=="changed" and
         report["base"]==base,"Official changed gate failed or fell back to full verification.")
    own={m:p["sha256"] for m,p in profile["source_modules"].items()}
    need(set(report["requested_build_modules"])==set(own),"Official gate selected an unexpected module.")
    need(set(report["requested_audit_projects"])==set(projects),"Unexpected endpoint project selection.")
    need(report["toolchain"]=="leanprover/lean4:v4.19.0" and
         report["verification_script_sha256"]==config["policy"]["tools/verify.py"]["sha256"] and
         report["verification_support_sha256"]["lean_source.py"]==config["policy"]["tools/lean_source.py"]["sha256"],
         "Verification policy identity changed.")
    allowed={"propext","Classical.choice","Quot.sound"}
    need(set(report["allowed_axioms"])==allowed,"Axiom policy changed.")
    for phase in ("rules","build","kernel_replay","axioms"):
        need(report["phases"][phase]["status"]=="passed","Incomplete official phase: "+phase)
    replay=report["phases"]["kernel_replay"]
    need(replay["incomplete_count"]==0 and set(own)==set(replay["accepted_module_keys"]),
         "Exact new-module replay is incomplete or includes old proofs.")
    for module,pin in own.items():
        need(report["source_modules_sha256"][module]==pin,"New source report mismatch.")
    audits={}
    for name,project in projects.items():
        observed=report["endpoint_audits"][name]
        need(set(observed["requested"])==set(project["endpoints"])==set(observed["observed_axioms"]),
             "Endpoint coverage mismatch.")
        need(all(set(value)<=allowed for value in observed["observed_axioms"].values()),"Forbidden axiom.")
        audits[name]=observed
    material={"modules":report["source_modules_sha256"],"registry":report["registry_sha256"],
              "toolchain":report["toolchain"]}
    need(sha(json.dumps(material,sort_keys=True).encode())==report["source_tree_sha256"],
         "Official source fingerprint mismatch.")
    outcome={"status":"ACTUAL_FIXED_SOURCE_CANONICAL_PASS_PUBLICATION_PENDING",
        "commit":head,"tree":source["tree"],"base":base,"bootstrap":source["bootstrap"],
        "verification_report_sha256":file_sha(report_path),"verification_report_bytes":report_path.stat().st_size,
        "source_tree_sha256":report["source_tree_sha256"],"own_source_modules":own,
        "endpoint_audits":audits,"phases":report["phases"],"profile":profile["name"],
        "upstream_manifest_sha256":config["upstream"]["manifest"]["sha256"],
        "separate_full_build_performed":False,"official_verify_invocations":1,
        "main_read_merged_or_written":False,"publication_attempted":False,
        "main_acceptance_claimed":False,"cap_witness":False,"P196_resolved":False}
    write_json(out/"acceptance_receipt.json",outcome)
    return outcome

def run(config_path,original,out):
    need(out.resolve()!=REPO and not out.resolve().is_relative_to(REPO),"Artifacts must be outside tracked source.")
    out.mkdir(parents=True,exist_ok=True)
    need(not (out/"RUN_INTENT.json").exists(),"Existing intent forbids an identical retry.")
    config=json.loads(config_path.read_bytes())
    write_json(out/"RUN_INTENT.json",{"status":"INTENT_BEFORE_AUTHENTICATION",
        "configuration_sha256":file_sha(config_path),"official_verify_invocations_maximum":1,
        "separate_full_build":False,"ready_value":config.get("ready"),"P196_resolved":False})
    original_before=None;state=None
    try:
        head,base=authenticate_bootstrap(config,out)
        profile,projects=check_profile(config)
        original_before=authenticate_artifact(config,original,out,head)
        export=original/config["upstream"]["export_relative_path"]
        need(export.resolve().is_relative_to(original.resolve()),"Export escaped original artifact.")
        sys.path.insert(0,str(REPO/"tools"))
        import lean_source
        state=restore(REPO,export,config["upstream"],profile,config["policy"],lean_source.imports,out)
        clean()
        historical_inputs(config,out,head)
        prepared=prepare_catalog(config,out,head,base)
        check_profile(config)
        environment=os.environ.copy()
        environment.update(LEAN_NUM_THREADS="1",KERNEL_REPLAY_JOBS="1",
                           KERNEL_REPLAY_BATCH_SIZE="1",KERNEL_REPLAY_BUDGET_MIN="270")
        environment.pop("KERNEL_REPLAY_CHUNK_SIZE",None)
        need(state["required_modules"],"No old import closure was selected.")
        run_once(["lake","--no-build","build",*state["required_modules"]],REPO/"lean",
                 out/"processes/cache_only_preflight","lake_no_build_import_preflight",prepared,1200,
                 env=environment,lean_limits=True,forbidden_old_modules=state["preserved_modules"])
        write_json(out/"IMPORT_COMPARE_PREFLIGHT.json",compare_old(REPO,state,profile["source_modules"]))
        clean()
        command=["python3","tools/verify.py","--changed",base,"--report-json",
                 str(out/"round_0001/verification.json")]
        official_error=None
        try:
            run_once(command,REPO,out/"processes/official_verify","official_verify",prepared,330*60,
                     env=environment,lean_limits=True,forbidden_old_modules=state["preserved_modules"])
        except BaseException as exc:
            official_error=exc
        finally:
            exit_path=out/"processes/official_verify/exit_receipt.json"
            if exit_path.exists(): copy_exact(exit_path,out/"round_0001/verification_exit.json")
            try:
                comparison=compare_old(REPO,state,profile["source_modules"],after_verify=True)
            except BaseException as exc:
                comparison={"status":"OLD_IMPORT_COMPARISON_FAILED","type":type(exc).__name__,
                            "error":str(exc),"after_official_verification":True}
            write_json(out/"IMPORT_COMPARE_AFTER.json",comparison)
        if official_error is not None: raise official_error
        need(comparison["status"]=="OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED",
             "Old accepted import artifacts changed; no acceptance is issued.")
        outcome=accept(config,profile,projects,out,prepared,base)
        run_once(["python3","-B",str(REPO/config["runtime"]["preserver"]["path"]),str(out),str(config_path)],
                 REPO,out/"processes/preserve_accepted","preserve_accepted_objects",prepared,1200)
        export_receipt=json.loads((out/"accepted_objects_receipt.json").read_bytes())
        need(export_receipt["status"]=="ACCEPTED_SOURCE_AND_IMPORT_OBJECTS_PRESERVED",
             "Accepted object preservation did not finish.")
        write_json(out/"COMPLETE.json",{"status":"INCREMENTAL_CANONICAL_PASS_AND_OBJECTS_PRESERVED",
            "profile":profile["name"],"acceptance_sha256":file_sha(out/"acceptance_receipt.json"),
            "accepted_export_receipt_sha256":file_sha(out/"accepted_objects_receipt.json"),
            "official_verify_invocations":1,"separate_full_build":False,
            "new_source_modules":profile["module_count"],"new_endpoints":profile["endpoint_count"],
            "P196_resolved":False})
        print(json.dumps(outcome,sort_keys=True),flush=True)
    except BaseException as exc:
        if not (out/"FAILURE.json").exists():
            write_json(out/"FAILURE.json",{"status":"ACTUAL_INCREMENTAL_GATE_OR_PRESERVATION_FAILURE",
                "type":type(exc).__name__,"error":str(exc),"traceback":traceback.format_exc(),
                "partial_outputs_and_actual_receipts_preserved":True,
                "acceptance_if_any_remains_only_in_its_original_receipt":True,
                "identical_retry_authorized":False,"P196_resolved":False})
        raise
    finally:
        if original_before is not None:
            after=inventory(original)
            write_json(out/"ORIGINAL_ARTIFACT_AFTER.json",{"files":after,"unchanged":after==original_before})
            need(after==original_before,"Original downloaded artifact changed.")

if __name__=="__main__":
    need(len(sys.argv)==4,"Usage: control.py ACTIVATION.json ORIGINAL_ARTIFACT OUTPUT_DIRECTORY")
    run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve())
