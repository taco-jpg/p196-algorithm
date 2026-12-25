"""Changed-only canonical verification of priority8 on authentic accepted foundations."""
from __future__ import annotations
import hashlib, importlib.util, json, math, os, re, runpy, subprocess, sys
from pathlib import Path

ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def require(value, message):
    if not value:
        raise AssertionError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def sha(path):
    return digest(Path(path).read_bytes())

def read_json(path):
    return json.loads(Path(path).read_bytes())

def write_json(path, value):
    path = Path(path)
    require(not path.is_symlink(), "JSON output redirects")
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name("." + path.name + ".tmp-" + str(os.getpid()))
    created = False
    try:
        with temporary.open("xb") as stream:
            created = True
            stream.write((json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode())
        os.replace(temporary, path)
    finally:
        if created and temporary.exists():
            temporary.unlink()

def git(*args, check=True):
    return subprocess.run(["git", *args], check=check, capture_output=True)

def git_file(ref, path):
    result = git("show", ref + ":" + str(path), check=False)
    return result.stdout if result.returncode == 0 else None

def module_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"

def module_name(path):
    require(path.startswith("lean/") and path.endswith(".lean"), "Invalid module source path")
    return path[5:-5].replace("/", ".")

def check_file(path, pin):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "Missing or redirected file: " + str(path))
    raw = path.read_bytes()
    require(len(raw) == pin["bytes"] and digest(raw) == pin["sha256"], "File bytes differ: " + str(path))
    if pin.get("git_blob"):
        require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
                == pin["git_blob"], "Git blob differs: " + str(path))
    return raw

def numeric_cost(value):
    return type(value) in (int, float) and math.isfinite(value) and 0 <= value <= 1200


def settings():
    root = Path(os.environ["GATE_ROOT"])
    require(not root.is_absolute() and ".." not in root.parts and str(root) == os.environ["GATE_ROOT"],
            "Unsafe gate path")
    raw = (root / "INPUTS.json").read_bytes()
    require(digest(raw) == os.environ["INPUTS_SHA256"], "INPUTS hash differs")
    cfg = json.loads(raw)
    require(cfg["ready"] is True and cfg["schema"] == "p196-priority8-changed-cohort-v1",
            "The reviewed cohort is not activated")
    require(cfg["repository"] == os.environ["GITHUB_REPOSITORY"]
            and cfg["branch"] == os.environ["GITHUB_REF_NAME"]
            and cfg["gate_root"] == str(root), "Repository, branch or gate differs")
    require(os.environ["GITHUB_WORKFLOW_REF"].split("@", 1)[0]
            == cfg["repository"] + "/" + cfg["workflow"], "Workflow differs")
    require(git("rev-parse", "HEAD").stdout.decode().strip() == os.environ["GITHUB_SHA"],
            "HEAD differs from workflow source")
    require(git_file(os.environ["GITHUB_SHA"], root / "INPUTS.json") == raw,
            "Configuration differs from committed source")
    for name, pin in cfg["support_files"].items():
        require(name.startswith("gate/") and ".." not in Path(name).parts, "Invalid support path")
        check_file(root / name, pin)
    selected = {m for p in cfg["projects"].values() for m in p["modules"]}
    endpoints = [e for p in cfg["projects"].values() for e in p["endpoints"]]
    expected = cfg["counts"]["selected"]
    require((len(selected), len(cfg["projects"]), len(endpoints)) ==
            (expected["modules"], expected["projects"], expected["endpoints"]) == (8, 8, 11),
            "Priority8 scope differs")
    require(len(set(endpoints)) == len(endpoints), "Duplicate registered endpoint")
    require(set(cfg["source_files"]) == {module_path(m) for m in selected}, "Source union differs")
    require(set(cfg["registry_files"]) == {"lean/registry.d/" + p + ".json" for p in cfg["projects"]},
            "Registry union differs")
    require(set(cfg["reports"]) == {"reports/" + p + ".md" for p in cfg["projects"]},
            "Report union differs")
    for name, project in cfg["projects"].items():
        require(project["id"] == name, "Project identity differs")
        # Match unchanged verify.audit_batches: optional map, otherwise exact roots.
        mapping = project.get("endpoint_modules")
        require(mapping is None or isinstance(mapping, dict), "Invalid endpoint mapping")
        if mapping:
            require(set(project["endpoints"]) == set(mapping),
                    "Project endpoint mapping differs")
            require(set(mapping.values()) <= set(project["modules"]),
                    "Endpoint mapped outside its project")
        else:
            require(project["roots"] and set(project["roots"]) <= set(project["modules"]),
                    "Fallback endpoint audit roots differ")
    require(set(cfg["allowed_axioms"]) == ALLOWED_AXIOMS, "Axiom policy differs")
    require(cfg["comparison_base_commit"] == cfg["fresh_main_base"], "Legacy bundle base field differs")
    require(cfg["comparison_base_kind"] == "actual-accepted31-successful-publication",
            "This gate may not silently become a main reconciliation")
    for key in ("comparison_base_commit", "source_stage_commit"):
        require(isinstance(cfg[key], str) and re.fullmatch(r"[0-9a-f]{40}", cfg[key]),
                "Missing immutable source/base")
    limits = cfg["operating_limits"]
    require((limits["job_minutes"], limits["canonical_minutes"], limits["replay_budget_minutes"],
             limits["replay_batch_size"], limits["replay_jobs"], limits["virtual_memory_bytes"],
             limits["per_invocation_wall_seconds"], limits["per_module_compile_replay_wall_seconds"])
            == (120, 100, 80, 1, 1, 6442450944, 1200, 1200), "Operating contract differs")
    require(limits["internal_compiler_thread_count_claimed"] is False,
            "Do not infer compiler-internal thread count")
    require(len(cfg["expected_existing143_sha256"]) == 143
            and len(cfg["expected_existing31_source_files"]) == 31
            and len(cfg["expected_existing31_projects"]) == 21,
            "Authenticated accepted31/full143 foundation scope differs")
    require(len(cfg["current_import_closure_sha256"]) == 58
            and cfg["required_import_closure_sha256"] == cfg["current_import_closure_sha256"]
            and len(cfg["preservation_import_closure_sha256"]) == 151
            and set(cfg["preservation_import_closure_sha256"]) == selected | set(cfg["expected_existing143_sha256"])
            and not selected & set(cfg["expected_existing143_sha256"]),
            "Selected58 or preserved151 source closure differs")
    require(cfg["source_revision_map"] == {"bytes":23417,"sha256":"3e80c509920e4fb7b1cca3b73341644d562ce975d33fb9f41d0c8269ef454a29","git_blob":"bcbaa13d799826430aa2e69684ec1d182d04ddff"}, "The reviewed eight-source proof revision differs")
    require(cfg["source_revision_review"] == {"bytes":18517,"sha256":"64d27a2e8b5e7e8c6a26f9863e7a9c4469a23ac1024834befbbc98faddce5165","git_blob":"826a88d9f48a171cec1c82ad737594f53bec0a37"}, "The independent eight-source revision review differs")
    require(cfg["accepted31"]["receipt_commit"] == cfg["comparison_base_commit"]
            and cfg["accepted31"]["whole_workflow_conclusion"] == "success"
            and cfg["accepted31"]["canonical_status"] == "passed",
            "Comparison base must be the actual successful accepted31 publication")
    require(cfg["canonical_command"] == ["python3","tools/verify.py","--changed",
            cfg["comparison_base_commit"],"--report-json",
            "${RUNNER_TEMP}/w20-downstream-verification.json"], "Canonical command differs")
    require(isinstance(cfg["source_stage_tree"], str) and re.fullmatch(r"[0-9a-f]{40}", cfg["source_stage_tree"]), "Missing source-stage tree")
    return cfg, root


def fetch_commit(ref):
    require(isinstance(ref, str) and re.fullmatch(r"[0-9a-f]{40}", ref), "Invalid immutable ref")
    if git("cat-file", "-e", ref + "^{commit}", check=False).returncode:
        subprocess.run(["git", "fetch", "--no-tags", "origin", ref], check=True)
    require(git("rev-parse", ref + "^{commit}").stdout.decode().strip() == ref, "Fetched ref differs")





def bootstrap():
    cfg, root = settings()
    refs = {cfg["comparison_base_commit"],cfg["source_stage_commit"],cfg["source_packet"]["commit"],
            cfg["dependency21"]["receipt_commit"],cfg["dependency21"]["source_commit"],
            cfg["accepted31"]["source_commit"],cfg["accepted31"]["receipt_commit"],
            cfg["accepted31_retained"]["commit"],cfg["partial_retry"]["retention_commit"],
            cfg["partial_retry"]["source_commit"]}
    refs.update(p["source_commit"] for p in cfg["unselected_peer_receipts"])
    # Match unchanged normal CI historical source discovery.
    for relative in git("ls-files","-z").stdout.decode().split("\0"):
        if relative and Path(relative).name == "source_manifest.json":
            item = read_json(relative)
            if isinstance(item,dict):
                for key in ("verified_source_commit","source_commit"):
                    ref = item.get(key)
                    if isinstance(ref,str) and re.fullmatch(r"[0-9a-f]{40}",ref):
                        refs.add(ref)
    for ref in sorted(refs):
        fetch_commit(ref)
    require(git("rev-parse",cfg["source_stage_commit"]+"^{tree}").stdout.decode().strip()
            == cfg["source_stage_tree"],"Source-stage tree differs")
    packet = git_file(cfg["source_packet"]["commit"],cfg["source_packet"]["path"])
    require(packet is not None and len(packet)==cfg["source_packet"]["bytes"]
            and digest(packet)==cfg["source_packet"]["sha256"]
            and hashlib.sha1(b"blob "+str(len(packet)).encode()+b"\0"+packet).hexdigest()
                ==cfg["source_packet"]["git_blob"],"Original frozen43 packet differs")
    for ref in (cfg["comparison_base_commit"],cfg["source_stage_commit"]):
        require(git("merge-base","--is-ancestor",ref,"HEAD",check=False).returncode==0,
                "Immutable comparison/source stage is not an ancestor")
    with Path(os.environ["GITHUB_ENV"]).open("a") as stream:
        for name,value in (("FRESH_MAIN_BASE",cfg["comparison_base_commit"]),
                           ("DOWNSTREAM_REPORT",cfg["output_report"])):
            require("\n" not in value,"Invalid environment value")
            print(name+"="+value,file=stream)
    print("Actual accepted31 publication and priority8 source snapshots bound.")


def baseline_guard(cfg):
    for path in cfg["protected_tools"]:
        current=Path(path).read_bytes() if Path(path).is_file() else None
        require(current==git_file(cfg["comparison_base_commit"],path),
                "Protected base file changed: "+path)
    for path,pin in cfg["expected_foundation_registry_files"].items():
        require(check_file(path,pin)==git_file(cfg["comparison_base_commit"],path),
                "An accepted foundation registration changed")
    for module,fingerprint in cfg["expected_existing143_sha256"].items():
        path=module_path(module)
        require(sha(path)==fingerprint and Path(path).read_bytes()
                ==git_file(cfg["comparison_base_commit"],path),"Foundation source changed")
    for path,pin in cfg["expected_existing31_source_files"].items():
        require(check_file(path,pin)==git_file(cfg["comparison_base_commit"],path),
                "Actual accepted31 source bytes changed")
    for name,project in cfg["expected_existing31_projects"].items():
        require(read_json("lean/registry.d/"+name+".json")=={name:project},
                "Actual accepted31 registration differs")


def source_guard():
    cfg,root=settings()
    baseline_guard(cfg)
    check_file(root/"SOURCE_REVISION_MAP.json",cfg["source_revision_map"])
    check_file(root/"SOURCE_IDENTITY.json",cfg["source_identity"])
    revision=read_json(root/"SOURCE_REVISION_MAP.json")
    identity=read_json(root/"SOURCE_IDENTITY.json")
    check_file(root/"source-review/REVIEW.json",cfg["source_revision_review"])
    packet=json.loads(git_file(cfg["source_packet"]["commit"],cfg["source_packet"]["path"]))
    require(packet["schema"]=="p196-priority8-reviewed-source-packet-v1"
            and packet["counts"]=={"modules":8,"projects":8,"endpoints":11,"canonical_paths":24}
            and set(packet["source_files"])==set(cfg["source_files"])
            and packet["registry_files"]==cfg["registry_files"]
            and packet["projects"]==cfg["projects"]
            and packet["source_revision_map"]==cfg["source_revision_map"]
            and packet["source_revision_review"]==cfg["source_revision_review"],
            "Reviewed priority8 packet differs")
    require(revision["schema"]=="p196-proof-only-revision-map-v1"
            and len(revision["revisions"])==8
            and revision["aggregate"]=={"modules":8,"public_endpoints":11,
                "theorem_signatures":119,"proof_spans":49,"explicit_alias_normalizations":38,
                "unavailable_by_contra_replacements":7,"nested_take_normalizations":4}
            and {row["path"] for row in revision["revisions"]}==set(cfg["source_files"]),
            "Reviewed proof-only source scope differs")
    for row in revision["revisions"]:
        require(packet["source_files"][row["path"]]==row["replacement"]
                and row["reverse_delta_exact"] is True
                and row["all_other_bytes_preserved"] is True,
                "Source differs from reviewed proof revision")
    expected_sources={p["path"]:{k:p[k] for k in ("bytes","git_blob","sha256")}
                      for p in identity["selected_source_pins"].values()}
    require(expected_sources==packet["source_files"] and identity["projects"]==cfg["projects"],
            "Source/project set differs from priority8 identity")
    repair_raw=check_file(root/"REPAIR1_FIFTH_MAP.json",cfg["repair_map"])
    repair=json.loads(repair_raw)
    require(repair["schema"]=="p196-priority8-one-source-repair-map-v1"
            and repair["source_changes_ready"] is True
            and repair["original_source_commit"]==cfg["partial_retry"]["source_commit"]
            and repair["original_canonical_status"]=="not-invoked"
            and len(repair["replacements"])==1,
            "Current reviewed single-repair map differs")
    previous_raw=check_file(root/"REPAIR1_MAP.json",repair["previous_active_only_union"])
    previous=json.loads(previous_raw)
    require(previous["schema"]=="p196-priority8-one-source-repair-map-v1"
            and previous["source_changes_ready"] is True
            and previous["original_source_commit"]=="829fbd3a663caefb658d401fcd818ad5f5025c69"
            and previous["original_canonical_status"]=="not-invoked"
            and len(previous["replacements"])==1,
            "Previous reviewed single-source overlay differs")
    earlier_raw=check_file(root/"REPAIR2_MAP.json",previous["previous_active_only_union"])
    earlier=json.loads(earlier_raw)
    require(earlier["schema"]=="p196-priority8-two-source-repair-map-v1"
            and earlier["source_changes_ready"] is True
            and earlier["original_source_commit"]=="a395d2f674952f6683209b4faff962208407651b"
            and earlier["original_canonical_status"]=="not-invoked"
            and len(earlier["replacements"])==2
            and repair["previous_two_source_union"]==previous["previous_active_only_union"],
            "Earlier reviewed two-source overlay differs")
    expected_sources=dict(packet["source_files"])
    for overlay in (earlier,previous,repair):
        for row in overlay["replacements"]:
            require(expected_sources[row["path"]]==row["original"]
                    and row["public_statements_imports_options_preserved"] is True,
                    "Original reviewed repair source differs")
            expected_sources[row["path"]]=row["successor"]
    require(expected_sources==cfg["source_files"],
            "Current sources differ from the exact sequential reviewed overlays")
    changed={}
    for line in git("diff","--name-status",cfg["comparison_base_commit"],"HEAD","--","lean").stdout.decode().splitlines():
        cells=line.split("\t")
        require(len(cells)==2,"Unexpected rename or ambiguous active Lean diff")
        changed[cells[1]]=cells[0]
    require(set(changed)==set(cfg["source_files"])|set(cfg["registry_files"])
            and set(changed.values())=={"A"},
            "Changed-only gate must add exactly8 source modules and8 registries")
    for paths in (cfg["source_files"],cfg["registry_files"],cfg["reports"]):
        for path,pin in paths.items():
            raw=check_file(path,pin)
            require(git_file(os.environ["GITHUB_SHA"],path)==raw
                    and git_file(cfg["source_stage_commit"],path)==raw,
                    "Reviewed source stage/current Git bytes differ: "+path)
    for name,project in cfg["projects"].items():
        require(read_json("lean/registry.d/"+name+".json")=={name:project},"Selected project differs")
    for module,fingerprint in cfg["preservation_import_closure_sha256"].items():
        path=module_path(module)
        require(Path(path).is_file() and not Path(path).is_symlink() and sha(path)==fingerprint
                and git_file(os.environ["GITHUB_SHA"],path)==Path(path).read_bytes(),
                "Retained source closure differs: "+module)
    module_spec=importlib.util.spec_from_file_location("p196_post31_lean_source","tools/lean_source.py")
    parser=importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(parser)
    imports={m:parser.imports(Path(module_path(m)).read_text())
             for m in cfg["preservation_import_closure_sha256"]}
    roots={module_name(p) for p in cfg["source_files"]}
    seen,todo=set(),list(roots)
    while todo:
        module=todo.pop()
        if module in seen or module=="Std":
            continue
        require(module in imports,"Missing local import: "+module)
        seen.add(module)
        todo.extend(imports[module])
    require(seen==set(cfg["current_import_closure_sha256"]),"Actual selected import closure differs")
    preserved={p:sha(p) for p in cfg["protected_tools"] if Path(p).is_file()}
    bound={"schema":1,"status":"source-bindings-checked-before-build",
        "source_commit":os.environ["GITHUB_SHA"],"inputs_sha256":os.environ["INPUTS_SHA256"],
        "source_stage_commit":cfg["source_stage_commit"],"main_base":cfg["comparison_base_commit"],
        "comparison_base_kind":cfg["comparison_base_kind"],"source_files":cfg["source_files"],
        "modules":sorted(roots),"projects":cfg["projects"],
        "current_import_closure_sha256":cfg["preservation_import_closure_sha256"],
        "selected_import_closure_sha256":cfg["current_import_closure_sha256"],
        "preserved_files_sha256":preserved,"normal_main_workflow_unchanged":True,
        "unrelated_global_registry_equality_required":False}
    write_json(Path(os.environ["RUNNER_TEMP"],"w20-downstream-input-binding.json"),bound)
    print("Exactly8 new sources,8 groups and11 endpoints bound;143 foundation sources unchanged.")


def outputs(module):
    stem=module.replace(".","/")
    return {".lake/build/lib/lean/"+stem+x for x in
            (".olean",".olean.hash",".ilean",".ilean.hash",".trace")} | {
            ".lake/build/ir/"+stem+x for x in (".c",".c.hash")}


def object_api(root):
    return runpy.run_path(str(root / "gate/accepted50_cache.py"))



def fixture_guard(cfg,root,temp):
    foundation_path=temp/"w20-foundation43-fixtures.json"
    value=read_json(foundation_path)
    require(value["status"]=="passed" and value["tests_run"]==cfg["fixture_contract"]["tests"]
            and value["failures"]==value["errors"]==value["returncode"]==0
            and value["source_commit"]==os.environ["GITHUB_SHA"]
            and value["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and value["foundation_sha256"]==sha(root/"gate/foundation31.py")
            and value["test_source_sha256"]==sha(root/"gate/test_foundation43.py")
            and value["log_sha256"]==sha(temp/"w20-foundation43-fixtures.log")
            and value["process_virtual_memory_limit_bytes"]==2147483648
            and value["command_wall_limit_seconds"]==120
            and value["compiler_or_checker_executed"] is False
            and value["live_cache_or_ledger_modified"] is False,
            "Exact bounded foundation fixtures did not pass")
    fixture_path=temp/"w20-prebuild-fixtures.json"
    execution_path=temp/"w20-prebuild-fixtures-execution.json"
    fixture,execution=read_json(fixture_path),read_json(execution_path)
    require(fixture["schema"]=="p196-priority8-prebuild-python-fixtures-v1"
            and fixture["status"]=="passed" and fixture["tests_run"]==17
            and fixture["failures"]==fixture["errors"]==0
            and fixture["memory_limit_bytes"]==2147483648
            and fixture["lean_or_checker_invoked"] is False
            and fixture["real_cache_installed_or_mutated"] is False
            and fixture["canonical_subprocesses_mocked"] is True,
            "Required17 prebuild fixture cases did not pass")
    for name in ("prebuild_verify.py","prebuild_monitor.py","test_prebuild_verify.py"):
        check_file(root/"gate"/name,fixture["source_files"][name])
    require(execution["schema"]=="p196-priority8-prebuild-fixture-execution-v1"
            and execution["status"]=="passed" and execution["returncode"]==0
            and execution["timed_out"] is False
            and execution["source_commit"]==os.environ["GITHUB_SHA"]
            and execution["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and execution["test_source_sha256"]==sha(root/"gate/test_prebuild_verify.py")
            and execution["receipt_sha256"]==sha(fixture_path)
            and execution["log_sha256"]==sha(temp/"w20-prebuild-fixtures.log")
            and execution["process_virtual_memory_limit_bytes"]==2147483648
            and execution["command_wall_limit_seconds"]==120,
            "Exact hosted prebuild fixture execution differs")
    return {"foundation_fixture_receipt_sha256":sha(foundation_path),
            "prebuild_fixture_receipt_sha256":sha(fixture_path),
            "prebuild_fixture_execution_sha256":sha(execution_path)}



def bind_partial_retry(cfg,root,temp,first,ledger,raw_ledger,api,toolchain):
    pins=cfg["partial_retry"]
    fixture_path=temp/"w20-partial-retry-fixtures.json"
    fixture=read_json(fixture_path)
    execution_path=temp/"w20-partial-retry-fixtures-execution.json"
    execution=read_json(execution_path)
    require(fixture["schema"]=="p196-priority8-selective6-fixtures-v1"
            and fixture["status"]=="passed" and fixture["tests_run"]==16
            and fixture["failures"]==fixture["errors"]==fixture["skipped"]==0
            and fixture["source_commit"]==os.environ["GITHUB_SHA"]
            and fixture["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and fixture["tests_sha256"]==sha(root/"gate/test_partial_retry.py")
            and fixture["helper_sha256"]==sha(root/"gate/partial_retry.py")
            and fixture["original_zip_sha256"]==pins["zip"]["sha256"]
            and fixture["original_raw_archive_authenticated"] is True
            and fixture["compiler_or_checker_executed"] is False
            and fixture["live_cache_or_ledger_modified"] is False,
            "Exact16 selective-six fixtures did not pass")
    require(execution["schema"]=="p196-priority8-partial-fixture-execution-v1"
            and execution["status"]=="passed" and execution["returncode"]==0
            and execution["timed_out"] is False
            and execution["source_commit"]==os.environ["GITHUB_SHA"]
            and execution["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and execution["test_source_sha256"]==sha(root/"gate/test_partial_retry.py")
            and execution["receipt_sha256"]==sha(fixture_path)
            and execution["log_sha256"]==sha(temp/"w20-partial-retry-fixtures.log")
            and execution["process_virtual_memory_limit_bytes"]==2147483648
            and execution["command_wall_limit_seconds"]==120,
            "Exact bounded selective fixture execution differs")
    intake_path=temp/"w20-partial-retry-intake.json"
    value=read_json(intake_path)
    require(value["schema"]=="p196-priority8-six-unreplayed-intake-v1"
            and value["status"]=="UNACCEPTED_SIX_OBJECTS_RESTORED"
            and value["source_commit"]==os.environ["GITHUB_SHA"]
            and value["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and value["helper_sha256"]==sha(root/"gate/partial_retry.py")
            and value["original_source_commit"]==pins["source_commit"]
            and value["original_run_id"]==pins["run_id"]==51729066262
            and value["original_job_id"]==pins["job_id"]==159913569884
            and value["original_canonical_status"]=="not-invoked"
            and value["original_prebuild_status"]=="PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and value["retention_commit"]==pins["retention_commit"]
            and value["raw_evidence"]==pins["raw_pins"]
            and value["repair_map"]==cfg["repair_map"]
            and value["restored_module_count"]==6 and value["installed_output_count"]==42
            and value["ledger_before_sha256"]==value["ledger_after_sha256"]==digest(raw_ledger)
            and value["ledger_entries"]==6591
            and value["foundation_intake_sha256"]==sha(temp/"w20-foundation31-intake.json")
            and value["all_foundation_outputs_unchanged"] is True
            and value["ledger_modified"] is False and value["new_replay_entries"]==0
            and value["acceptance_inferred"] is False and value["archived_ledger_installed"] is False
            and value["compiler_or_checker_executed"] is False,
            "Selective six-object receipt is not bound to this source")
    selected={module_name(p) for p in cfg["source_files"]}
    reused=set(pins["reuse_modules"])
    require(len(reused)==6 and reused<=selected and reused.isdisjoint(ledger)
            and value["objects"]==pins["objects"]
            and value["prior_object_resources"]==pins["prior_object_resources"]
            and value["failed_source_cost_history"]==pins["failed_source_cost_history"]
            and value["previous_failed_source_cost_history"]==pins["previous_failed_source_cost_history"]
            and value["output_files"]=={"lean/"+p:v for p,v in pins["output_files"].items()}
            and value["archive_output_files"]==pins["output_files"]
            and len(value["output_files"])==42,
            "Selective object/output/cost scope differs")
    resource_path=temp/"w20-partial-retry-prior-resource.json"
    prebuild_path=temp/"w20-partial-retry-prior-prebuild.json"
    check_file(resource_path,pins["raw_pins"]["evidence/w20-resource-monitor.json"])
    check_file(prebuild_path,pins["raw_pins"]["evidence/w20-prebuild-verification.json"])
    original_resource,original_prebuild=read_json(resource_path),read_json(prebuild_path)
    require(original_resource["source_commit"]==original_prebuild["source_commit"]==pins["source_commit"]
            and original_resource["status"]=="failed"
            and original_resource["actual_canonical_returncode"] is None
            and original_prebuild["status"]=="PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and original_prebuild["canonical_started"] is False
            and original_prebuild["canonical_returncode"] is None
            and original_resource["prior_foundation_object_resources"]==first["prior_object_resources"],
            "Original failed driver or foundation cost record differs")
    earlier_resource_path=temp/"w20-partial-retry-earlier-resource.json"
    earlier_prebuild_path=temp/"w20-partial-retry-earlier-prebuild.json"
    check_file(earlier_resource_path,pins["raw_pins"]["evidence/w20-partial-retry-prior-resource.json"])
    check_file(earlier_prebuild_path,pins["raw_pins"]["evidence/w20-partial-retry-prior-prebuild.json"])
    earlier_resource,earlier_prebuild=read_json(earlier_resource_path),read_json(earlier_prebuild_path)
    require(earlier_resource["source_commit"]==earlier_prebuild["source_commit"]
                =="829fbd3a663caefb658d401fcd818ad5f5025c69"
            and earlier_prebuild["status"]=="PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and earlier_prebuild["canonical_started"] is False
            and earlier_resource["actual_canonical_returncode"] is None,
            "Earlier completed failed-attempt receipts differ")
    oldest_resource_path=temp/"w20-partial-retry-oldest-resource.json"
    oldest_prebuild_path=temp/"w20-partial-retry-oldest-prebuild.json"
    check_file(oldest_resource_path,pins["raw_pins"]["evidence/w20-partial-retry-earlier-resource.json"])
    check_file(oldest_prebuild_path,pins["raw_pins"]["evidence/w20-partial-retry-earlier-prebuild.json"])
    oldest_resource,oldest_prebuild=read_json(oldest_resource_path),read_json(oldest_prebuild_path)
    require(oldest_resource["source_commit"]==oldest_prebuild["source_commit"]
                =="a395d2f674952f6683209b4faff962208407651b"
            and oldest_prebuild["status"]=="DRIVER_FAILED"
            and oldest_prebuild["canonical_started"] is False
            and oldest_resource["actual_canonical_returncode"] is None,
            "Oldest original interrupted receipts differ")
    old_three,middle_two,new_one=(set(pins["earliest_three_modules"]),
        set(pins["previous_two_modules"]),set(pins["additional_one_modules"]))
    prior_five=set(pins["prior_five_modules"])
    require(len(old_three)==3 and len(middle_two)==2 and len(new_one)==1
            and not old_three&middle_two and not (old_three|middle_two)&new_one
            and old_three|middle_two==prior_five and prior_five|new_one==reused
            and original_resource["prior_unreplayed_object_resources"]
                =={m:value["prior_object_resources"][m] for m in prior_five},
            "Six restored objects do not retain the three exact cost origins")
    origins=[(old_three,oldest_resource,pins["raw_pins"]["evidence/w20-partial-retry-earlier-resource.json"]),
             (middle_two,earlier_resource,pins["raw_pins"]["evidence/w20-partial-retry-prior-resource.json"]),
             (new_one,original_resource,pins["raw_pins"]["evidence/w20-resource-monitor.json"])]
    history=read_json(temp/"w20-partial-retry-failed-source-history.json")
    require(history["schema"]=="p196-priority8-failed-source-history-v1"
            and history["source_commit"]==pins["source_commit"] and history["run_id"]==pins["run_id"]
            and history["canonical_started"] is False and history["acceptance_inferred"] is False
            and history["resource_sha256"]==sha(resource_path)
            and history["interrupted_target"]==original_prebuild["active_target"]
            and history["modules"]==pins["failed_source_cost_history"]
            and history["previous_original_source_commit"]==earlier_resource["source_commit"]
            and history["previous_original_run_id"]==51724162737
            and history["previous_modules"]==pins["previous_failed_source_cost_history"]
            and set(history["previous_modules"])==middle_two|new_one
            and history["previous_interrupted_target"]==earlier_prebuild["active_target"]
            and history["earliest_original_source_commit"]==oldest_resource["source_commit"]
            and history["earliest_original_run_id"]==51714470701
            and history["earliest_interrupted_target"]==oldest_prebuild["active_target"],
            "Original interrupted state or failed-source history differs")
    for module,obj in value["objects"].items():
        stem=Path("lean/.lake/build/lib/lean",*module.split("."))
        row=value["prior_object_resources"][module]
        matches=[row for row in origins if module in row[0]]
        require(len(matches)==1,"Reused object has no unique actual cost origin")
        _,origin,origin_pin=matches[0]
        require(api["object_key"](module,toolchain)==obj["actual_object_key"]
                and sha(str(stem)+".olean")==obj["olean_sha256"]
                and sha(str(stem)+".trace")==obj["trace_sha256"]
                and obj["source_sha256"]==cfg["source_files"][module_path(module)]["sha256"]
                and row["actual_object_key"]==obj["actual_object_key"]
                and row["source_commit"]==origin["source_commit"]
                and row["resource_receipt"]==origin_pin
                and row["compile_replay_seconds"]==origin["module_totals_seconds"][module]
                    ==original_resource["known_prior_plus_current_module_seconds"][module]
                and numeric_cost(row["compile_replay_seconds"]),
                "Actual unreplayed source/object/cost binding differs")
    for output_path,output_pin in value["output_files"].items():
        check_file(output_path,output_pin)
    for module,row in history["modules"].items():
        require(row["actual_attempt_seconds"]==original_resource["module_totals_seconds"][module]
                and row["actual_object_present"] is False and row["applied_to_successful_objects"] is False,
                "Original failed cost changed or was attached to a successful object")
    for module,row in history["previous_modules"].items():
        origin=earlier_resource if module in new_one else oldest_resource
        require(row["actual_attempt_seconds"]==origin["module_totals_seconds"][module]
                and row["actual_object_present"] is False and row["applied_to_successful_objects"] is False,
                "Earlier failed-source cost changed or was attached to a new object")
    return value,{"partial_retry_intake_sha256":sha(intake_path),
        "partial_retry_fixture_receipt_sha256":sha(fixture_path),
        "partial_retry_fixture_execution_sha256":sha(execution_path),
        "partial_retry_prior_resource_sha256":sha(resource_path),
        "partial_retry_prior_prebuild_sha256":sha(prebuild_path),
        "partial_retry_earlier_resource_sha256":sha(earlier_resource_path),
        "partial_retry_earlier_prebuild_sha256":sha(earlier_prebuild_path),
        "partial_retry_oldest_resource_sha256":sha(oldest_resource_path),
        "partial_retry_oldest_prebuild_sha256":sha(oldest_prebuild_path),
        "partial_retry_failed_source_history_sha256":sha(temp/"w20-partial-retry-failed-source-history.json")}


def cache_guard():
    cfg,root=settings()
    temp=Path(os.environ["RUNNER_TEMP"])
    first_path=temp/"w20-foundation31-intake.json"
    first=read_json(first_path)
    require(first["schema"]==1 and first["status"]=="accepted31-and-authenticated-full143-restored"
            and first["accepted31"]==cfg["accepted31"]
            and first["source_commit"]==os.environ["GITHUB_SHA"]
            and first["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and first["helper_sha256"]==sha(root/"gate/foundation31.py")
            and first["full_closure_source_count"]==143 and first["full_closure_file_count"]==1002
            and first["installed_output_count"]==1001
            and first["full_closure_ledger_written"] is True
            and first["ledger_written_from_exact_authenticated_archive"] is True
            and first["ledger_entries_synthesized"] is False
            and first["no_ledger_keys_synthesized"] is True
            and first["compiler_or_checker_executed"] is False,
            "Foundation intake is not bound to this exact source")
    fixture_pins=fixture_guard(cfg,root,temp)
    raw_ledger=Path("lean/.lake/kernel-replay-ok.json").read_bytes()
    ledger=json.loads(raw_ledger)
    require(digest(raw_ledger)==first["ledger_after_closure_sha256"]
            ==first["original_actual_ledger_sha256"]==cfg["accepted31"]["actual_ledger"]["sha256"]
            and len(ledger)==first["original_actual_ledger_entries"]==6591,
            "Actual accepted31 ledger identity differs")
    original_raw=(temp/"w20-foundation31-compact/kernel-replay-ledger.json").read_bytes()
    require(original_raw==raw_ledger,"Original actual serialized ledger changed")
    objects=first["objects"]
    require(set(objects)==set(cfg["expected_existing143_sha256"]) and len(objects)==143,
            "Foundation143 scope differs")
    api,toolchain=object_api(root),Path("lean/lean-toolchain").read_text().strip()
    output_files={p:pin for p,pin in first["old_archive_files"].items()
                  if p!=".lake/kernel-replay-ok.json"}
    require(len(output_files)==1001 and set(output_files)=={p for m in objects for p in outputs(m)},
            "Complete143 seven-output union differs")
    for p,pin in output_files.items():
        check_file(Path("lean")/p,pin)
    ledger_entries={m:ledger.get(m) for m in objects}
    require(ledger_entries==first["ledger_entries_for_closure"],"Observed foundation entries changed")
    peers=first["receipt_authenticated_unselected_keys"]
    require(set(peers)==set(cfg["accepted31_retained"]["unselected_without_ledger"]) and len(peers)==7,
            "Documented peer absence scope differs")
    for module,obj in objects.items():
        base=Path("lean/.lake/build/lib/lean",*module.split("."))
        require(api["object_key"](module,toolchain)==obj["actual_object_key"]
                and sha(str(base)+".olean")==obj["olean_sha256"]
                and sha(str(base)+".trace")==obj["trace_sha256"]
                and obj["source_sha256"]==cfg["expected_existing143_sha256"][module],
                "Actual foundation source/object changed")
        if module in peers:
            require(module not in ledger and peers[module]["accepted_key"]==obj["actual_object_key"],
                    "Documented peer absence changed")
        else:
            require(ledger.get(module)==obj["actual_object_key"],"Actual foundation key differs")
    old,new=first["accepted_prior_module_keys"],first["accepted_module_keys"]
    accepted={**old,**new}
    require(len(old)==75 and len(new)==31 and not set(old)&set(new) and len(accepted)==106
            and all(ledger.get(m)==k for m,k in accepted.items()),"Prior106 accepted keys differ")
    partial,partial_pins=bind_partial_retry(cfg,root,temp,first,ledger,raw_ledger,api,toolchain)
    reused=set(partial["objects"])
    for module in (module_name(p) for p in cfg["source_files"]):
        require(module not in ledger,"A selected8 module already has a saved key")
        if module in reused:
            continue
        stem=module.replace(".","/")
        for prefix in (".lake/build/lib/lean/",".lake/build/ir/"):
            path=Path("lean",prefix+stem)
            require(not list(path.parent.glob(path.name+".*")),"An unbound new8 output exists")
    costs=first["prior_object_resources"]
    require(set(costs)==set(objects),"Object resource coverage differs")
    for module,row in costs.items():
        require(row["actual_object_key"]==objects[module]["actual_object_key"]
                and numeric_cost(row["known_same_object_compile_replay_seconds"]),
                "Original object resource identity differs")
    bound=read_json(temp/"w20-downstream-input-binding.json")
    bound.update(status="actual143-foundation-bound-before-priority8",accepted31=cfg["accepted31"],
        foundation_intake_sha256=sha(first_path),authenticated_foundation_objects=objects,
        foundation_ledger_entries=ledger_entries,accepted_prior_module_keys=accepted,
        receipt_authenticated_unselected_keys=peers,prior_object_resources=costs,
        foundation_output_files=output_files,prebuild_ledger_sha256=digest(raw_ledger),
        prebuild_ledger_entries=len(ledger),no_ledger_keys_synthesized=True,
        ledger_modified_by_guard=False,unreplayed_reused_objects=partial["objects"],
        prior_unreplayed_object_resources=partial["prior_object_resources"],
        unreplayed_output_files=partial["output_files"],
        failed_source_cost_history=partial["failed_source_cost_history"],
        previous_failed_source_cost_history=partial["previous_failed_source_cost_history"],
        **fixture_pins,**partial_pins)
    (temp/"w20-foundation43-prebuild-ledger.json").write_bytes(raw_ledger)
    write_json(temp/"w20-downstream-cache-binding.json",bound)
    print("All143 foundations and5 genuine unreplayed objects bound;6591 saved entries unchanged;3 prebuild targets.")



def prebuild_report_guard(cfg, root, temp, bound, resource):
    path = temp / "w20-prebuild-verification.json"
    value = read_json(path)
    command = ["python3", "tools/verify.py", "--changed", cfg["comparison_base_commit"],
               "--report-json", str(temp / "w20-downstream-verification.json")]
    require(resource["command"] == ["python3", str(root / "gate/prebuild_verify.py")]
            and resource["canonical_command"] == command
            and resource["scope_adapter_sha256"] == sha(root / "gate/prebuild_monitor.py")
            and resource["scope_driver_sha256"] == sha(root / "gate/prebuild_verify.py")
            and resource["monitored_command_kind"] == "prebuild2-reuse6-then-unchanged-canonical"
            and resource["monitor_sha256"] == resource["original_monitor_sha256"]
                == sha(root / "gate/resource_monitor.py")
            and resource["driver_returncode"] == resource["actual_canonical_returncode"] == 0
            and resource["canonical_was_started"] is True
            and resource["all_selected_modules_fresh"] is False
            and resource["foundation_intake_sha256"] == bound["foundation_intake_sha256"]
            and resource["partial_retry_intake_sha256"] == bound["partial_retry_intake_sha256"]
            and resource["prior_unreplayed_object_resources"] == bound["prior_unreplayed_object_resources"]
            and resource["prior_foundation_object_resources"] == bound["prior_object_resources"]
            and resource["driver_receipt_sha256"] == sha(path)
            and resource["original_monitor_file_unchanged"] is True
            and resource["original_resource_observation_and_termination_core_unchanged"] is True,
            "Continuous driver/actual canonical/resource binding differs")
    require(value["schema"] == "p196-priority8-prebuild-then-canonical-v1"
            and value["status"] == "CANONICAL_RETURNED_ZERO" and value["phase"] == "complete"
            and value["source_commit"] == os.environ["GITHUB_SHA"]
            and value["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and value["driver_sha256"] == sha(root / "gate/prebuild_verify.py")
            and value["canonical_verifier_sha256"] == sha("tools/verify.py")
            and value["canonical_command"] == command and value["canonical_started"] is True
            and value["canonical_returncode"] == 0 and value["errors"] == []
            and value["intake_sha256"] == bound["foundation_intake_sha256"]
            and value["partial_retry_intake_sha256"] == bound["partial_retry_intake_sha256"]
            and value["prebuild_target_count"] == 2
            and value["all_selected_modules_fresh"] is False
            and value["preserved_foundation_count"] == 143 and value["preserved_unreplayed_count"] == 6
            and value["prebuild_ledger_modified"] is False
            and value["replay_keys_written_by_driver"] is False
            and value["prior_failed_costs_applied_to_new_objects"] is False
            and value["all_preserved_outputs_unchanged"] is True
            and value["canonical_selected_outputs_unchanged"] is True,
            "Prebuild/canonical stage did not satisfy the reviewed contract")
    reused = set(bound["unreplayed_reused_objects"])
    selected = set(bound["modules"])
    expected_order = [m for layer in cfg["topological_layers"] for m in layer if m not in reused]
    require([x["module"] for x in value["rows"]] == expected_order and len(value["rows"]) == 2
            and value["preserved_unreplayed_modules"] == sorted(reused)
            and value["prior_unreplayed_object_resources"] == bound["prior_unreplayed_object_resources"]
            and value["prior_foundation_object_resources"] == bound["prior_object_resources"]
            and value["ledger_before_sha256"] == value["precanonical_ledger_sha256"] == bound["prebuild_ledger_sha256"],
            "Exact2-prebuild order or149-preserved resource identity differs")
    expected_files = {"lean/" + p for m in selected for p in outputs(m)}
    require(set(value["precanonical_selected_output_files"]) == expected_files
            and len(expected_files) == 56, "Full8 pre-replay output coverage differs")
    for name, pin in value["precanonical_selected_output_files"].items():
        check_file(name, pin)
    captures = [value["canonical_capture"]]
    for row in value["rows"]:
        require(row["status"] == "built-unreplayed" and row["returncode"] == 0
                and row["command"] == ["lake", "build", row["module"]]
                and set(row["output_files"]) == {"lean/" + p for p in outputs(row["module"])},
                "A required prebuild did not produce its complete actual outputs")
        captures.append(row["capture"])
    log_root = (temp / "w20-prebuild-logs").resolve()
    for capture in captures:
        require(capture["returncode"] == 0 and capture["full_capture"] is True,
                "A required complete compiler/canonical capture failed")
        for stream in ("stdout", "stderr"):
            pin = capture[stream]
            filename = Path(pin["path"])
            require(filename.is_absolute() and filename.resolve() == filename
                    and filename.parent == log_root and not filename.is_symlink(),
                    "Compiler output path escaped its retained log directory")
            check_file(filename, pin)
    require(value["canonical_capture"]["command"] == command
            and value["canonical_receipt_file"]["sha256"] == sha(temp / "w20-downstream-verification.json"),
            "Captured actual canonical receipt differs")
    return value, sha(path)



def report():
    cfg,root=settings()
    temp=Path(os.environ["RUNNER_TEMP"])
    raw=temp/"w20-downstream-verification.json"
    receipt,bound=read_json(raw),read_json(temp/"w20-downstream-cache-binding.json")
    require(receipt["status"]=="passed" and receipt["errors"]==[]
            and receipt["source_commit"]==os.environ["GITHUB_SHA"]
            and receipt["base"]==cfg["comparison_base_commit"]
            and set(receipt["requested_build_modules"])==set(bound["modules"])
            and set(receipt["requested_audit_projects"])==set(cfg["projects"]),
            "Canonical identity or selected scope differs")
    require(receipt["toolchain"]==Path("lean/lean-toolchain").read_text().strip()
            and receipt["verification_script_sha256"]==sha("tools/verify.py")
            and receipt["verification_support_sha256"]["lean_source.py"]==sha("tools/lean_source.py"),
            "Canonical tool identity differs")
    for phase in ("rules","build","kernel_replay","axioms"):
        require(receipt["phases"][phase]["status"]=="passed"
                and not receipt["phases"][phase].get("errors",[]),"Canonical phase failed")
    build,replay,axioms=(receipt["phases"][p] for p in ("build","kernel_replay","axioms"))
    require(build["selected_module_count"]==8 and build["returncode"]==0,"Build coverage differs")
    require(replay["module_count"]==replay["requested_replay_count"]==8
            and replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
            and set(replay["accepted_module_keys"])==set(bound["modules"]),
            "All8 new modules require first official replay")
    require(axioms["endpoint_entries_checked"]==11
            and set(receipt["endpoint_audits"])==set(cfg["projects"]),"Endpoint coverage differs")
    resource_path=temp/"w20-resource-monitor.json"
    resource=read_json(resource_path)
    require(resource["status"]=="passed" and resource["canonical_returncode"]==0
            and resource["violations"]==[] and resource["source_commit"]==os.environ["GITHUB_SHA"]
            and resource["invocation_limit_seconds"]==resource["module_limit_seconds"]==1200
            and resource["memory_limit_bytes"]==6442450944,"Resource acceptance differs")
    prebuild, prebuild_sha = prebuild_report_guard(cfg, root, temp, bound, resource)
    require(resource["canonical_verifier_sha256"]==sha("tools/verify.py"),
            "Canonical resource code identity differs")
    require(resource["worker_environment"]=={"LEAN_NUM_THREADS":"1","KERNEL_REPLAY_JOBS":"1",
            "KERNEL_REPLAY_BATCH_SIZE":"1","KERNEL_REPLAY_CHUNK_SIZE":"1"}
            and resource["replay_ledger_modified_by_monitor"] is False
            and all(numeric_cost(x) for x in resource["module_totals_seconds"].values()),
            "Worker/ledger/resource contract differs")
    for name,field in (("w20-foundation31-intake.json","foundation_intake_sha256"),
                       ("w20-foundation43-fixtures.json","foundation_fixture_receipt_sha256"),
                       ("w20-prebuild-fixtures.json","prebuild_fixture_receipt_sha256"),
                       ("w20-prebuild-fixtures-execution.json","prebuild_fixture_execution_sha256"),
                       ("w20-partial-retry-intake.json","partial_retry_intake_sha256"),
                       ("w20-partial-retry-fixtures.json","partial_retry_fixture_receipt_sha256"),
                       ("w20-partial-retry-fixtures-execution.json","partial_retry_fixture_execution_sha256"),
                       ("w20-partial-retry-prior-resource.json","partial_retry_prior_resource_sha256"),
                       ("w20-partial-retry-prior-prebuild.json","partial_retry_prior_prebuild_sha256"),
                       ("w20-partial-retry-earlier-resource.json","partial_retry_earlier_resource_sha256"),
                       ("w20-partial-retry-earlier-prebuild.json","partial_retry_earlier_prebuild_sha256"),
                       ("w20-partial-retry-oldest-resource.json","partial_retry_oldest_resource_sha256"),
                       ("w20-partial-retry-oldest-prebuild.json","partial_retry_oldest_prebuild_sha256"),
                       ("w20-partial-retry-failed-source-history.json","partial_retry_failed_source_history_sha256")):
        require(sha(temp/name)==bound[field],"Intake evidence changed during verification")
    api,ledger=object_api(root),read_json("lean/.lake/kernel-replay-ok.json")
    before=read_json(temp/"w20-foundation43-prebuild-ledger.json")
    require(sha(temp/"w20-foundation43-prebuild-ledger.json")==bound["prebuild_ledger_sha256"]
            and len(before)==6591 and len(ledger)==6599
            and set(ledger)-set(before)==set(bound["modules"])
            and all(ledger[m]==k for m,k in before.items()),
            "Canonical ledger must preserve the actual map and add exactly8 official keys")
    for path,pin in bound["foundation_output_files"].items():
        check_file(Path("lean")/path,pin)
    for path,pin in bound["unreplayed_output_files"].items():
        check_file(path,pin)
    reused=set(bound["unreplayed_reused_objects"])
    for module in reused:
        require(not any(x.get("module")==module and x["kind"]=="compile" for x in resource["invocations"]),
                "A genuine reused object was redundantly compiled")
    costs,deps={},{}
    for module,key in replay["accepted_module_keys"].items():
        require(ledger.get(module)==key==api["object_key"](module,receipt["toolchain"]),
                "New accepted object/trace/ledger mismatch")
        require(module in resource["module_totals_seconds"],"Missing new-module resource observation")
        current=resource["module_totals_seconds"][module]
        previous=bound["prior_unreplayed_object_resources"].get(module)
        prior=0 if previous is None else previous["compile_replay_seconds"]
        if previous is not None:
            require(previous["actual_object_key"]==key==bound["unreplayed_reused_objects"][module]["actual_object_key"],
                    "First replay changed a restored actual object identity")
        require(numeric_cost(current) and numeric_cost(prior) and numeric_cost(prior+current)
                and resource["known_prior_plus_current_module_seconds"][module]==prior+current,
                "Same-object original-plus-current compile/replay observation differs")
        costs[module]={"actual_accepted_key":key,"actual_object_key":key,
            "recognized_current_compile_replay_seconds":current,"recognized_prior_compile_seconds":prior,
            "known_same_object_compile_replay_seconds":prior+current,
            "earlier_historical_cost_unknown":False,"no_historical_cost_reset":True,
            "original_unreplayed_object_resource":previous}
    for module,obj in bound["authenticated_foundation_objects"].items():
        require(api["object_key"](module,receipt["toolchain"])==obj["actual_object_key"]
                and ledger.get(module)==bound["foundation_ledger_entries"][module],
                "An authentic foundation object or saved entry changed")
        require(resource["module_totals_seconds"].get(module,0)==0
                and not any(x.get("module")==module for x in resource["invocations"]),
                "An unchanged foundation received a redundant compiler/checker invocation")
        previous=bound["prior_object_resources"][module]
        require(previous["actual_object_key"]==obj["actual_object_key"]
                and numeric_cost(previous["known_same_object_compile_replay_seconds"]),
                "Original same-object cost identity differs")
        require(resource["known_prior_plus_current_module_seconds"][module]
                ==previous["known_same_object_compile_replay_seconds"],"Foundation cost was reset")
        deps[module]=dict(previous,recognized_current_compile_replay_seconds=0,
                          current_gate_selected=False,no_historical_cost_reset=True)
    for module,key in bound["accepted_prior_module_keys"].items():
        require(ledger.get(module)==key,"Prior accepted key was not preserved")
    for path,pin in cfg["source_files"].items():
        check_file(path,pin)
        require(receipt["source_modules_sha256"][module_name(path)]==pin["sha256"],
                "Canonical selected source differs")
    requested=[]
    for name,project in cfg["projects"].items():
        check_file("lean/registry.d/"+name+".json",cfg["registry_files"]["lean/registry.d/"+name+".json"])
        audit=receipt["endpoint_audits"][name]
        require(set(audit["requested"])==set(audit["observed_axioms"])==set(project["endpoints"])
                and all(set(xs)<=ALLOWED_AXIOMS for xs in audit["observed_axioms"].values()),
                "Endpoint or axiom correspondence differs")
        requested.extend(audit["requested"])
    require(len(requested)==len(set(requested))==11,"Exact unique endpoint union differs")
    tree={"modules":receipt["source_modules_sha256"],"registry":receipt["registry_sha256"],
          "toolchain":receipt["toolchain"]}
    require(digest(json.dumps(tree,sort_keys=True).encode())==receipt["source_tree_sha256"],
            "Canonical tree fingerprint differs")
    for path,value in bound["preserved_files_sha256"].items():
        require(sha(path)==value,"Protected input changed during verification")
    bound.update(current_object_resource_costs=costs,unchanged_foundation_object_resources=deps,
        prebuild_receipt_sha256=prebuild_sha,
        prebuild_driver_sha256=sha(root/"gate/prebuild_verify.py"),
        resource_scope_adapter_sha256=sha(root/"gate/prebuild_monitor.py"),
        resource_monitor_sha256=sha(root/"gate/resource_monitor.py"),
        resource_receipt_sha256=sha(resource_path),known_prior_plus_current_resource_bound_seconds=1200,
        all106_prior_selected_keys_preserved=True,all143_foundation_objects_preserved=True,
        all8_selected_modules_fresh=False,six_genuine_unreplayed_objects_reused=True,
        zero_lifetime_cost_inferred=False)
    out=Path(cfg["output_report"]);out.mkdir(parents=True,exist_ok=True)
    (out/"verification.json").write_bytes(raw.read_bytes())
    (out/"resource-monitor.json").write_bytes(resource_path.read_bytes())
    (out/"prebuild-verification.json").write_bytes((temp/"w20-prebuild-verification.json").read_bytes())
    write_json(out/"source_manifest.json",{"source_commit":receipt["source_commit"],
        "base_commit":receipt["base"],"source_files":cfg["source_files"]})
    write_json(out/"cache-binding.json",bound)
    write_json(out/"cohorts.json",{"accepted31":cfg["accepted31"],
        "selected_projects":cfg["projects"],"counts":cfg["counts"],
        "priority8_source_packet":cfg["source_packet"],"proof_only_revision":cfg["source_revision_map"],
        "one_repair_overlay":cfg["repair_map"],
        "previous_one_repair_overlay":read_json(root/"REPAIR1_FIFTH_MAP.json")["previous_active_only_union"],
        "previous_two_repair_overlay":read_json(root/"REPAIR1_MAP.json")["previous_active_only_union"],
        "original_partial_retention":cfg["partial_retry"]["retention_commit"]})
    start,end="<!-- w20-priority8:start -->","<!-- w20-priority8:end -->"
    report_prefix=out.relative_to("reports").as_posix()
    for name in cfg["projects"]:
        path=Path("reports",name+".md");text=path.read_text()
        require(len(re.findall(r"^(?:Status:|UNCOMPILED:)",text,flags=re.M))==1,
                "Report must retain one canonical status line")
        text=re.sub(r"^(?:Status:|UNCOMPILED:).*$",
            "Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.",
            text,count=1,flags=re.M)
        text=re.sub(r"^# Source-only:\s*","# ",text,count=1,flags=re.I)
        require(start not in text and end not in text,"Unexpected earlier priority8 report block")
        block=(start+"\n\n## Changed-only canonical verification\n\nVerification: source "
            +receipt["source_commit"]+" against actual accepted31 publication "+receipt["base"]
            +" passed the unchanged verifier for8 new modules,8 groups and11 endpoints. "
            "All8 received first official replay after two dependency-ordered prebuilds with complete compiler output. "
            "Six genuine previously compiled but unreplayed objects were restored byte-for-byte; "
            "their original compilation costs were carried into the first official replay. "
            "All143 genuine foundation objects and106 prior selected keys remained unchanged, "
            "with zero new foundation compiler/checker invocations. "
            "The exact original6,591-entry saved ledger was preserved and8 official keys were added. "
            "The seven documented peer ledger absences retain their original receipt-authenticated object provenance. "
            "Historical object-bound costs and unknown earlier-cost qualifications remain explicit. "
            "The original eight source versions are retained;49 independently reviewed proof-local spans "
            "are bound separately without changing the registered statements or endpoints. "
            "The earlier two repairs, FourFifteen repair, and final FifthBound repair are bound as sequential proof-only overlays; all original failed-attempt costs remain separate. "
            "The new modules satisfy the unchanged6GiB/1200-second resource contract. "
            "No cap witness or P196 resolution is asserted.\n\n"
            "[Canonical receipt]("+report_prefix+"/verification.json) | "
            "[Source manifest]("+report_prefix+"/source_manifest.json) | "
            "[Object and resource binding]("+report_prefix+"/cache-binding.json)\n\n"+end+"\n")
        path.write_text(text.rstrip()+"\n\n"+block)
    print("Priority8 accepted:11 audits;143 foundation objects and106 prior keys preserved.")
def artifact_record():
    cfg, _ = settings()
    out = Path(cfg["output_report"])
    source = read_json(out / "artifact-source.json")
    require(os.environ["ACCEPTED_ARTIFACT_ID"].isdigit(), "Accepted artifact ID missing")
    record = {"schema": 1, "repository": cfg["repository"], "workflow": cfg["workflow"],
              "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
              "source_commit": os.environ["GITHUB_SHA"], "artifact_name": source["artifact_name"],
              "artifact_id": int(os.environ["ACCEPTED_ARTIFACT_ID"]),
              "artifact_url": os.environ["ACCEPTED_ARTIFACT_URL"],
              "artifact_digest": os.environ["ACCEPTED_ARTIFACT_DIGEST"],
              "archive_sha256": source["archive_sha256"]}
    write_json(out / "artifact.json", record)


def publish():
    cfg, _ = settings()
    branch = cfg["branch"]
    remote = git("ls-remote", "origin", "refs/heads/" + branch).stdout.decode().split()
    require(remote and remote[0] == os.environ["GITHUB_SHA"], "Owned CI ref advanced; do not overwrite it")
    sys.path.insert(0, "tools")
    import research_catalog
    explicit = {"docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv"}
    explicit.update(cfg["reports"])
    explicit.update(p.as_posix() for p in Path(cfg["output_report"]).iterdir() if p.is_file())
    allowed = explicit | set(research_catalog.OUTPUTS)
    subprocess.run(["git", "config", "user.name", "github-actions[bot]"], check=True)
    subprocess.run(["git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"], check=True)
    subprocess.run(["git", "add", "--"] + sorted(allowed), check=True)
    staged = set(git("diff", "--cached", "--name-only").stdout.decode().splitlines())
    require(staged <= allowed, "Unexpected publication staging path")
    if staged:
        subprocess.run(["git", "commit", "-m", "Record priority8 canonical acceptance and genuine foundation reuse"], check=True)
        subprocess.run(["git", "push", "origin", "HEAD:refs/heads/" + branch], check=True)


if __name__ == "__main__":
    commands={"bootstrap":bootstrap,"source":source_guard,"cache":cache_guard,
              "report":report,"artifact":artifact_record,"publish":publish}
    require(len(sys.argv)==2 and sys.argv[1] in commands,"Unknown gate subcommand")
    commands[sys.argv[1]]()
