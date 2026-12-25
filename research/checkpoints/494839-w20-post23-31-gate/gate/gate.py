"""Changed-only canonical verification of fixed31 on authentic accepted foundations."""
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
    require(cfg["ready"] is True and cfg["schema"] == "p196-post23-fixed31-changed-cohort-v1",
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
            (expected["modules"], expected["projects"], expected["endpoints"]) == (31, 21, 63),
            "Fixed31 scope differs")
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
    require(cfg["comparison_base_kind"] == "actual-accepted23-plus-original-accepted-fourth2-adoption",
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
    require(len(cfg["expected_existing110_sha256"]) == 110
            and len(cfg["expected_existing112_sha256"]) == 112
            and set(cfg["expected_existing112_sha256"]) ==
                set(cfg["expected_existing110_sha256"]) | set(cfg["fourth2"]["selected_sources"]),
            "Authentic foundation scope differs")
    require(len(cfg["current_import_closure_sha256"]) == 116
            and len(cfg["preservation_import_closure_sha256"]) == 143,
            "Selected or retained source closure differs")
    require(len(cfg["expected_existing23_source_files"]) == 23
            and len(cfg["expected_existing23_projects"]) == 13,
            "Actual accepted23 source scope differs")
    require(cfg["repair_map"]["git_blob"] == "ccbc6869515fe271437bafdd33f994ed49a880e8"
            and cfg["repair_map"]["sha256"] == "406baadb8b9f9cc4b9edb75ba1ec0ee517bcd25098c8d809efd2f262019412a2"
            and cfg["repair_map"]["bytes"] == 7734
            and cfg["repair_map"]["path"] == str(root / "REPAIR1_MAP.json"),
            "The single independently reviewed one-repair map differs")
    require(cfg["partial_retry"]["schema"] == "p196-fixed31-thirty-unreplayed-intake-v1"
            and len(cfg["partial_retry"]["objects"]) == 30
            and len(cfg["partial_retry"]["output_files"]) == 210,
            "Selective thirty-object retry scope differs")
    require(isinstance(cfg["source_stage_tree"], str) and re.fullmatch(r"[0-9a-f]{40}", cfg["source_stage_tree"]), "Missing source-stage tree")
    return cfg, root

def fetch_commit(ref):
    require(isinstance(ref, str) and re.fullmatch(r"[0-9a-f]{40}", ref), "Invalid immutable ref")
    if git("cat-file", "-e", ref + "^{commit}", check=False).returncode:
        subprocess.run(["git", "fetch", "--no-tags", "origin", ref], check=True)
    require(git("rev-parse", ref + "^{commit}").stdout.decode().strip() == ref, "Fetched ref differs")


def bootstrap():
    cfg, root = settings()
    refs = {cfg["comparison_base_commit"], cfg["source_stage_commit"], cfg["source_packet"]["commit"],
            cfg["dependency21"]["receipt_commit"], cfg["accepted23"]["source_commit"],
            cfg["accepted23"]["receipt_commit"], cfg["accepted23_retained"]["commit"],
            cfg["fourth2"]["retention_commit"], cfg["fourth2"]["source_commit"]}
    refs.update({cfg["partial_retry"]["retention_commit"], cfg["partial_retry"]["source_commit"],
                 cfg["partial_retry"]["diagnostic"]["retention_commit"],
                 cfg["partial_retry"]["historical_partial_retry"]["source_commit"],
                 cfg["partial_retry"]["historical_partial_retry"]["historical_partial_retry"]["source_commit"],
                 cfg["partial_retry"]["historical_partial_retry"]["historical_partial_retry"]["historical_partial_retry"]["source_commit"],
                 cfg["partial_retry"]["historical_partial_retry"]["historical_partial_retry"]["historical_partial_retry"]["historical_partial_retry"]["source_commit"]})
    refs.update(p["source_commit"] for p in cfg["unselected_peer_receipts"])
    # Match unchanged normal CI historical source discovery.
    for relative in git("ls-files", "-z").stdout.decode().split("\0"):
        if relative and Path(relative).name == "source_manifest.json":
            item = read_json(relative)
            if isinstance(item, dict):
                for key in ("verified_source_commit", "source_commit"):
                    ref = item.get(key)
                    if isinstance(ref, str) and re.fullmatch(r"[0-9a-f]{40}", ref):
                        refs.add(ref)
    for ref in sorted(refs):
        fetch_commit(ref)
    require(git("rev-parse", cfg["source_stage_commit"] + "^{tree}").stdout.decode().strip()
            == cfg["source_stage_tree"], "Source-stage tree differs")
    packet = git_file(cfg["source_packet"]["commit"], cfg["source_packet"]["path"])
    require(packet is not None and hashlib.sha1(b"blob " + str(len(packet)).encode() + b"\0" + packet).hexdigest()
            == cfg["source_packet"]["git_blob"], "Original frozen31 packet differs")
    for ref in (cfg["comparison_base_commit"], cfg["source_stage_commit"]):
        require(git("merge-base", "--is-ancestor", ref, "HEAD", check=False).returncode == 0,
                "Immutable comparison/source stage is not an ancestor")
    with Path(os.environ["GITHUB_ENV"]).open("a") as stream:
        for name,value in (("FRESH_MAIN_BASE",cfg["comparison_base_commit"]),
                           ("DOWNSTREAM_REPORT",cfg["output_report"])):
            require("\n" not in value, "Invalid environment value")
            print(name+"="+value,file=stream)
    print("Actual accepted23, original Fourth2, and fixed31 snapshots bound.")


def baseline_guard(cfg):
    for path in cfg["protected_tools"]:
        current = Path(path).read_bytes() if Path(path).is_file() else None
        require(current == git_file(cfg["comparison_base_commit"],path),
                "Protected base file changed: "+path)
    for name in ("expected_existing50_source_files","expected_existing50_registry_files",
                 "expected_existing23_source_files","expected_existing23_registry_files"):
        for path,pin in cfg[name].items():
            current=check_file(path,pin)
            require(current==git_file(cfg["comparison_base_commit"],path),
                    "An accepted source or registration changed")
    for name in ("expected_existing50_projects","expected_existing23_projects"):
        for project,item in cfg[name].items():
            require(read_json("lean/registry.d/"+project+".json")=={project:item},
                    "An accepted project registration differs")
    for module,fingerprint in cfg["expected_existing112_sha256"].items():
        path=module_path(module)
        require(sha(path)==fingerprint and Path(path).read_bytes()
                ==git_file(cfg["comparison_base_commit"],path),"Foundation source changed")
    fourth=cfg["fourth2"]
    require(fourth["foundation_adoption"]["comparison_base_commit"]==cfg["comparison_base_commit"]
            and fourth["current23_acceptance"]==cfg["accepted23"],
            "Actual Fourth2 comparison-base adoption differs")
    for pin in list(fourth["selected_sources"].values())+[fourth["registry"]]:
        require(check_file(pin["path"],pin)==git_file(cfg["comparison_base_commit"],pin["path"]),
                "Original Fourth2 adoption bytes differ")

def source_guard():
    cfg, root = settings()
    baseline_guard(cfg)
    check_file(root / "SOURCE_REVISION_MAP.json", cfg["source_revision_map"])
    check_file(root / "REPAIR1_MAP.json", cfg["repair_map"])
    repair = read_json(root / "REPAIR1_MAP.json")
    cohorts = repair["unchanged_successful_objects"]
    prior, added = set(cohorts["prior_twenty_six"]), set(cohorts["additional_four"])
    require(repair["source_changes_ready"] is True and len(repair["revisions"]) == 1
            and len(prior) == len(cohorts["prior_twenty_six"]) == 26
            and len(added) == len(cohorts["additional_four"]) == 4
            and not prior & added and cohorts["total"] == 30
            and prior | added == set(cfg["partial_retry"]["objects"]),
            "Reviewed repair/reuse partition differs")
    for revision in repair["revisions"]:
        require(cfg["source_files"][revision["path"]] == revision["replacement"]
                and revision["all_public_statements_imports_options_and_endpoint_audits_unchanged"] is True,
                "Current source is outside the reviewed proof-only repair")
    changed = {}
    for line in git("diff", "--name-status", cfg["comparison_base_commit"], "HEAD", "--", "lean").stdout.decode().splitlines():
        cells = line.split("\t")
        require(len(cells) == 2, "Unexpected rename or ambiguous active Lean diff")
        changed[cells[1]] = cells[0]
    expected_paths = set(cfg["source_files"]) | set(cfg["registry_files"])
    require(set(changed) == expected_paths and set(changed.values()) == {"A"},
            "Changed-only gate must add exactly the fixed31 sources and21 registries")
    for paths in (cfg["source_files"], cfg["registry_files"], cfg["reports"]):
        for path, pin in paths.items():
            raw = check_file(path, pin)
            require(git_file(os.environ["GITHUB_SHA"], path) == raw
                    and git_file(cfg["source_stage_commit"], path) == raw,
                    "Reviewed source stage/current Git bytes differ: " + path)
    for name, project in cfg["projects"].items():
        require(read_json("lean/registry.d/" + name + ".json") == {name: project},
                "Selected project differs")
    for module, fingerprint in cfg["preservation_import_closure_sha256"].items():
        path = module_path(module)
        require(Path(path).is_file() and not Path(path).is_symlink() and sha(path) == fingerprint,
                "Retained closure source differs: " + module)
        require(git_file(os.environ["GITHUB_SHA"], path) == Path(path).read_bytes(),
                "Uncommitted closure source")
    module_spec = importlib.util.spec_from_file_location("p196_post23_lean_source", "tools/lean_source.py")
    parser = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(parser)
    # The pinned parser's interface is checked in the fixture/static review.
    imports = {}
    for module in cfg["preservation_import_closure_sha256"]:
        imports[module] = parser.imports(Path(module_path(module)).read_text())
    roots = {module_name(p) for p in cfg["source_files"]}
    seen, todo = set(), list(roots)
    while todo:
        module = todo.pop()
        if module in seen or module == "Std":
            continue
        require(module in imports, "Missing local import: " + module)
        seen.add(module)
        todo.extend(imports[module])
    require(seen == set(cfg["current_import_closure_sha256"]), "Actual selected import closure differs")
    preserved = {p: sha(p) for p in cfg["protected_tools"] if Path(p).is_file()}
    bound = {
        "schema": 1, "status": "source-bindings-checked-before-build",
        "source_commit": os.environ["GITHUB_SHA"], "source_stage_commit": cfg["source_stage_commit"],
        "main_base": cfg["comparison_base_commit"], "comparison_base_kind": cfg["comparison_base_kind"],
        "source_files": cfg["source_files"], "modules": sorted(roots), "projects": cfg["projects"],
        "current_import_closure_sha256": cfg["preservation_import_closure_sha256"],
        "selected_import_closure_sha256": cfg["current_import_closure_sha256"],
        "preserved_files_sha256": preserved, "normal_main_workflow_unchanged": True,
        "unrelated_global_registry_equality_required": False,
    }
    write_json(Path(os.environ["RUNNER_TEMP"], "w20-downstream-input-binding.json"), bound)
    print("Exactly31 new sources,21 groups and63 endpoints bound;112 foundation sources unchanged.")

def object_api(root):
    return runpy.run_path(str(root / "gate/accepted50_cache.py"))


def retry_fixture_guard(cfg, root, temp):
    wrapper_path = temp / "w20-retry-fixtures.json"
    wrapper = read_json(wrapper_path)
    require(wrapper["schema"] == "p196-fixed31-retry-fixtures-v1"
            and wrapper["status"] == "passed"
            and wrapper["source_commit"] == os.environ["GITHUB_SHA"]
            and wrapper["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and wrapper["process_virtual_memory_limit_bytes"] == 2147483648
            and wrapper["command_wall_limit_seconds"] == 120
            and set(wrapper["tests"]) == {"partial31", "prebuild"},
            "Bounded retry fixture wrapper differs")
    for name, count, source in (("partial31", 16, "test_partial31.py"),
                                ("prebuild", 17, "test_prebuild_verify.py")):
        execution = wrapper["tests"][name]
        path = temp / ("w20-" + name + "-fixtures.json")
        receipt = read_json(path)
        require(execution["returncode"] == 0 and execution["timed_out"] is False
                and execution["command"] == ["python3", "-B", str(root / "gate" / source)]
                and execution["receipt_sha256"] == sha(path)
                and execution["log_sha256"] == sha(temp / ("w20-" + name + "-fixtures.log"))
                and execution["test_source_sha256"] == sha(root / "gate" / source)
                and receipt["status"] == "passed" and receipt["tests_run"] == count
                and receipt["failures"] == receipt["errors"] == 0,
                "A required exact retry fixture did not pass")
        if name == "partial31":
            require(receipt["schema"] == "p196-fixed31-selective30-fixtures-v1"
                    and receipt["inputs_sha256"] == os.environ["INPUTS_SHA256"]
                    and receipt["source_commit"] == os.environ["GITHUB_SHA"]
                    and receipt["tests_sha256"] == sha(root / "gate/test_partial31.py")
                    and receipt["helper_sha256"] == sha(root / "gate/partial31.py")
                    and receipt["original_zip_sha256"] == cfg["partial_retry"]["zip"]["sha256"]
                    and receipt["skipped"] == 0 and receipt["compiler_or_checker_executed"] is False
                    and receipt["live_cache_or_ledger_modified"] is False,
                    "Actual thirty-object fixture identity differs")
        else:
            require(receipt["schema"] == "p196-fixed31-prebuild-python-fixtures-v1"
                    and receipt["memory_limit_bytes"] == 2147483648
                    and receipt["lean_or_checker_invoked"] is False
                    and receipt["real_cache_installed_or_mutated"] is False,
                    "Prebuild fixture contract differs")
            for filename in ("prebuild_verify.py", "prebuild_monitor.py", "test_prebuild_verify.py"):
                pin = receipt["source_files"][filename]
                require(pin["sha256"] == sha(root / "gate" / filename)
                        and pin["bytes"] == (root / "gate" / filename).stat().st_size,
                        "Prebuild fixture source differs")
    return sha(wrapper_path)


def bind_partial_retry(cfg, root, temp, ledger, raw_ledger, api, toolchain):
    path = temp / "w20-partial31-intake.json"
    value = read_json(path)
    pins = cfg["partial_retry"]
    require(value["schema"] == "p196-fixed31-thirty-unreplayed-intake-receipt-v1"
            and value["status"] == "UNACCEPTED_THIRTY_OBJECTS_RESTORED"
            and value["source_commit"] == os.environ["GITHUB_SHA"]
            and value["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and value["helper_sha256"] == sha(root / "gate/partial31.py")
            and value["fourth_intake_sha256"] == sha(temp / "w20-fourth2-intake.json")
            and value["repair_map"] == cfg["repair_map"]
            and value["original_source_commit"] == pins["source_commit"]
            and value["original_run_id"] == pins["run_id"]
            and value["original_job_id"] == pins["job_id"]
            and value["original_canonical_status"] == "not-invoked"
            and value["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and value["retention_commit"] == pins["retention_commit"]
            and value["raw_evidence"] == pins["raw_pins"],
            "Thirty-object intake provenance differs")
    require(value["ledger_before_sha256"] == value["ledger_after_sha256"] == digest(raw_ledger)
            and value["ledger_entries"] == 6560 and value["new_replay_entries"] == 0
            and value["ledger_modified"] is False and value["archived_ledger_installed"] is False
            and value["acceptance_inferred"] is False and value["compiler_or_checker_executed"] is False
            and value["all_foundation_outputs_unchanged"] is True,
            "Unreplayed restore may not modify or infer acceptance")
    require(value["objects"] == pins["objects"] and len(value["objects"]) == 30
            and value["output_files"] == pins["output_files"]
            and value["restored_module_count"] == 30 and value["restored_output_count"] == 210
            and set(value["outputs"]) == set(pins["output_files"])
            and set(value["outputs"].values()) == {"created"},
            "Selective thirty-object output union differs")
    for name, pin in pins["output_files"].items():
        check_file(Path("lean") / name, pin)
    require(value["prior_object_resources"] == pins["prior_object_resources"]
            and set(value["prior_object_resources"]) == set(value["objects"]),
            "Thirty actual object costs are incomplete or changed")
    for module, obj in value["objects"].items():
        base = Path("lean/.lake/build/lib/lean", *module.split("."))
        previous = value["prior_object_resources"][module]
        require(module not in ledger and api["object_key"](module, toolchain) == obj["actual_object_key"]
                and sha(str(base)+".olean") == obj["olean_sha256"]
                and sha(str(base)+".trace") == obj["trace_sha256"]
                and obj["source_sha256"] == cfg["preservation_import_closure_sha256"][module]
                and all(previous[k] == obj[k] for k in ("actual_object_key", "olean_sha256", "trace_sha256", "source_sha256"))
                and numeric_cost(previous["known_same_object_compile_replay_seconds"])
                and previous["cost_kind"] == "ACTUAL_UNREPLAYED_OBJECT_COMPILATION"
                and previous["acceptance_inferred"] is False,
                "Unreplayed object/key/source/cost binding differs")
    raw = pins["raw_pins"]
    diagnostic = pins["historical_partial_retry"]["diagnostic"]
    require(value["diagnostic_evidence"] == diagnostic == pins["diagnostic"],
            "Original nine-target diagnostic provenance differs")
    for name, pin in (("w20-partial31-prior-resource.json", raw["evidence/w20-resource-monitor.json"]),
                      ("w20-partial31-original-resource.json", raw["evidence/w20-partial31-original-resource.json"]),
                      ("w20-partial31-earlier-prebuild-resource.json", raw["evidence/w20-partial31-earlier-prebuild-resource.json"]),
                      ("w20-partial31-earlier-prebuild-verification.json", raw["evidence/w20-partial31-earlier-prebuild-verification.json"]),
                      ("w20-partial31-earlier-prebuild-failed-history.json", raw["evidence/w20-partial31-earlier-prebuild-failed-history.json"]),
                      ("w20-partial31-previous-prebuild-resource.json", raw["evidence/w20-partial31-previous-prebuild-resource.json"]),
                      ("w20-partial31-recent-prebuild-resource.json", raw["evidence/w20-partial31-prior-resource.json"]),
                      ("w20-partial31-previous-prebuild-verification.json", raw["evidence/w20-partial31-previous-prebuild-verification.json"]),
                      ("w20-partial31-recent-prebuild-verification.json", raw["evidence/w20-partial31-prior-prebuild.json"]),
                      ("w20-partial31-previous-prebuild-failed-history.json", raw["evidence/w20-partial31-previous-prebuild-failed-history.json"]),
                      ("w20-partial31-recent-prebuild-failed-history.json", raw["evidence/w20-partial31-prebuild-failed-history.json"]),
                      ("w20-partial31-prior-prebuild.json", raw["evidence/w20-prebuild-verification.json"]),
                      ("w20-partial31-prior-verification.json", raw["evidence/w20-partial31-prior-verification.json"]),
                      ("w20-partial31-diagnostic-resource.json", diagnostic["files"]["resource-monitor.json"]),
                      ("w20-partial31-failed-source-history.json", diagnostic["files"]["failed-source-cost-history.json"])):
        check_file(temp / name, pin)
    prior = read_json(temp / "w20-partial31-prior-resource.json")
    original = read_json(temp / "w20-partial31-original-resource.json")
    prior_prebuild = read_json(temp / "w20-partial31-prior-prebuild.json")
    history = read_json(temp / "w20-partial31-failed-source-history.json")
    require(value["failed_source_history"] == history["modules"], "Failed-source cost history differs")
    recent_historical = pins["historical_partial_retry"]
    historical = recent_historical["historical_partial_retry"]
    recent_resource = read_json(temp / "w20-partial31-recent-prebuild-resource.json")
    previous_resource = read_json(temp / "w20-partial31-previous-prebuild-resource.json")
    earlier = read_json(temp / "w20-partial31-earlier-prebuild-resource.json")
    earlier_historical = historical["historical_partial_retry"]
    first = earlier_historical["historical_partial_retry"]
    origins = {pins["source_commit"]: (prior, temp / "w20-partial31-prior-resource.json"),
               recent_historical["source_commit"]: (recent_resource, temp / "w20-partial31-recent-prebuild-resource.json"),
               historical["source_commit"]: (previous_resource, temp / "w20-partial31-previous-prebuild-resource.json"),
               earlier_historical["source_commit"]: (earlier, temp / "w20-partial31-earlier-prebuild-resource.json"),
               first["source_commit"]: (original, temp / "w20-partial31-original-resource.json")}
    require(len(origins) == 5 and prior["source_commit"] == pins["source_commit"]
            and recent_resource["source_commit"] == recent_historical["source_commit"]
            and previous_resource["source_commit"] == historical["source_commit"]
            and earlier["source_commit"] == earlier_historical["source_commit"]
            and original["source_commit"] == first["source_commit"], "Five actual compile origins differ")
    require({source: sum(row["original_source_commit"] == source
                        for row in value["prior_object_resources"].values()) for source in origins}
            == {pins["source_commit"]: 4, recent_historical["source_commit"]: 2, historical["source_commit"]: 10,
                earlier_historical["source_commit"]: 7, first["source_commit"]: 7},
            "The 7+7+10+2+4 original object cost partition differs")
    for module, previous in value["prior_object_resources"].items():
        require(previous["original_source_commit"] in origins, "Unknown original compile source")
        source_resource, source_path = origins[previous["original_source_commit"]]
        require(previous["known_same_object_compile_replay_seconds"] == source_resource["module_totals_seconds"][module]
                and previous["original_resource_sha256"] == sha(source_path), "Original compile cost differs")
    failed_history = read_json(temp / "w20-partial31-prebuild-failed-history.json")
    repair = read_json(root / "REPAIR1_MAP.json")
    expected_failed = {row["module"]: {
        "source_pin": row["original"],
        "observed_failed_compile_seconds": row["diagnostic"]["actual_source_cost_seconds"],
        "stdout": row["diagnostic"]["stdout"], "stderr": row["diagnostic"]["stderr"],
        "canonical_started": False, "accepted_object_cost_claimed": False}
        for row in repair["revisions"]}
    require(value["failed_prebuild_source_history"] == expected_failed == failed_history["modules"]
            and failed_history["schema"] == "p196-fixed31-failed-prebuild-source-history-v1"
            and failed_history["source_commit"] == pins["source_commit"]
            and failed_history["run_id"] == pins["run_id"]
            and failed_history["canonical_started"] is False
            and failed_history["acceptance_inferred"] is False
            and failed_history["resource_sha256"] == sha(temp / "w20-partial31-prior-resource.json")
            and prior_prebuild["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and prior_prebuild["canonical_started"] is False
            and prior_prebuild["canonical_returncode"] is None
            and prior_prebuild["source_commit"] == pins["source_commit"],
            "Actual failed source must remain separate nonaccepted history")
    require(all(row["observed_failed_compile_seconds"] == prior["module_totals_seconds"][module]
                for module, row in expected_failed.items()), "Actual failed compilation costs differ")
    check_file(root / "REPAIR5_MAP.json", raw["evidence/retry-support/REPAIR5_MAP.json"])
    earlier_map = read_json(root / "REPAIR5_MAP.json")
    earlier_history = read_json(temp / "w20-partial31-earlier-prebuild-failed-history.json")
    earlier_prebuild = read_json(temp / "w20-partial31-earlier-prebuild-verification.json")
    expected_earlier_failed = {row["module"]: {
        "source_pin": row["original"],
        "observed_failed_compile_seconds": row["diagnostic"]["actual_source_cost_seconds"],
        "stdout": row["diagnostic"]["stdout"], "stderr": row["diagnostic"]["stderr"],
        "canonical_started": False, "accepted_object_cost_claimed": False}
        for row in earlier_map["revisions"]}
    require(len(expected_earlier_failed) == len(earlier_map["revisions"]) == 5
            and value["earlier_failed_prebuild_source_history"] == expected_earlier_failed == earlier_history["modules"]
            and earlier_history["schema"] == "p196-fixed31-failed-prebuild-source-history-v1"
            and earlier_history["source_commit"] == earlier_historical["source_commit"]
            and earlier_history["run_id"] == earlier_historical["run_id"]
            and earlier_history["canonical_started"] is False
            and earlier_history["acceptance_inferred"] is False
            and earlier_history["resource_sha256"] == sha(temp / "w20-partial31-earlier-prebuild-resource.json")
            and earlier_prebuild["source_commit"] == earlier_historical["source_commit"]
            and earlier_prebuild["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and earlier_prebuild["canonical_started"] is False
            and earlier_prebuild["canonical_returncode"] is None
            and earlier_prebuild["prebuild_ledger_modified"] is False,
            "Earlier five failed sources must remain separate nonaccepted history")
    require(all(row["observed_failed_compile_seconds"] == earlier["module_totals_seconds"][module]
                for module, row in expected_earlier_failed.items()), "Earlier failed compilation costs differ")
    check_file(root / "REPAIR2_MAP.json", raw["evidence/retry-support/REPAIR2_MAP.json"])
    previous_map = read_json(root / "REPAIR2_MAP.json")
    previous_history = read_json(temp / "w20-partial31-previous-prebuild-failed-history.json")
    previous_prebuild = read_json(temp / "w20-partial31-previous-prebuild-verification.json")
    expected_previous_failed = {row["module"]: {
        "source_pin": row["original"],
        "observed_failed_compile_seconds": row["diagnostic"]["actual_source_cost_seconds"],
        "stdout": row["diagnostic"]["stdout"], "stderr": row["diagnostic"]["stderr"],
        "canonical_started": False, "accepted_object_cost_claimed": False}
        for row in previous_map["revisions"]}
    require(len(expected_previous_failed) == len(previous_map["revisions"]) == 2
            and value["previous_failed_prebuild_source_history"] == expected_previous_failed == previous_history["modules"]
            and previous_history["schema"] == "p196-fixed31-failed-prebuild-source-history-v1"
            and previous_history["source_commit"] == historical["source_commit"]
            and previous_history["run_id"] == historical["run_id"]
            and previous_history["canonical_started"] is False
            and previous_history["acceptance_inferred"] is False
            and previous_history["resource_sha256"] == sha(temp / "w20-partial31-previous-prebuild-resource.json")
            and previous_prebuild["source_commit"] == historical["source_commit"]
            and previous_prebuild["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and previous_prebuild["canonical_started"] is False
            and previous_prebuild["canonical_returncode"] is None
            and previous_prebuild["prebuild_ledger_modified"] is False,
            "Previous two failed sources must remain separate nonaccepted history")
    require(all(row["observed_failed_compile_seconds"] == previous_resource["module_totals_seconds"][module]
                for module, row in expected_previous_failed.items()), "Previous failed compilation costs differ")
    check_file(root / "REPAIR1_PREVIOUS_MAP.json", raw["evidence/retry-support/REPAIR1_MAP.json"])
    recent_map = read_json(root / "REPAIR1_PREVIOUS_MAP.json")
    recent_history = read_json(temp / "w20-partial31-recent-prebuild-failed-history.json")
    recent_prebuild = read_json(temp / "w20-partial31-recent-prebuild-verification.json")
    expected_recent_failed = {row["module"]: {
        "source_pin": row["original"],
        "observed_failed_compile_seconds": row["diagnostic"]["actual_source_cost_seconds"],
        "stdout": row["diagnostic"]["stdout"], "stderr": row["diagnostic"]["stderr"],
        "canonical_started": False, "accepted_object_cost_claimed": False}
        for row in recent_map["revisions"]}
    require(len(expected_recent_failed) == len(recent_map["revisions"]) == 1
            and value["recent_failed_prebuild_source_history"] == expected_recent_failed == recent_history["modules"]
            and recent_history["schema"] == "p196-fixed31-failed-prebuild-source-history-v1"
            and recent_history["source_commit"] == recent_historical["source_commit"]
            and recent_history["run_id"] == recent_historical["run_id"]
            and recent_history["canonical_started"] is False
            and recent_history["acceptance_inferred"] is False
            and recent_history["resource_sha256"] == sha(temp / "w20-partial31-recent-prebuild-resource.json")
            and recent_prebuild["source_commit"] == recent_historical["source_commit"]
            and recent_prebuild["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and recent_prebuild["canonical_started"] is False
            and recent_prebuild["canonical_returncode"] is None
            and recent_prebuild["prebuild_ledger_modified"] is False,
            "Recent failed source must remain separate nonaccepted history")
    require(all(row["observed_failed_compile_seconds"] == recent_resource["module_totals_seconds"][module]
                for module, row in expected_recent_failed.items()), "Recent failed compilation costs differ")
    return value, sha(path)


def cache_guard():
    cfg, root = settings()
    temp=Path(os.environ["RUNNER_TEMP"])
    first_path=temp/"w20-foundation23-intake.json"
    fourth_path=temp/"w20-fourth2-intake.json"
    first,fourth=read_json(first_path),read_json(fourth_path)
    require(first["status"]=="accepted23-and-authenticated-full110-restored"
            and first["accepted23"]==cfg["accepted23"]
            and first["source_commit"]==fourth["source_commit"]==os.environ["GITHUB_SHA"]
            and first["inputs_sha256"]==fourth["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and first["helper_sha256"]==sha(root/"gate/foundation23.py")
            and fourth["helper_sha256"]==sha(root/"gate/fourth2_cache.py"),
            "Foundation intakes are not bound to this exact source")
    require(fourth["schema"]=="p196-fourth2-genuine-cache-intake-receipt-v1"
            and fourth["status"]=="TWO_AUTHENTIC_ACCEPTED_FOURTH53_ENTRIES_MERGED"
            and fourth["foundation23_intake_sha256"]==sha(first_path)
            and fourth["accepted23_identity"]==cfg["accepted23"]
            and fourth["foundation_adoption"]==cfg["fourth2"]["foundation_adoption"]
            and fourth["ledger_before_sha256"]==first["ledger_after_closure_sha256"]
            and fourth["existing110_outputs_unchanged"] is True
            and fourth["actual_archived_entries_merged"]==2
            and fourth["restored_output_count"]==14
            and fourth["archived_ledger_bulk_replaced"] is False
            and fourth["replay_keys_synthesized"] is False
            and fourth["c_outputs_regenerated"] is False
            and fourth["compiler_or_checker_executed"] is False,
            "Fourth2 selective original-ledger contract differs")
    fixture_path=temp/"w20-foundation31-fixtures.json"
    fixture=read_json(fixture_path)
    require(fixture["status"]=="passed" and fixture["tests_run"]==cfg["fixture_contract"]["tests"]
            and fixture["failures"]==fixture["errors"]==fixture["returncode"]==0
            and fixture["source_commit"]==os.environ["GITHUB_SHA"]
            and fixture["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and fixture["foundation_sha256"]==sha(root/"gate/foundation23.py")
            and fixture["fourth2_sha256"]==sha(root/"gate/fourth2_cache.py")
            and fixture["test_source_sha256"]==sha(root/"gate/test_foundation31.py")
            and fixture["log_sha256"]==sha(temp/"w20-foundation31-fixtures.log")
            and fixture["process_virtual_memory_limit_bytes"]==2147483648
            and fixture["command_wall_limit_seconds"]==120
            and fixture["compiler_or_checker_executed"] is False
            and fixture["live_cache_or_ledger_modified"] is False,
            "Exact bounded foundation fixtures did not pass")
    raw_ledger=Path("lean/.lake/kernel-replay-ok.json").read_bytes()
    ledger=json.loads(raw_ledger)
    require(digest(raw_ledger)==fourth["ledger_after_sha256"] and len(ledger)==6560,
            "Actual merged ledger identity differs")
    prior_raw=Path(temp/"w20-foundation23-compact/kernel-replay-ledger.json").read_bytes()
    prior=json.loads(prior_raw)
    require(digest(prior_raw)==cfg["accepted23"]["actual_ledger"]["sha256"]
            and len(prior)==6558 and set(ledger)-set(prior)==set(cfg["fourth2"]["selected_keys"])
            and all(ledger[m]==key for m,key in prior.items())
            and fourth["selected_actual_ledger_entries"]==cfg["fourth2"]["selected_keys"],
            "Only the two genuine original Fourth keys may extend actual23")
    objects={**first["objects"],**fourth["objects"]}
    require(len(first["objects"])==110 and len(objects)==112
            and set(objects)==set(cfg["expected_existing112_sha256"]), "Foundation112 scope differs")
    api,toolchain=object_api(root),Path("lean/lean-toolchain").read_text().strip()
    output_files={p:pin for p,pin in first["old_archive_files"].items()
                  if p!=".lake/kernel-replay-ok.json"}
    for p,pin in cfg["fourth2"]["archive_members"].items():
        if p.startswith("lean/.lake/") and p!="lean/.lake/kernel-replay-ok.json":
            output_files[p[5:]]=pin
    require(len(output_files)==784, "Actual112 seven-output union differs")
    for p,pin in output_files.items():
        check_file(Path("lean")/p,pin)
    ledger_entries={m:ledger.get(m) for m in objects}
    peers=first["receipt_authenticated_unselected_keys"]
    for module,obj in objects.items():
        base=Path("lean/.lake/build/lib/lean",*module.split("."))
        require(api["object_key"](module,toolchain)==obj["actual_object_key"]
                and sha(str(base)+".olean")==obj["olean_sha256"]
                and sha(str(base)+".trace")==obj["trace_sha256"],"Actual foundation object changed")
        if module in peers:
            require(ledger.get(module) is None and peers[module]["accepted_key"]==obj["actual_object_key"],
                    "Documented peer absence changed")
        else:
            require(ledger.get(module)==obj["actual_object_key"],"Actual foundation key differs")
    accepted={**first["accepted50_module_keys"],**first["accepted_module_keys"],
              **fourth["selected_actual_ledger_entries"]}
    require(len(accepted)==75 and all(ledger.get(m)==k for m,k in accepted.items()),
            "Prior75 accepted keys differ")
    retry_fixture_sha = retry_fixture_guard(cfg, root, temp)
    partial, partial_sha = bind_partial_retry(cfg, root, temp, ledger, raw_ledger, api, toolchain)
    selected={module_name(p) for p in cfg["source_files"]}
    for module in selected:
        require(module not in ledger,"A new31 module already has an unbound saved key")
        stem=module.replace(".","/")
        for prefix in (".lake/build/lib/lean/",".lake/build/ir/"):
            path=Path("lean",prefix+stem)
            actual={p.relative_to("lean").as_posix() for p in path.parent.glob(path.name+".*")}
            expected={p for p in partial["output_files"] if p.startswith(prefix+stem+".")}
            require(actual==expected,"An unbound new31 output exists")
    costs=dict(first["prior_object_resources"])
    for module,row in fourth["prior_object_resources"].items():
        obj=objects[module]
        require(row["accepted_key"]==obj["actual_object_key"]
                and row["olean_sha256"]==obj["olean_sha256"] and row["trace_sha256"]==obj["trace_sha256"]
                and numeric_cost(row["compile_replay_seconds"]),"Fourth original resource/object mismatch")
        costs[module]={**obj,"known_same_object_compile_replay_seconds":row["compile_replay_seconds"],
                       "earlier_historical_cost_unknown":True,"original_cost_record":row,
                       "zero_lifetime_cost_inferred":False}
    require(set(costs)==set(objects),"Object resource coverage differs")
    for module,row in costs.items():
        require(row["actual_object_key"]==objects[module]["actual_object_key"]
                and numeric_cost(row["known_same_object_compile_replay_seconds"]),
                "Original object resource identity differs")
    bound=read_json(temp/"w20-downstream-input-binding.json")
    bound.update(status="actual112-foundation-bound-before-fixed31",
        accepted23=cfg["accepted23"],fourth2_foundation_adoption=cfg["fourth2"]["foundation_adoption"],
        foundation_intake_sha256=sha(first_path),fourth2_intake_sha256=sha(fourth_path),
        foundation_fixture_receipt_sha256=sha(fixture_path),
        retry_fixture_receipt_sha256=retry_fixture_sha,
        partial_retry_intake_sha256=partial_sha,
        unreplayed_reused_objects=partial["objects"],
        prior_unreplayed_object_resources=partial["prior_object_resources"],
        unreplayed_output_files=partial["output_files"],
        failed_original_source_history=partial["failed_source_history"],
        failed_prebuild_source_history=partial["failed_prebuild_source_history"],
        earlier_failed_prebuild_source_history=partial["earlier_failed_prebuild_source_history"],
        previous_failed_prebuild_source_history=partial["previous_failed_prebuild_source_history"],
        recent_failed_prebuild_source_history=partial["recent_failed_prebuild_source_history"],
        repair_map=cfg["repair_map"],
        authenticated_foundation_objects=objects,foundation_ledger_entries=ledger_entries,
        accepted_prior_module_keys=accepted,receipt_authenticated_unselected_keys=peers,
        prior_object_resources=costs,foundation_output_files=output_files,
        prebuild_ledger_sha256=digest(raw_ledger),prebuild_ledger_entries=len(ledger),
        no_ledger_keys_synthesized=True,ledger_modified_by_guard=False)
    (temp/"w20-foundation31-prebuild-ledger.json").write_bytes(raw_ledger)
    write_json(temp/"w20-downstream-cache-binding.json",bound)
    print("All112 foundations and thirty unreplayed objects bound;6560 actual keys unchanged.")


def prebuild_report_guard(cfg, root, temp, bound, resource):
    path = temp / "w20-prebuild-verification.json"
    value = read_json(path)
    command = ["python3", "tools/verify.py", "--changed", cfg["comparison_base_commit"],
               "--report-json", str(temp / "w20-downstream-verification.json")]
    require(resource["command"] == ["python3", str(root / "gate/prebuild_verify.py")]
            and resource["canonical_command"] == command
            and resource["scope_adapter_sha256"] == sha(root / "gate/prebuild_monitor.py")
            and resource["scope_driver_sha256"] == sha(root / "gate/prebuild_verify.py")
            and resource["monitored_command_kind"] == "prebuild1-then-unchanged-canonical"
            and resource["monitor_sha256"] == resource["original_monitor_sha256"]
                == sha(root / "gate/resource_monitor.py")
            and resource["driver_returncode"] == resource["actual_canonical_returncode"] == 0
            and resource["canonical_was_started"] is True
            and resource["driver_receipt_sha256"] == sha(path)
            and resource["original_monitor_file_unchanged"] is True
            and resource["original_resource_observation_and_termination_core_unchanged"] is True,
            "Continuous driver/actual canonical/resource binding differs")
    require(value["schema"] == "p196-fixed31-prebuild-then-canonical-v1"
            and value["status"] == "CANONICAL_RETURNED_ZERO" and value["phase"] == "complete"
            and value["source_commit"] == os.environ["GITHUB_SHA"]
            and value["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and value["driver_sha256"] == sha(root / "gate/prebuild_verify.py")
            and value["canonical_verifier_sha256"] == sha("tools/verify.py")
            and value["canonical_command"] == command and value["canonical_started"] is True
            and value["canonical_returncode"] == 0 and value["errors"] == []
            and value["repair_map"] == cfg["repair_map"]
            and value["intake_sha256"] == bound["partial_retry_intake_sha256"]
            and value["prebuild_target_count"] == 1
            and value["preserved_foundation_count"] == 112 and value["preserved_unreplayed_count"] == 30
            and value["prebuild_ledger_modified"] is False
            and value["replay_keys_written_by_driver"] is False
            and value["prior_failed_costs_applied_to_new_objects"] is False
            and value["all_preserved_outputs_unchanged"] is True
            and value["canonical_selected_outputs_unchanged"] is True,
            "Prebuild/canonical stage did not satisfy the reviewed contract")
    reused = set(bound["unreplayed_reused_objects"])
    selected = set(bound["modules"])
    expected_order = [m for layer in cfg["topological_layers"] for m in layer if m not in reused]
    require([x["module"] for x in value["rows"]] == expected_order and len(value["rows"]) == 1
            and value["preserved_unreplayed_modules"] == sorted(reused)
            and value["prior_unreplayed_object_resources"] == bound["prior_unreplayed_object_resources"]
            and value["ledger_before_sha256"] == value["precanonical_ledger_sha256"] == bound["prebuild_ledger_sha256"],
            "Exact1-prebuild/thirty-reuse order or prior resource identity differs")
    helper = runpy.run_path(str(root / "gate/partial31.py"))
    expected_files = {"lean/" + p for m in selected for p in helper["outputs"](m)}
    require(set(value["precanonical_selected_output_files"]) == expected_files
            and len(expected_files) == 217, "Full31 pre-replay output coverage differs")
    for name, pin in value["precanonical_selected_output_files"].items():
        check_file(name, pin)
    captures = [value["canonical_capture"]]
    for row in value["rows"]:
        require(row["status"] == "built-unreplayed" and row["returncode"] == 0
                and row["command"] == ["lake", "build", row["module"]]
                and set(row["output_files"]) == {"lean/" + p for p in helper["outputs"](row["module"])},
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
    require(build["selected_module_count"]==31 and build["returncode"]==0,"Build coverage differs")
    require(replay["module_count"]==replay["requested_replay_count"]==31
            and replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
            and set(replay["accepted_module_keys"])==set(bound["modules"]),
            "All31 new modules require first official replay")
    require(axioms["endpoint_entries_checked"]==63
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
    for name,field in (("w20-foundation23-intake.json","foundation_intake_sha256"),
                       ("w20-fourth2-intake.json","fourth2_intake_sha256"),
                       ("w20-foundation31-fixtures.json","foundation_fixture_receipt_sha256"),
                       ("w20-partial31-intake.json","partial_retry_intake_sha256"),
                       ("w20-retry-fixtures.json","retry_fixture_receipt_sha256")):
        require(sha(temp/name)==bound[field],"Intake evidence changed during verification")
    api,ledger=object_api(root),read_json("lean/.lake/kernel-replay-ok.json")
    before=read_json(temp/"w20-foundation31-prebuild-ledger.json")
    require(sha(temp/"w20-foundation31-prebuild-ledger.json")==bound["prebuild_ledger_sha256"]
            and len(before)==6560 and len(ledger)==6591
            and set(ledger)-set(before)==set(bound["modules"])
            and all(ledger[m]==k for m,k in before.items()),
            "Canonical ledger must preserve the actual map and add exactly31 official keys")
    for path,pin in bound["foundation_output_files"].items():
        check_file(Path("lean")/path,pin)
    for path,pin in bound["unreplayed_output_files"].items():
        check_file(Path("lean")/path,pin)
    costs,deps={},{}
    for module,key in replay["accepted_module_keys"].items():
        require(ledger.get(module)==key==api["object_key"](module,receipt["toolchain"]),
                "New accepted object/trace/ledger mismatch")
        require(module in resource["module_totals_seconds"],"Missing new-module resource observation")
        current=resource["module_totals_seconds"][module]
        previous = bound["prior_unreplayed_object_resources"].get(module)
        prior = 0 if previous is None else previous["known_same_object_compile_replay_seconds"]
        require(numeric_cost(current) and numeric_cost(prior + current),
                "Same-object original compilation plus current replay exceeds1200 seconds")
        if previous is not None:
            require(key == previous["actual_object_key"]
                    and not any(x.get("module") == module and x.get("kind") == "compile"
                                for x in resource["invocations"]),
                    "A preserved unreplayed object was recompiled or changed")
        require(resource["known_prior_plus_current_module_seconds"][module] == prior + current,
                "Continuous monitor prior/current object accounting differs")
        costs[module]={"actual_accepted_key":key,"actual_object_key":key,
            "recognized_current_compile_replay_seconds":current,"recognized_prior_compile_seconds":prior,
            "known_same_object_compile_replay_seconds":prior+current,
            "earlier_historical_cost_unknown":False,"no_historical_cost_reset":True}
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
    require(len(requested)==len(set(requested))==63,"Exact unique endpoint union differs")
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
        thirty_original_unreplayed_objects_preserved=True,
        original_failed_source_history=bound["failed_original_source_history"],
        original_failed_prebuild_source_history=bound["failed_prebuild_source_history"],
        earlier_failed_prebuild_source_history=bound["earlier_failed_prebuild_source_history"],
        previous_failed_prebuild_source_history=bound["previous_failed_prebuild_source_history"],
        recent_failed_prebuild_source_history=bound["recent_failed_prebuild_source_history"],
        resource_monitor_sha256=sha(root/"gate/resource_monitor.py"),
        resource_receipt_sha256=sha(resource_path),known_prior_plus_current_resource_bound_seconds=1200,
        all75_prior_selected_keys_preserved=True,all112_foundation_objects_preserved=True,
        zero_lifetime_cost_inferred=False)
    out=Path(cfg["output_report"]);out.mkdir(parents=True,exist_ok=True)
    (out/"verification.json").write_bytes(raw.read_bytes())
    (out/"resource-monitor.json").write_bytes(resource_path.read_bytes())
    (out/"prebuild-verification.json").write_bytes((temp/"w20-prebuild-verification.json").read_bytes())
    write_json(out/"source_manifest.json",{"source_commit":receipt["source_commit"],
        "base_commit":receipt["base"],"source_files":cfg["source_files"]})
    write_json(out/"cache-binding.json",bound)
    write_json(out/"cohorts.json",{"accepted23":cfg["accepted23"],"fourth2":cfg["fourth2"],
        "selected_projects":cfg["projects"],"counts":cfg["counts"],
        "original_frozen31_packet":cfg["source_packet"],"proof_only_revision":cfg["source_revision_map"],
        "reviewed_repair1_map":cfg["repair_map"]})
    start,end="<!-- w20-post23-31:start -->","<!-- w20-post23-31:end -->"
    report_prefix=out.relative_to("reports").as_posix()
    for name in cfg["projects"]:
        path=Path("reports",name+".md");text=path.read_text()
        require(len(re.findall(r"^(?:Status:|UNCOMPILED:)",text,flags=re.M))==1,
                "Report must retain one canonical status line")
        text=re.sub(r"^(?:Status:|UNCOMPILED:).*$",
            "Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.",
            text,count=1,flags=re.M)
        text=re.sub(r"^# Source-only:\s*","# ",text,count=1,flags=re.I)
        require(start not in text and end not in text,"Unexpected earlier fixed31 report block")
        block=(start+"\n\n## Changed-only canonical verification\n\nVerification: source "
            +receipt["source_commit"]+" against adopted accepted foundation "+receipt["base"]
            +" passed the unchanged verifier for31 new modules,21 groups and63 endpoints. "
            "All31 received first official replay. All112 authentic foundation objects and75 prior selected keys "
            "remained unchanged, with zero new foundation compiler/checker invocations. "
            "Thirty genuine unreplayed objects were retained without recompilation; the remaining module "
            "was prebuilt in dependency order with complete compiler output retained before canonical verification. "
            "All five original compilation cost histories (7+7+10+2+4 objects) were added to their first official replay costs. "
            "Failed original-source, diagnostic and later prebuild costs remain separately preserved history. "
            "The seven peer ledger absences retain their original receipt-authenticated object provenance. "
            "Only the two Fourth53 entries read from the genuine original saved ledger were merged before this gate. "
            "Historical object-bound resource costs and original limit qualifications remain explicit; "
            "the new modules satisfy the unchanged6GiB/1200-second resource contract. "
            "No cap witness or P196 resolution is asserted.\n\n"
            "[Canonical receipt]("+report_prefix+"/verification.json) | "
            "[Source manifest]("+report_prefix+"/source_manifest.json) | "
            "[Object and resource binding]("+report_prefix+"/cache-binding.json)\n\n"+end+"\n")
        path.write_text(text.rstrip()+"\n\n"+block)
    print("Fixed31 accepted:63 audits;112 foundation objects and75 prior keys preserved.")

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
        subprocess.run(["git", "commit", "-m", "Record fixed31 canonical acceptance and genuine foundation reuse"], check=True)
        subprocess.run(["git", "push", "origin", "HEAD:refs/heads/" + branch], check=True)


if __name__ == "__main__":
    commands={"bootstrap":bootstrap,"source":source_guard,"cache":cache_guard,
              "report":report,"artifact":artifact_record,"publish":publish}
    require(len(sys.argv)==2 and sys.argv[1] in commands,"Unknown gate subcommand")
    commands[sys.argv[1]]()
