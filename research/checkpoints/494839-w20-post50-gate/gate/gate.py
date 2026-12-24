"""Changed-only verification for the frozen post50 cohort.

This driver authenticates existing evidence and checks the unchanged canonical
verifier's real result. It never fabricates replay-ledger entries.
"""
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
    require(cfg["ready"] is True and cfg["schema"] == "p196-post50-changed-cohort-v1",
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
            (expected["modules"], expected["projects"], expected["endpoints"]) == (23, 13, 70),
            "Frozen23 scope differs")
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
    require(cfg["comparison_base_kind"] == "accepted50-publication-receipt-no-extra-active-lean-delta",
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
    require(set(cfg["expected_existing87_sha256"]) == set(cfg["accepted50_full_closure"]["required_source_modules"])
            and len(cfg["expected_existing87_sha256"]) == 87, "Foundation closure differs")
    require(len(cfg["current_import_closure_sha256"]) == 79
            and len(cfg["preservation_import_closure_sha256"]) == 110,
            "Selected or retained source closure differs")
    require(set(cfg["accepted50"]["modules"]) == {module_name(p) for p in cfg["expected_existing50_source_files"]}
            and len(cfg["accepted50"]["modules"]) == 50, "Accepted50 source union differs")
    require(isinstance(cfg["source_stage_tree"], str) and re.fullmatch(r"[0-9a-f]{40}", cfg["source_stage_tree"]), "Missing source-stage tree")
    return cfg, root

def fetch_commit(ref):
    require(isinstance(ref, str) and re.fullmatch(r"[0-9a-f]{40}", ref), "Invalid immutable ref")
    if git("cat-file", "-e", ref + "^{commit}", check=False).returncode:
        subprocess.run(["git", "fetch", "--no-tags", "origin", ref], check=True)
    require(git("rev-parse", ref + "^{commit}").stdout.decode().strip() == ref, "Fetched ref differs")

def bootstrap():
    cfg, root = settings()
    refs = {cfg["comparison_base_commit"], cfg["source_stage_commit"],
            cfg["source_packet"]["commit"], cfg["dependency21"]["receipt_commit"],
            cfg["accepted50"]["source_commit"], cfg["accepted50_publication"]["retained_commit"],
            cfg["accepted50_publication"]["recovery"]["source_commit"],
            cfg["accepted50_publication"]["recovery"]["receipt_commit"],
            cfg["accepted50_full_closure"]["retention_commit"],
            cfg["partial_retry"]["retention_commit"], cfg["partial_retry"]["source_commit"]}
    refs.update(p["source_commit"] for p in cfg["unselected_peer_receipts"])
    # Match normal CI: only top-level source fields in source_manifest.json.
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
    require(git("rev-parse", cfg["source_stage_commit"] + "^{tree}").stdout.decode().strip() == cfg["source_stage_tree"], "Source-stage tree differs")
    packet = git_file(cfg["source_packet"]["commit"], cfg["source_packet"]["path"])
    require(packet is not None and hashlib.sha1(b"blob " + str(len(packet)).encode() + b"\0" + packet).hexdigest() == cfg["source_packet"]["git_blob"], "Frozen source packet differs")
    require(git("merge-base", "--is-ancestor", cfg["comparison_base_commit"], "HEAD", check=False).returncode == 0,
            "Accepted50 comparison base is not an ancestor")
    require(git("merge-base", "--is-ancestor", cfg["source_stage_commit"], "HEAD", check=False).returncode == 0,
            "Reviewed source stage is not an ancestor")
    with Path(os.environ["GITHUB_ENV"]).open("a") as stream:
        for name, value in (("FRESH_MAIN_BASE", cfg["comparison_base_commit"]),
                            ("DOWNSTREAM_REPORT", cfg["output_report"])):
            require("\n" not in value, "Invalid workflow environment value")
            print(name + "=" + value, file=stream)
    print("Immutable comparison, foundation and historical source snapshots are present.")

def baseline_guard(cfg):
    for path in cfg["protected_tools"]:
        current = Path(path).read_bytes() if Path(path).is_file() else None
        require(current == git_file(cfg["comparison_base_commit"], path),
                "Protected base file changed: " + path)
    for path, pin in cfg["expected_existing50_source_files"].items():
        check_file(path, pin)
        require(git_file(cfg["comparison_base_commit"], path) == Path(path).read_bytes(),
                "Accepted50 source changed since comparison base")
    for path, pin in cfg["expected_existing50_registry_files"].items():
        check_file(path, pin)
        require(git_file(cfg["comparison_base_commit"], path) == Path(path).read_bytes(),
                "Accepted50 registry changed since comparison base")
    for name, entry in cfg["expected_existing50_projects"].items():
        require(read_json("lean/registry.d/" + name + ".json") == {name: entry},
                "Accepted50 registration differs")
    for module, fingerprint in cfg["expected_existing87_sha256"].items():
        path = module_path(module)
        require(Path(path).is_file() and not Path(path).is_symlink() and sha(path) == fingerprint,
                "Existing import source differs: " + module)
    require(cfg["comparison_base_commit"] == cfg["accepted50_publication"]["recovery"]["receipt_commit"],
            "Only the successful publication receipt may be the changed-only base")

def source_guard():
    cfg, root = settings()
    baseline_guard(cfg)
    changed = {}
    for line in git("diff", "--name-status", cfg["comparison_base_commit"], "HEAD", "--", "lean").stdout.decode().splitlines():
        cells = line.split("\t")
        require(len(cells) == 2, "Unexpected rename or ambiguous active Lean diff")
        changed[cells[1]] = cells[0]
    expected_paths = set(cfg["source_files"]) | set(cfg["registry_files"])
    require(set(changed) == expected_paths and set(changed.values()) == {"A"},
            "Changed-only gate must add exactly the frozen23 sources and13 registries")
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
    module_spec = importlib.util.spec_from_file_location("p196_post50_lean_source", "tools/lean_source.py")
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
    print("Exactly23 new sources,13 groups and70 endpoints are bound; accepted50 sources are unchanged.")

def object_api(root):
    return runpy.run_path(str(root / "gate/accepted50_cache.py"))

def foundation_api(root):
    return runpy.run_path(str(root / "gate/foundation50.py"))

def partial_retry_guard(cfg, root, temp, api, ledger, toolchain, intake_sha):
    pins = cfg["partial_retry"]
    path = temp / "w20-partial23-intake.json"
    item = read_json(path)
    require(item["schema"] == "p196-post50-twenty-one-unreplayed-intake-receipt-v1"
            and item["status"] == "UNACCEPTED_TWENTY_ONE_OBJECTS_RESTORED"
            and item["source_commit"] == os.environ["GITHUB_SHA"]
            and item["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and item["helper_sha256"] == sha(root / "gate/partial23.py"),
            "Partial intake is not bound to this exact source")
    require(item["original_source_commit"] == pins["source_commit"]
            and item["original_run_id"] == pins["run_id"] and item["original_job_id"] == pins["job_id"]
            and item["retention_commit"] == pins["retention_commit"]
            and item["original_canonical_status"] == "failed"
            and item["acceptance_inferred"] is False and item["compiler_or_checker_executed"] is False
            and item["archived_ledger_installed"] is False and item["ledger_modified"] is False,
            "Failed partial output cannot be labelled accepted")
    require(item["foundation_intake_sha256"] == intake_sha
            and item["ledger_before_sha256"] == item["ledger_after_sha256"]
                == sha("lean/.lake/kernel-replay-ok.json") == pins["ledger"]["sha256"],
            "Partial intake changed the actual serialized ledger")
    require(item["restored_module_count"] == 21 and item["restored_output_count"] == 147
            and set(item["objects"]) == set(pins["reuse_modules"])
            and set(item["outputs"]) == set(pins["output_files"])
            and item["repairs"] == pins["repairs"] and item["raw_evidence"] == pins["raw_pins"]
            and item["missing_modules"] == pins["absent_modules"]
            and not set(item["reused_import_closure"]) & set(pins["repairs"]),
            "Partial restore scope or source dependency differs")
    fixture = read_json(temp / "w20-partial23-fixtures.json")
    require(fixture["status"] == "passed" and fixture["tests_run"] == 10
            and fixture["failures"] == fixture["errors"] == fixture["returncode"] == 0
            and fixture["timed_out"] is False
            and fixture["source_commit"] == os.environ["GITHUB_SHA"]
            and fixture["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and fixture["helper_sha256"] == sha(root / "gate/partial23.py")
            and fixture["test_source_sha256"] == sha(root / "gate/test_partial23.py")
            and fixture["foundation_sha256"] == sha(root / "gate/foundation50.py")
            and fixture["safe_io_sha256"] == sha(root / "gate/generic_cache.py")
            and fixture["log_sha256"] == sha(temp / "w20-partial23-fixtures.log")
            and fixture["process_virtual_memory_limit_bytes"] == 2147483648
            and fixture["command_wall_limit_seconds"] == 120
            and fixture["compiler_or_checker_executed"] is False
            and fixture["live_cache_or_ledger_modified"] is False,
            "Exact ten partial-intake fixtures did not pass")
    for out, old in (("w20-partial23-prior-resource.json", "evidence/w20-resource-monitor.json"),
                     ("w20-partial23-prior-verification.json", "evidence/w20-downstream-verification.json"),
                     ("w20-partial23-inherited-resource.json", "evidence/w20-partial23-prior-resource.json"),
                     ("w20-partial23-inherited-intake.json", "evidence/w20-partial23-intake.json"),
                     ("w20-partial23-ancestor-resource.json", "evidence/w20-partial23-inherited-resource.json"),
                     ("w20-partial23-ancestor-intake.json", "evidence/w20-partial23-inherited-intake.json"),
                     ("w20-partial23-earliest-resource.json", "evidence/w20-partial23-ancestor-resource.json"),
                     ("w20-partial23-earliest-intake.json", "evidence/w20-partial23-ancestor-intake.json"),
                     ("w20-partial23-oldest-resource.json", "evidence/w20-partial23-earliest-resource.json"),
                     ("w20-partial23-oldest-intake.json", "evidence/w20-partial23-earliest-intake.json")):
        check_file(temp / out, pins["raw_pins"][old])
    check_file(temp / "w20-partial23-diagnostic-resource.json",
               pins["raw_pins"]["evidence/w20-partial23-diagnostic-resource.json"])
    prior = read_json(temp / "w20-partial23-prior-resource.json")
    inherited_resource = read_json(temp / "w20-partial23-inherited-resource.json")
    inherited_intake = read_json(temp / "w20-partial23-inherited-intake.json")
    ancestor_resource = read_json(temp / "w20-partial23-ancestor-resource.json")
    ancestor_intake = read_json(temp / "w20-partial23-ancestor-intake.json")
    earliest_resource = read_json(temp / "w20-partial23-earliest-resource.json")
    earliest_intake = read_json(temp / "w20-partial23-earliest-intake.json")
    oldest_resource = read_json(temp / "w20-partial23-oldest-resource.json")
    oldest_intake = read_json(temp / "w20-partial23-oldest-intake.json")
    require(item["inherited_attempt_history"] == {k: inherited_intake[k] for k in
            ("original_source_commit", "original_run_id", "raw_evidence", "diagnostic_evidence",
             "failed_attempt_costs_without_reusable_object", "diagnostic_compile_costs_without_reusable_object",
             "inherited_attempt_history")},
            "Inherited failed/diagnostic history differs")
    require(item["failed_attempt_costs_without_reusable_object"] == {
            m: prior["module_totals_seconds"][m] for m in pins["repairs"]}
            and item["diagnostic_compile_costs_without_reusable_object"] == {}
            and item["diagnostic_evidence"] == pins["diagnostic"]
            and pins["diagnostic"]["separate_diagnostic_run"] is False,
            "Failed/diagnostic no-object resource history differs")
    for module, obj in item["objects"].items():
        expected = pins["objects"][module]
        base = Path("lean/.lake/build/lib/lean", *module.split("."))
        require(module not in ledger and obj["actual_saved_ledger_key"] is None and obj["accepted"] is False
                and api["object_key"](module, toolchain) == obj["actual_object_key"] == expected["actual_object_key"]
                and sha(str(base) + ".olean") == obj["olean_sha256"] == expected["olean_sha256"]
                and sha(str(base) + ".trace") == obj["trace_sha256"] == expected["trace_sha256"]
                and obj["recognized_prior_compile_seconds"] == expected["recognized_same_object_compile_seconds"]
                and obj["prior_resource_sha256"] == expected["compile_cost_resource_sha256"]
                and obj["compile_cost_source_run"] == expected["compile_cost_source_run"]
                and numeric_cost(obj["recognized_prior_compile_seconds"]),
                "Reused unreplayed object identity/cost differs")
        if module in inherited_intake["objects"]:
            earlier = inherited_intake["objects"][module]
            if module in oldest_intake["objects"]:
                origin, origin_path, origin_run = oldest_resource, "w20-partial23-oldest-resource.json", 51647487838
            elif module in earliest_intake["objects"]:
                origin, origin_path, origin_run = earliest_resource, "w20-partial23-earliest-resource.json", 51652801283
            elif module in ancestor_intake["objects"]:
                origin, origin_path, origin_run = ancestor_resource, "w20-partial23-ancestor-resource.json", 51657381220
            else:
                origin, origin_path, origin_run = inherited_resource, "w20-partial23-inherited-resource.json", 51661305272
            require(module not in prior["module_totals_seconds"]
                    and obj["actual_object_key"] == earlier["actual_object_key"]
                    and obj["recognized_prior_compile_seconds"] == earlier["recognized_prior_compile_seconds"]
                        == origin["module_totals_seconds"][module]
                    and obj["prior_resource_sha256"] == sha(temp / origin_path)
                    and obj["compile_cost_source_run"] == origin_run,
                    "Inherited original object cost was reset or rebound")
            if module in ancestor_intake["objects"]:
                ancestor = ancestor_intake["objects"][module]
                require(obj["actual_object_key"] == ancestor["actual_object_key"]
                        and obj["recognized_prior_compile_seconds"] == ancestor["recognized_prior_compile_seconds"]
                        and module not in inherited_resource["module_totals_seconds"],
                        "Earlier same-object resource history differs")
            if module in earliest_intake["objects"]:
                earliest = earliest_intake["objects"][module]
                require(obj["actual_object_key"] == earliest["actual_object_key"]
                        and obj["recognized_prior_compile_seconds"] == earliest["recognized_prior_compile_seconds"]
                        and module not in ancestor_resource["module_totals_seconds"],
                        "Earlier ten-object resource history differs")
            if module in oldest_intake["objects"]:
                oldest = oldest_intake["objects"][module]
                require(obj["actual_object_key"] == oldest["actual_object_key"]
                        and obj["recognized_prior_compile_seconds"] == oldest["recognized_prior_compile_seconds"]
                        and module not in earliest_resource["module_totals_seconds"],
                        "Earliest same-object resource history differs")
        else:
            require(obj["recognized_prior_compile_seconds"] == prior["module_totals_seconds"][module]
                    and obj["prior_resource_sha256"] == sha(temp / "w20-partial23-prior-resource.json")
                    and obj["compile_cost_source_run"] == pins["run_id"],
                    "Latest emitted object cost differs")
    for name, pin in pins["output_files"].items():
        check_file(Path("lean") / name, pin)
    return item, sha(path), sha(temp / "w20-partial23-fixtures.json")

def cache_guard():
    cfg, root = settings()
    baseline_guard(cfg)
    temp = Path(os.environ["RUNNER_TEMP"])
    bound = read_json(temp / "w20-downstream-input-binding.json")
    require(bound["source_commit"] == os.environ["GITHUB_SHA"]
            and bound["source_files"] == cfg["source_files"], "Source guard was not run")
    intake_path = temp / "w20-foundation50-intake.json"
    intake = read_json(intake_path)
    require(intake["status"] == "accepted50-and-authenticated-full87-restored"
            and intake["source_commit"] == os.environ["GITHUB_SHA"]
            and intake["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and intake["helper_sha256"] == sha(root / "gate/foundation50.py"),
            "Foundation intake is not bound to this source")
    fixture_path = temp / "w20-foundation50-fixtures.json"
    fixture = read_json(fixture_path)
    require(fixture["schema"] == "w20-foundation50-hosted-fixtures-v1"
            and fixture["status"] == "passed" and fixture["returncode"] == 0
            and fixture["tests_run"] == 23
            and fixture["source_commit"] == os.environ["GITHUB_SHA"]
            and fixture["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and fixture["foundation_helper_sha256"] == sha(root / "gate/foundation50.py")
            and fixture["test_source_sha256"] == sha(root / "gate/test_foundation50.py")
            and fixture["gate_sha256"] == sha(root / "gate/gate.py")
            and fixture["fixture_log_sha256"] == sha(temp / "w20-foundation50-fixtures.log"),
            "All23 bounded fixtures must pass on these exact sources")
    require(fixture["process_virtual_memory_limit_bytes"] == 2147483648
            and fixture["command_wall_limit_seconds"] == 120
            and fixture["live_cache_or_ledger_modified"] is False
            and fixture["compiler_or_checker_executed"] is False,
            "Fixture execution scope differs")
    api = object_api(root)
    original, _, binding, _, source = api["evidence"]()
    keys = original["phases"]["kernel_replay"]["accepted_module_keys"]
    require(keys == intake["accepted_module_keys"] and len(keys) == 50, "Accepted50 keys differ")
    ledger_path = Path("lean/.lake/kernel-replay-ok.json")
    require(sha(ledger_path) == intake["ledger_after_closure_sha256"]
            == intake["ledger_before_closure_sha256"], "Full-closure intake changed the saved ledger")
    ledger = read_json(ledger_path)
    toolchain = Path("lean/lean-toolchain").read_text().strip()
    require(toolchain == original["toolchain"], "Foundation toolchain differs")
    require(set(intake["objects"]) == set(cfg["expected_existing87_sha256"]), "Object closure differs")
    for module, obj in intake["objects"].items():
        base = Path("lean/.lake/build/lib/lean", *module.split("."))
        require(api["object_key"](module, toolchain) == obj["actual_object_key"]
                and sha(str(base) + ".olean") == obj["olean_sha256"]
                and sha(str(base) + ".trace") == obj["trace_sha256"],
                "Restored foundation object changed: " + module)
        require(ledger.get(module) == intake["ledger_entries_for_closure"][module],
                "A foundation ledger entry was modified")
    for module, key in keys.items():
        require(ledger.get(module) == key == intake["objects"][module]["actual_object_key"],
                "Missing actual accepted50 ledger entry")
    partial, partial_sha, partial_fixture_sha = partial_retry_guard(
        cfg, root, temp, api, ledger, toolchain, sha(intake_path))
    for module in bound["modules"]:
        require(module not in ledger, "Unexpected earlier replay key for a new23 module")
        if module not in partial["objects"]:
            stem = Path("lean/.lake/build/lib/lean", *module.split("."))
            require(not Path(str(stem) + ".olean").exists(), "Unbound new23 object already exists")
    bound.update(
        accepted50_module_keys=keys,
        accepted50_provenance=intake["original_run"],
        accepted50_publication=intake["publication_recovery"],
        authenticated_foundation_objects=intake["objects"],
        foundation_ledger_entries=intake["ledger_entries_for_closure"],
        prior_object_resources=intake["prior_object_resources"],
        receipt_authenticated_unselected_keys=intake["receipt_authenticated_unselected_keys"],
        foundation_intake_sha256=sha(intake_path),
        foundation_fixture_receipt_sha256=sha(fixture_path),
        prebuild_ledger_sha256=sha(ledger_path),
        no_ledger_keys_synthesized=True,
        ledger_modified_by_guard=False,
        minimum_unchanged_accepted50_keys=50,
        unreplayed_reused_objects=partial["objects"],
        partial_retry_intake_sha256=partial_sha,
        partial_retry_fixture_sha256=partial_fixture_sha,
        failed_attempt_costs_without_reusable_object=partial["failed_attempt_costs_without_reusable_object"],
        diagnostic_compile_costs_without_reusable_object=partial["diagnostic_compile_costs_without_reusable_object"],
        inherited_attempt_history=partial["inherited_attempt_history"],
        prior_partial_retry=cfg["partial_retry"],
    )
    require(set(bound["prior_object_resources"]) == set(cfg["expected_existing87_sha256"]),
            "Resource provenance does not cover the retained foundation")
    write_json(temp / "w20-downstream-input-binding.json", bound)
    print("All50 accepted keys and87 actual objects are authenticated;23 first official replays remain required.")

def report():
    cfg, root = settings()
    baseline_guard(cfg)
    temp = Path(os.environ["RUNNER_TEMP"])
    bound = read_json(temp / "w20-downstream-input-binding.json")
    raw = temp / "w20-downstream-verification.json"
    receipt = read_json(raw)
    require(receipt["status"] == "passed" and receipt["mode"] == "changed" and not receipt["errors"],
            "Canonical verification did not pass")
    require(receipt["source_commit"] == os.environ["GITHUB_SHA"]
            and receipt["base"] == cfg["comparison_base_commit"], "Canonical source/base differs")
    require(set(receipt["requested_build_modules"]) == set(bound["modules"])
            and set(receipt["requested_audit_projects"]) == set(cfg["projects"]),
            "Changed-only canonical selection differs")
    require(set(receipt["allowed_axioms"]) == ALLOWED_AXIOMS, "Canonical axiom policy differs")
    require(receipt["verification_script_sha256"] == sha("tools/verify.py")
            and receipt["verification_support_sha256"]["lean_source.py"] == sha("tools/lean_source.py"),
            "Canonical tool identity differs")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(receipt["phases"][phase]["status"] == "passed"
                and not receipt["phases"][phase].get("errors", []), "Canonical phase failed: " + phase)
    build, replay, axioms = (receipt["phases"][p] for p in ("build", "kernel_replay", "axioms"))
    require(build["selected_module_count"] == 23 and build["returncode"] == 0,
            "Build coverage differs")
    require(replay["module_count"] == 23 and replay["incomplete_count"] == 0
            and replay["accepted_unchanged_count"] == 0 and replay["requested_replay_count"] == 23,
            "All23 new modules need their first official replay")
    require(set(replay["accepted_module_keys"]) == set(bound["modules"]), "Replay key coverage differs")
    require(axioms["endpoint_entries_checked"] == 70
            and set(receipt["endpoint_audits"]) == set(cfg["projects"]), "Endpoint coverage differs")
    resources_path = temp / "w20-resource-monitor.json"
    resources = read_json(resources_path)
    require(resources["status"] == "passed" and resources["canonical_returncode"] == 0
            and resources["violations"] == [], "Resource supervision failed")
    require(resources["source_commit"] == os.environ["GITHUB_SHA"]
            and resources["invocation_limit_seconds"] == resources["module_limit_seconds"] == 1200
            and resources["memory_limit_bytes"] == 6442450944, "Resource limits/identity differ")
    require(resources["command"] == ["python3", "tools/verify.py", "--changed",
            cfg["comparison_base_commit"], "--report-json", str(raw)], "Supervised command differs")
    require(resources["monitor_sha256"] == sha(root / "gate/resource_monitor.py")
            and resources["canonical_verifier_sha256"] == sha("tools/verify.py"),
            "Resource code identity differs")
    require(resources["worker_environment"] == {
        "LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1",
        "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"}
        and resources["replay_ledger_modified_by_monitor"] is False, "Worker/ledger contract differs")
    require(all(numeric_cost(v) for v in resources["module_totals_seconds"].values()),
            "Nonfinite, negative or oversized resource total")
    require(sha(temp / "w20-foundation50-intake.json") == bound["foundation_intake_sha256"],
            "Foundation evidence changed during canonical verification")
    require(sha(temp / "w20-partial23-intake.json") == bound["partial_retry_intake_sha256"]
            and sha(temp / "w20-partial23-fixtures.json") == bound["partial_retry_fixture_sha256"],
            "Partial intake evidence changed during verification")
    api, ledger = object_api(root), read_json("lean/.lake/kernel-replay-ok.json")
    reused = bound["unreplayed_reused_objects"]
    require(set(reused) == set(cfg["partial_retry"]["reuse_modules"]), "Reused-object scope differs")
    require(not any(x["kind"] == "compile" and x.get("module") in reused
                    for x in resources["invocations"]), "A genuine reused object was redundantly compiled")
    for name, pin in cfg["partial_retry"]["output_files"].items():
        check_file(Path("lean") / name, pin)
    costs, dependencies = {}, {}
    for module, key in replay["accepted_module_keys"].items():
        require(ledger.get(module) == key == api["object_key"](module, receipt["toolchain"]),
                "Current accepted object/trace/ledger mismatch")
        require(module in resources["module_totals_seconds"], "Missing new-module resource observation")
        prior = reused.get(module)
        previous = prior["recognized_prior_compile_seconds"] if prior else 0
        current = resources["module_totals_seconds"][module]
        if prior:
            require(key == prior["actual_object_key"], "Reused object changed before first official replay")
        require(numeric_cost(previous + current), "Same-object compile plus replay exceeds1200 seconds")
        costs[module] = {
            "actual_accepted_key": key, "actual_object_key": key,
            "recognized_current_compile_replay_seconds": current,
            "recognized_prior_compile_seconds": previous,
            "known_same_object_compile_replay_seconds": previous + current,
            "prior_failed_attempt_object_reused": prior is not None,
            "prior_resource_sha256": prior["prior_resource_sha256"] if prior else None,
            "earlier_historical_cost_unknown": False, "no_historical_cost_reset": True,
        }
    for module, obj in bound["authenticated_foundation_objects"].items():
        actual_key = api["object_key"](module, receipt["toolchain"])
        require(actual_key == obj["actual_object_key"], "Existing foundation object changed: " + module)
        require(ledger.get(module) == bound["foundation_ledger_entries"][module],
                "Existing foundation ledger entry changed: " + module)
        current = resources["module_totals_seconds"].get(module, 0)
        require(current == 0, "An unchanged foundation received a redundant compile/replay: " + module)
        previous = bound["prior_object_resources"][module]
        require(previous["actual_object_key"] == actual_key
                and numeric_cost(previous["known_same_object_compile_replay_seconds"]),
                "Prior resource identity differs")
        dependencies[module] = dict(previous, recognized_current_compile_replay_seconds=0,
                                    current_gate_selected=False, no_historical_cost_reset=True)
    for module, key in bound["accepted50_module_keys"].items():
        require(ledger.get(module) == key, "Accepted50 key was not preserved")
    for path, pin in cfg["source_files"].items():
        check_file(path, pin)
        require(receipt["source_modules_sha256"][module_name(path)] == pin["sha256"],
                "Canonical selected source differs")
    for name, project in cfg["projects"].items():
        check_file("lean/registry.d/" + name + ".json", cfg["registry_files"]["lean/registry.d/" + name + ".json"])
        audit = receipt["endpoint_audits"][name]
        require(set(audit["requested"]) == set(audit["observed_axioms"]) == set(project["endpoints"]),
                "Endpoint statement correspondence differs")
        require(all(set(xs) <= ALLOWED_AXIOMS for xs in audit["observed_axioms"].values()),
                "Unapproved axiom")
    tree = {"modules": receipt["source_modules_sha256"], "registry": receipt["registry_sha256"],
            "toolchain": receipt["toolchain"]}
    require(digest(json.dumps(tree, sort_keys=True).encode()) == receipt["source_tree_sha256"],
            "Canonical tree fingerprint differs")
    for path, value in bound["preserved_files_sha256"].items():
        require(sha(path) == value, "Protected input changed during verification")
    bound.update(current_object_resource_costs=costs,
                 unchanged_foundation_object_resources=dependencies,
                 resource_monitor_sha256=sha(root / "gate/resource_monitor.py"),
                 resource_receipt_sha256=sha(resources_path),
                 known_prior_plus_current_resource_bound_seconds=1200,
                 all50_prior_selected_keys_preserved=True,
                 all87_foundation_objects_preserved=True,
                 zero_lifetime_cost_inferred=False)
    out = Path(cfg["output_report"])
    out.mkdir(parents=True, exist_ok=True)
    (out / "verification.json").write_bytes(raw.read_bytes())
    (out / "resource-monitor.json").write_bytes(resources_path.read_bytes())
    write_json(out / "source_manifest.json", {"source_commit": receipt["source_commit"],
        "base_commit": receipt["base"], "source_files": cfg["source_files"]})
    write_json(out / "cache-binding.json", bound)
    write_json(out / "cohorts.json", {"accepted50": cfg["accepted50"],
        "accepted50_publication": cfg["accepted50_publication"],
        "accepted50_full_closure": cfg["accepted50_full_closure"],
        "selected_projects": cfg["projects"], "counts": cfg["counts"]})
    start, end = "<!-- w20-post50-23:start -->", "<!-- w20-post50-23:end -->"
    report_prefix = out.relative_to("reports").as_posix()
    for name in cfg["projects"]:
        path = Path("reports", name + ".md")
        text = path.read_text()
        require(len(re.findall(r"^(?:Status:|UNCOMPILED:)", text, flags=re.M)) == 1,
                "Report must retain one canonical status line")
        text = re.sub(r"^(?:Status:|UNCOMPILED:).*$",
                      "Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.",
                      text, count=1, flags=re.M)
        text = re.sub(r"^# Source-only:\s*", "# ", text, count=1, flags=re.I)
        require(start not in text and end not in text, "Unexpected earlier cohort report block")
        block = (start + "\n\n## Changed-only canonical verification\n\nVerification: source \x60"
                 + receipt["source_commit"] + "\x60 against accepted50 publication \x60"
                 + receipt["base"] + "\x60 passed the unchanged canonical verifier for23 new modules,13 groups and70 endpoints. "
                 "All23 received first official replay. All50 earlier accepted keys and87 authenticated foundation objects remained unchanged; "
                 "none received a new compilation or replay invocation. The original50 workflow remains recorded as a mathematical/resource pass followed by a maintenance failure, "
                 "with its separate successful publication recovery retained. Unselected peer objects with earlier receipt-authenticated acceptance retain their actual missing ledger entries; no keys were invented. "
                 "Twenty-one genuine previously compiled but unreplayed objects were reused; their earlier object-bound compile times were added to first replay, "
                 "while failed no-object and diagnostic-only costs remain separate retained evidence. "
                 "Current compile-plus-replay time was measured under one worker,6GiB virtual memory and1200 seconds per module. "
                 "Historical costs remain attached to the same objects; unknown earlier cost is not reported as zero. "
                 "Every registered hypothesis remains explicit. No cap witness or P196 resolution is asserted.\n\n"
                 "[Canonical receipt](" + report_prefix + "/verification.json) | "
                 "[Source manifest](" + report_prefix + "/source_manifest.json) | "
                 "[Object and resource binding](" + report_prefix + "/cache-binding.json)\n\n" + end + "\n")
        path.write_text(text.rstrip() + "\n\n" + block)
    print("Frozen23 accepted;70 endpoint audits passed; all50 keys and87 foundation objects preserved.")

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
        subprocess.run(["git", "commit", "-m", "Record frozen23 canonical acceptance and exact foundation reuse"], check=True)
        subprocess.run(["git", "push", "origin", "HEAD:refs/heads/" + branch], check=True)

if __name__ == "__main__":
    commands = {"bootstrap": bootstrap, "sources": source_guard, "cache": cache_guard,
                "report": report, "artifact-record": artifact_record, "publish": publish}
    require(len(sys.argv) == 2 and sys.argv[1] in commands, "usage: gate.py bootstrap|sources|cache|report|artifact-record|publish")
    commands[sys.argv[1]]()
