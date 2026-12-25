"""Changed-only canonical verification of fresh4 on authentic accepted191 foundations."""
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
    require(cfg["ready"] is True and cfg["schema"] == "p196-terminal16-leaf4-changed-cohort-v1",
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
            (expected["modules"], expected["projects"], expected["endpoints"]) == (4, 4, 4),
            "Fixed4 scope differs")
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
    require(cfg["comparison_base_kind"] == "actual34-canonical-success-publication",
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
    require(len(cfg["current_import_closure_sha256"]) == 54
            and cfg["required_import_closure_sha256"] == cfg["current_import_closure_sha256"]
            and len(cfg["preservation_import_closure_sha256"]) == 195
            and set(cfg["preservation_import_closure_sha256"]) == selected | set(cfg["expected_existing191_sha256"])
            and len(cfg["expected_existing191_sha256"]) == 191
            and len(cfg["expected_existing157_sha256"]) == 157
            and all(cfg["expected_existing191_sha256"][m] == h
                    for m,h in cfg["expected_existing157_sha256"].items())
            and not selected & set(cfg["expected_existing191_sha256"]),
            "Selected54 or preserved195 source closure differs")
    require(cfg["accepted31"]["whole_workflow_conclusion"] == "success"
            and cfg["accepted31"]["canonical_status"] == "passed"
            and cfg["foundation157"]["counts"]["objects"] == 157
            and cfg["foundation157"]["counts"]["composed_ledger_entries"] == 6605
            and set(cfg["foundation157"]["cohorts"]) == {"light6", "priority8"},
            "Actual accepted31 plus the disjoint accepted14 foundation composition differs")
    require(cfg["accepted34"]["source_commit"] == "35b524d052c2687cc5399040701e627effee5c86"
            and cfg["accepted34"]["receipt_commit"] == cfg["comparison_base_commit"]
                == "feec303ae60bb0cd8115dd29ff167464c802e3e5"
            and cfg["accepted34"]["whole_workflow_conclusion"] == "success"
            and cfg["accepted34"]["canonical_status"] == "passed"
            and len(cfg["expected_existing34_source_files"]) == 34
            and len(cfg["expected_existing34_projects"]) == 34,
            "Actual successful34 publication binding differs")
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
            cfg["accepted31_retained"]["commit"]}
    refs.update(p["source_commit"] for p in cfg["unselected_peer_receipts"])
    for cohort in cfg["foundation157"]["cohorts"].values():
        refs.update((cohort["source_commit"], cohort["receipt_commit"], cohort["retained"]["commit"]))
    refs.update((cfg["accepted34"]["source_commit"], cfg["accepted34"]["receipt_commit"],
                 cfg["foundation191"]["retained"]["commit"]))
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
                ==cfg["source_packet"]["git_blob"],"Original fixed4 packet differs")
    for ref in (cfg["comparison_base_commit"],cfg["source_stage_commit"]):
        require(git("merge-base","--is-ancestor",ref,"HEAD",check=False).returncode==0,
                "Immutable comparison/source stage is not an ancestor")
    with Path(os.environ["GITHUB_ENV"]).open("a") as stream:
        for name,value in (("FRESH_MAIN_BASE",cfg["comparison_base_commit"]),
                           ("DOWNSTREAM_REPORT",cfg["output_report"])):
            require("\n" not in value,"Invalid environment value")
            print(name+"="+value,file=stream)
    print("Actual accepted34 publication and fixed4 source snapshots bound.")


def baseline_guard(cfg):
    for path in cfg["protected_tools"]:
        current=Path(path).read_bytes() if Path(path).is_file() else None
        require(current==git_file(cfg["comparison_base_commit"],path),
                "Protected base file changed: "+path)
    for path,pin in cfg["expected_foundation_registry_files"].items():
        require(check_file(path,pin)==git_file(cfg["comparison_base_commit"],path),
                "An accepted foundation registration changed")
    for module,fingerprint in cfg["expected_existing191_sha256"].items():
        path=module_path(module)
        require(sha(path)==fingerprint and Path(path).read_bytes()
                ==git_file(cfg["comparison_base_commit"],path),"Foundation source changed")
    for path,pin in cfg["expected_existing31_source_files"].items():
        require(check_file(path,pin)==git_file(cfg["comparison_base_commit"],path),
                "Actual accepted31 source bytes changed")
    for name,project in cfg["expected_existing31_projects"].items():
        require(read_json("lean/registry.d/"+name+".json")=={name:project},
                "Actual accepted31 registration differs")


    require(git("show", "-s", "--format=%P", cfg["comparison_base_commit"]).stdout.decode().split()
            == [cfg["accepted34"]["source_commit"]],
            "Actual successful34 publication ancestry differs")
    for path, pin in cfg["expected_existing34_source_files"].items():
        require(check_file(path, pin) == git_file(cfg["comparison_base_commit"], path),
                "An actual accepted34 source changed")
    for name, project in cfg["expected_existing34_projects"].items():
        require(read_json("lean/registry.d/"+name+".json") == {name:project},
                "An actual accepted34 registration changed")
        report_path = Path("reports",name+".md")
        require(report_path.is_file() and not report_path.is_symlink()
                and report_path.read_bytes() == git_file(cfg["comparison_base_commit"],report_path),
                "An actual accepted34 canonical report changed")
    for path, pin in cfg["foundation157"]["canonical_reports"].items():
        require(check_file(path, pin) == git_file(cfg["comparison_base_commit"], path),
                "An actual accepted14 published report changed")

def source_guard():
    cfg, root = settings()
    baseline_guard(cfg)
    for name, field in (("SOURCE_PACKET.json", "source_packet"),
                        ("SOURCE_IDENTITY.json", "source_identity"),
                        ("PARSER_COVERAGE.json", "parser_coverage"),
                        ("source-reviews/REPORT_PREPARATION.json", "report_preparation"),
                        ("FOUNDATION157_INPUTS.json", "foundation157_inputs"),
                        ("FOUNDATION157_COMPOSITION.json", "foundation157_composition"),
                        ("FOUNDATION191_INPUTS.json", "foundation191_inputs"),
                        ("FOUNDATION191_CONTRACT.json", "foundation191_contract")):
        check_file(root / name, cfg[field])
    packet = read_json(root / "SOURCE_PACKET.json")
    identity = read_json(root / "SOURCE_IDENTITY.json")
    coverage = read_json(root / "PARSER_COVERAGE.json")
    require(packet == json.loads(git_file(cfg["source_packet"]["commit"], cfg["source_packet"]["path"]))
            and packet["schema"] == "p196-terminal16-leaf4-reviewed-source-packet-v1"
            and packet["counts"] == {"modules":4,"projects":4,"endpoints":4,"canonical_paths":12,
                "required_closure":54,"required_foundations":50,"preservation_sources":195}
            and packet["comparison_base_commit"] == cfg["comparison_base_commit"]
            and packet["source_files"] == cfg["source_files"]
            and packet["registry_files"] == cfg["registry_files"]
            and packet["reports"] == cfg["reports"] and packet["projects"] == cfg["projects"]
            and packet["foundation191_source_sha256"] == cfg["expected_existing191_sha256"]
            and packet["parser_coverage"] == cfg["parser_coverage"]
            and packet["new_selected_keys"] == packet["new_object_reuse_claimed"] == [],
            "Exact fixed4 source packet or authenticated191 foundation boundary differs")
    require(len(packet["selected_packages"]) == 4
            and {p["name"] for p in packet["selected_packages"]} == set(cfg["projects"])
            and identity["source_packet"] == {k:cfg["source_packet"][k] for k in ("bytes","git_blob","sha256")}
            and identity["parser_coverage"] == cfg["parser_coverage"]
            and identity["source_files"] == cfg["source_files"]
            and identity["projects"] == cfg["projects"]
            and identity["foundation191_source_sha256"] == cfg["expected_existing191_sha256"]
            and identity["registry_files"] == cfg["registry_files"]
            and identity["reports"] == cfg["reports"]
            and identity["topological_layers"] == cfg["topological_layers"],
            "Fixed4 identity or package set differs")
    require(coverage["schema"] == "p196-terminal16-leaf4-parser-coverage-v1"
            and coverage["counts"] == {"selected":4,"projects":4,"endpoints":4,
                "all_foundation_sources":191,"required_foundations":50,
                "required_closure":54,"preservation_closure":195}
            and coverage["all191_current_source_hashes"] == cfg["expected_existing191_sha256"]
            and coverage["prior_accepted_sources_reparsed"] == 0
            and set(coverage["inherited_foundation_imports"]) == set(cfg["expected_existing191_sha256"])
            and coverage["official_parser"]["sha256"] == sha("tools/lean_source.py"),
            "Inherited parser graph provenance differs")
    changed = {}
    for line in git("diff","--name-status",cfg["comparison_base_commit"],"HEAD","--","lean").stdout.decode().splitlines():
        cells = line.split("\t")
        require(len(cells) == 2, "Unexpected renamed active Lean path")
        changed[cells[1]] = cells[0]
    require(set(changed) == set(cfg["source_files"]) | set(cfg["registry_files"])
            and set(changed.values()) == {"A"}, "Changed scope must add exactly4 sources and4 registries")
    for paths in (cfg["source_files"],cfg["registry_files"],cfg["reports"]):
        for path, pin in paths.items():
            raw = check_file(path,pin)
            require(git_file(os.environ["GITHUB_SHA"],path) == raw
                    and git_file(cfg["source_stage_commit"],path) == raw,
                    "Current source differs from the exact reviewed stage")
    for name, project in cfg["projects"].items():
        require(read_json("lean/registry.d/"+name+".json") == {name:project},
                "Selected exact registry differs")
        text = Path("reports",name+".md").read_text()
        require(len(re.findall(r"^(?:Status:|UNCOMPILED:)",text,flags=re.M)) == 1,
                "Each selected report needs exactly one truthful canonical status line")
    for module, fingerprint in cfg["preservation_import_closure_sha256"].items():
        path = module_path(module)
        require(Path(path).is_file() and not Path(path).is_symlink() and sha(path) == fingerprint
                and git_file(os.environ["GITHUB_SHA"],path) == Path(path).read_bytes(),
                "Source preservation union differs: "+module)
    selected = {module_name(p) for p in cfg["source_files"]}
    temp = Path(os.environ["RUNNER_TEMP"])
    parser_path = temp/"w20-terminal16-leaf4-parser.json"
    parser_script = root/"gate/verify_new_sources.py"
    check_file(parser_script,coverage["reviewed_official_runner"])
    result = subprocess.run(["python3",str(parser_script),"--repo-root",str(Path.cwd()),
                             "--record",str(parser_path)],check=False,timeout=120)
    require(result.returncode == 0,"Bounded official new4 source parser failed")
    parsed = read_json(parser_path)
    require(parsed["schema"] == "p196-terminal16-leaf4-official-parser-execution-v1"
            and parsed["status"] == "passed" and parsed["returncode"] == 0
            and parsed["source_commit"] == os.environ["GITHUB_SHA"]
            and parsed["script"] == coverage["reviewed_official_runner"]
            and parsed["inventory"] == coverage["original_source_inventory"]
            and parsed["inherited191_identity"] == coverage["inherited191_identity"]
            and parsed["official_parser"] == coverage["official_parser"]
            and parsed["selected_sources_parsed"] == parsed["registry_records_checked"] == 4
            and parsed["prior191_sources_reparsed"] == 0
            and parsed["inherited_import_records_reused"] == 191
            and parsed["selected_imports"] == coverage["selected_expected_imports"]
            and parsed["endpoint_check_kind"] == "registered-public-theorem-declarations"
            and parsed["inline_print_axioms_required"] is False
            and parsed["registered_endpoint_declarations"] == {
                module:[endpoint for project in cfg["projects"].values()
                        if module in project["modules"] for endpoint in project["endpoints"]]
                for module in selected}
            and parsed["selected_source_sha256"] == {module_name(p):v["sha256"] for p,v in cfg["source_files"].items()}
            and parsed["topological_layers"] == cfg["topological_layers"]
            and parsed["endpoint_count"] == 4 and parsed["required_closure_count"] == 54
            and parsed["process_virtual_memory_limit_bytes"] == 2147483648
            and parsed["command_wall_limit_seconds"] == 120
            and parsed["native_compiler_invoked"] is False
            and parsed["canonical_verifier_invoked"] is False
            and parsed["archive_acquired"] is False and parsed["archive_inner_read"] is False
            and parsed["object_key_recomputed"] is False and parsed["cache_installed"] is False
            and parsed["ledger_written"] is False and parsed["ref_mutated"] is False,
            "Actual bounded source parser receipt differs")
    imports = dict(coverage["inherited_foundation_imports"])
    imports.update(parsed["selected_imports"])
    require(imports == identity["imports"],"Current exact195 import graph differs")
    seen,todo = set(),list(selected)
    while todo:
        module = todo.pop()
        if module in seen or module == "Std":
            continue
        require(module in imports,"Missing repository import: "+module)
        seen.add(module)
        todo.extend(imports[module])
    require(seen == set(cfg["current_import_closure_sha256"]) and len(seen) == 54,
            "Current selected54 closure differs")
    preserved = {p:sha(p) for p in cfg["protected_tools"] if Path(p).is_file()}
    bound = {"schema":1,"status":"source-bindings-checked-before-build",
        "source_commit":os.environ["GITHUB_SHA"],"inputs_sha256":os.environ["INPUTS_SHA256"],
        "source_stage_commit":cfg["source_stage_commit"],"main_base":cfg["comparison_base_commit"],
        "comparison_base_kind":cfg["comparison_base_kind"],"source_files":cfg["source_files"],
        "modules":sorted(selected),"projects":cfg["projects"],
        "current_import_closure_sha256":cfg["preservation_import_closure_sha256"],
        "selected_import_closure_sha256":cfg["current_import_closure_sha256"],
        "preserved_files_sha256":preserved,"normal_main_workflow_unchanged":True,
        "unrelated_global_registry_equality_required":False,
        "new_source_parser_receipt_sha256":sha(parser_path),
        "inherited191_graph_reused_without_source_reparse":True}
    write_json(temp/"w20-downstream-input-binding.json",bound)
    print("Exactly4 new sources,4 groups and4 endpoints bound;191 foundation source hashes unchanged.")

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
    require(fixture["schema"]=="p196-terminal16-leaf4-prebuild-python-fixtures-v1"
            and fixture["status"]=="passed" and fixture["tests_run"]==18
            and fixture["failures"]==fixture["errors"]==0
            and fixture["memory_limit_bytes"]==2147483648
            and fixture["lean_or_checker_invoked"] is False
            and fixture["real_cache_installed_or_mutated"] is False
            and fixture["canonical_subprocesses_mocked"] is True,
            "Required18 prebuild fixture cases did not pass")
    for name in ("prebuild_verify.py","prebuild_monitor.py","test_prebuild_verify.py"):
        check_file(root/"gate"/name,fixture["source_files"][name])
    require(execution["schema"]=="p196-terminal16-leaf4-prebuild-fixture-execution-v1"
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
    adoption_path=temp/"w20-foundation157-fixtures.json"
    adoption=read_json(adoption_path)
    require(adoption["schema"]=="p196-foundation157-python-fixtures-v1"
            and adoption["status"]=="passed" and adoption["tests_run"]==16
            and adoption["failures"]==adoption["errors"]==adoption["returncode"]==0
            and adoption["source_commit"]==os.environ["GITHUB_SHA"]
            and adoption["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and adoption["helper_sha256"]==sha(root/"gate/foundation157.py")
            and adoption["test_source_sha256"]==sha(root/"gate/test_foundation157.py")
            and adoption["log_sha256"]==sha(temp/"w20-foundation157-fixtures.log")
            and adoption["process_virtual_memory_limit_bytes"]==2147483648
            and adoption["command_wall_limit_seconds"]==120
            and adoption["compiler_or_checker_executed"] is False
            and adoption["live_cache_or_ledger_modified"] is False,
            "Required16 bounded foundation157 adoption fixtures did not pass")
    actual_path=temp/"w20-foundation191-fixtures.json"
    actual=read_json(actual_path)
    require(actual["schema"]=="p196-foundation191-python-fixtures-v1"
            and actual["status"]=="passed" and actual["tests_run"]==16
            and actual["failures"]==actual["errors"]==actual["returncode"]==0
            and actual["source_commit"]==os.environ["GITHUB_SHA"]
            and actual["inputs_sha256"]==os.environ["INPUTS_SHA256"]
            and actual["helper_sha256"]==sha(root/"gate/foundation191.py")
            and actual["test_source_sha256"]==sha(root/"gate/test_foundation191.py")
            and actual["log_sha256"]==sha(temp/"w20-foundation191-fixtures.log")
            and actual["process_virtual_memory_limit_bytes"]==2147483648
            and actual["command_wall_limit_seconds"]==120
            and actual["original_retained_bytes_authenticated"] is True
            and actual["compiler_or_checker_executed"] is False
            and actual["live_cache_or_ledger_modified"] is False,
            "Required16 bounded foundation191 adoption fixtures did not pass")
    return {"foundation_fixture_receipt_sha256":sha(foundation_path),
            "foundation157_fixture_receipt_sha256":sha(adoption_path),
            "foundation191_fixture_receipt_sha256":sha(actual_path),
            "prebuild_fixture_receipt_sha256":sha(fixture_path),
            "prebuild_fixture_execution_sha256":sha(execution_path)}



def cache_guard():
    cfg, root = settings()
    temp = Path(os.environ["RUNNER_TEMP"])
    intake_path = temp/"w20-foundation191-intake.json"
    first = read_json(intake_path)
    require(first["schema"] == 1
            and first["status"] == "accepted34-and-authenticated-foundation191-restored"
            and first["source_commit"] == os.environ["GITHUB_SHA"]
            and first["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and first["helper_sha256"] == sha(root/"gate/foundation191.py")
            and first["foundation_input_sha256"] == sha(root/"FOUNDATION191_INPUTS.json")
            and first["base_intake_sha256"] == sha(temp/"w20-foundation157-intake.json")
            and first["full_closure_source_count"] == 191 and first["full_closure_file_count"] == 1338
            and first["installed_output_count"] == 1337 and first["full_closure_ledger_written"] is True
            and first["actual_saved_ledger_adopted"] is True
            and first["ledger_composed_in_this_adoption"] is False
            and first["ledger_entries_synthesized"] is False and first["no_ledger_keys_synthesized"] is True
            and first["original157_outputs_unchanged"] is True
            and first["original157_resources_unchanged"] is True
            and first["selected_output_writes_permitted"] == 238
            and first["original_ledger_byte_files_preserved"] is True
            and first["full191_inner_archive_opened"] is False
            and first["failed_source_costs_applied_to_other_objects"] is False
            and first["native_invocations"] == 0 and first["compiler_or_checker_executed"] is False,
            "Current exact foundation191 installation contract differs")
    fixture_pins = fixture_guard(cfg,root,temp)
    raw_ledger = Path("lean/.lake/kernel-replay-ok.json").read_bytes()
    ledger = json.loads(raw_ledger)
    ledger_pin = cfg["foundation191"]["files"]["actual-ledger.json"]
    require(len(raw_ledger) == ledger_pin["bytes"]
            and digest(raw_ledger) == ledger_pin["sha256"]
                == first["ledger_after_closure_sha256"] == first["actual_ledger_sha256"]
            and hashlib.sha1(b"blob "+str(len(raw_ledger)).encode()+b"\0"+raw_ledger).hexdigest()
                == ledger_pin["git_blob"]
            and len(ledger) == first["actual_ledger_entries"] == 6639,
            "Exact original actual6639 ledger bytes differ")
    objects = first["objects"]
    require(set(objects) == set(cfg["expected_existing191_sha256"]) and len(objects) == 191,
            "Foundation191 scope differs")
    output_files = first["foundation_output_files"]
    require(len(output_files) == 1337
            and set(output_files) == {p for m in objects for p in outputs(m)},
            "Complete191 seven-output union differs")
    for path, expected in output_files.items():
        check_file(Path("lean")/path,expected)
    ledger_entries = {m:ledger.get(m) for m in objects}
    require(ledger_entries == first["ledger_entries_for_closure"],"Foundation actual entries changed")
    peers = first["receipt_authenticated_unselected_keys"]
    require(set(peers) == set(cfg["accepted31_retained"]["unselected_without_ledger"])
            and len(peers) == 7,"Seven documented absence identities differ")
    for module, obj in objects.items():
        stem = Path("lean/.lake/build/lib/lean",*module.split("."))
        require(sha(str(stem)+".olean") == obj["olean_sha256"]
                and sha(str(stem)+".trace") == obj["trace_sha256"]
                and obj["source_sha256"] == cfg["expected_existing191_sha256"][module],
                "Actual foundation source/object bytes differ")
        if module in peers:
            require(module not in ledger and peers[module]["accepted_key"] == obj["actual_object_key"],
                    "Original documented peer absence changed")
        else:
            require(ledger.get(module) == obj["actual_object_key"],"Original foundation key changed")
    old, new = first["accepted_prior_module_keys"],first["accepted_module_keys"]
    accepted = {**old,**new}
    require(len(old) == 120 and len(new) == 34 and not set(old)&set(new)
            and len(accepted) == 154 and all(ledger.get(m) == k for m,k in accepted.items()),
            "Original120 plus actual34 accepted entries differ")
    for module in (module_name(p) for p in cfg["source_files"]):
        require(module not in ledger,"Fresh selected module already has a saved key")
        stem = module.replace(".","/")
        for prefix in (".lake/build/lib/lean/",".lake/build/ir/"):
            path = Path("lean",prefix+stem)
            require(not list(path.parent.glob(path.name+".*")),"Unbound fresh4 output already exists")
    costs = first["prior_object_resources"]
    require(set(costs) == set(objects),"Original object cost coverage differs")
    for module, row in costs.items():
        require(row["actual_object_key"] == objects[module]["actual_object_key"]
                and numeric_cost(row["known_same_object_compile_replay_seconds"]),
                "Original source/object cost identity differs")
    bound = read_json(temp/"w20-downstream-input-binding.json")
    require(bound["new_source_parser_receipt_sha256"] == sha(temp/"w20-terminal16-leaf4-parser.json"),
            "Hosted selected-source lexical receipt changed")
    bound.update(status="actual191-foundation-bound-before-fresh4",
        accepted31=cfg["accepted31"],accepted34=cfg["accepted34"],
        foundation157_inputs=cfg["foundation157_inputs"],
        foundation157_composition=cfg["foundation157_composition"],
        foundation191_inputs=cfg["foundation191_inputs"],
        foundation_intake_sha256=sha(intake_path),
        foundation157_intake_sha256=first["base_intake_sha256"],
        original143_intake_sha256=sha(temp/"w20-foundation31-intake.json"),
        authenticated_foundation_objects=objects,foundation_ledger_entries=ledger_entries,
        accepted_prior_module_keys=accepted,receipt_authenticated_unselected_keys=peers,
        prior_object_resources=costs,foundation_output_files=output_files,
        prebuild_ledger_sha256=digest(raw_ledger),prebuild_ledger_entries=len(ledger),
        no_ledger_keys_synthesized=True,ledger_modified_by_guard=False,
        actual_saved_ledger_adopted=True,ledger_composed_in_this_adoption=False,
        actual_original_ledgers=read_json(temp/"w20-foundation157-intake.json")["actual_original_ledgers"],
        **fixture_pins)
    require((temp/"w20-foundation191-prebuild-ledger.json").read_bytes() == raw_ledger,
            "Original helper-written prebuild ledger bytes differ")
    write_json(temp/"w20-downstream-cache-binding.json",bound)
    print("All191 genuine foundations and6639 original saved entries bound;4 fresh targets.")

def prebuild_report_guard(cfg, root, temp, bound, resource):
    path = temp / "w20-prebuild-verification.json"
    value = read_json(path)
    command = ["python3", "tools/verify.py", "--changed", cfg["comparison_base_commit"],
               "--report-json", str(temp / "w20-downstream-verification.json")]
    require(resource["command"] == ["python3", str(root / "gate/prebuild_verify.py")]
            and resource["canonical_command"] == command
            and resource["scope_adapter_sha256"] == sha(root / "gate/prebuild_monitor.py")
            and resource["scope_driver_sha256"] == sha(root / "gate/prebuild_verify.py")
            and resource["monitored_command_kind"] == "prebuild4-then-unchanged-canonical"
            and resource["monitor_sha256"] == resource["original_monitor_sha256"]
                == sha(root / "gate/resource_monitor.py")
            and resource["driver_returncode"] == resource["actual_canonical_returncode"] == 0
            and resource["canonical_was_started"] is True
            and resource["all_selected_modules_fresh"] is True
            and resource["foundation_intake_sha256"] == bound["foundation_intake_sha256"]
            and resource["prior_foundation_object_resources"] == bound["prior_object_resources"]
            and resource["driver_receipt_sha256"] == sha(path)
            and resource["original_monitor_file_unchanged"] is True
            and resource["original_resource_observation_and_termination_core_unchanged"] is True,
            "Continuous driver/actual canonical/resource binding differs")
    require(value["schema"] == "p196-terminal16-leaf4-prebuild-then-canonical-v1"
            and value["status"] == "CANONICAL_RETURNED_ZERO" and value["phase"] == "complete"
            and value["source_commit"] == os.environ["GITHUB_SHA"]
            and value["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and value["driver_sha256"] == sha(root / "gate/prebuild_verify.py")
            and value["canonical_verifier_sha256"] == sha("tools/verify.py")
            and value["canonical_command"] == command and value["canonical_started"] is True
            and value["canonical_returncode"] == 0 and value["errors"] == []
            and value["intake_sha256"] == bound["foundation_intake_sha256"]
            and value["prebuild_target_count"] == 4
            and value["all_selected_modules_fresh"] is True
            and value["preserved_foundation_count"] == 191 and value["preserved_unreplayed_count"] == 0
            and value["prebuild_ledger_modified"] is False
            and value["replay_keys_written_by_driver"] is False
            and value["prior_failed_costs_applied_to_new_objects"] is False
            and value["all_preserved_outputs_unchanged"] is True
            and value["canonical_selected_outputs_unchanged"] is True,
            "Prebuild/canonical stage did not satisfy the reviewed contract")
    reused = set()
    selected = set(bound["modules"])
    expected_order = [m for layer in cfg["topological_layers"] for m in layer if m not in reused]
    require([x["module"] for x in value["rows"]] == expected_order and len(value["rows"]) == 4
            and value["preserved_unreplayed_modules"] == sorted(reused)
            and value["prior_unreplayed_object_resources"] == {}
            and value["prior_foundation_object_resources"] == bound["prior_object_resources"]
            and value["ledger_before_sha256"] == value["precanonical_ledger_sha256"] == bound["prebuild_ledger_sha256"],
            "Exact4-prebuild order or191-foundation resource identity differs")
    expected_files = {"lean/" + p for m in selected for p in outputs(m)}
    require(set(value["precanonical_selected_output_files"]) == expected_files
            and len(expected_files) == 28, "Full4 pre-replay output coverage differs")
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
    require(build["selected_module_count"]==4 and build["returncode"]==0,"Build coverage differs")
    require(replay["module_count"]==replay["requested_replay_count"]==4
            and replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
            and set(replay["accepted_module_keys"])==set(bound["modules"]),
            "All4 new modules require first official replay")
    require(axioms["endpoint_entries_checked"]==4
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
    for name,field in (("w20-foundation191-intake.json","foundation_intake_sha256"),
                       ("w20-foundation157-intake.json","foundation157_intake_sha256"),
                       ("w20-foundation31-intake.json","original143_intake_sha256"),
                       ("w20-foundation157-fixtures.json","foundation157_fixture_receipt_sha256"),
                       ("w20-foundation191-fixtures.json","foundation191_fixture_receipt_sha256"),
                       ("w20-terminal16-leaf4-parser.json","new_source_parser_receipt_sha256"),
                       ("w20-foundation43-fixtures.json","foundation_fixture_receipt_sha256"),
                       ("w20-prebuild-fixtures.json","prebuild_fixture_receipt_sha256"),
                       ("w20-prebuild-fixtures-execution.json","prebuild_fixture_execution_sha256")):
        require(sha(temp/name)==bound[field],"Intake evidence changed during verification")
    api,ledger=object_api(root),read_json("lean/.lake/kernel-replay-ok.json")
    before=read_json(temp/"w20-foundation191-prebuild-ledger.json")
    require(sha(temp/"w20-foundation191-prebuild-ledger.json")==bound["prebuild_ledger_sha256"]
            and len(before)==6639 and len(ledger)==6643
            and set(ledger)-set(before)==set(bound["modules"])
            and all(ledger[m]==k for m,k in before.items()),
            "Canonical ledger must preserve the actual map and add exactly4 official keys")
    for path,pin in bound["foundation_output_files"].items():
        check_file(Path("lean")/path,pin)
    costs,deps={},{}
    for module,key in replay["accepted_module_keys"].items():
        require(ledger.get(module)==key==api["object_key"](module,receipt["toolchain"]),
                "New accepted object/trace/ledger mismatch")
        require(module in resource["module_totals_seconds"],"Missing new-module resource observation")
        current=resource["module_totals_seconds"][module]
        prior=0
        require(numeric_cost(current) and resource["known_prior_plus_current_module_seconds"][module]==current,
                "New-module compile/replay observation differs")
        costs[module]={"actual_accepted_key":key,"actual_object_key":key,
            "recognized_current_compile_replay_seconds":current,"recognized_prior_compile_seconds":prior,
            "known_same_object_compile_replay_seconds":prior+current,
            "earlier_historical_cost_unknown":False,"no_historical_cost_reset":True}
    for module,obj in bound["authenticated_foundation_objects"].items():
        require(ledger.get(module)==bound["foundation_ledger_entries"][module]
                and (module in bound["receipt_authenticated_unselected_keys"]
                     or ledger.get(module)==obj["actual_object_key"]),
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
    require(len(requested)==len(set(requested))==4,"Exact unique endpoint union differs")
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
        all154_prior_selected_keys_preserved=True,all191_foundation_objects_preserved=True,
        all4_selected_modules_fresh=True,zero_lifetime_cost_inferred=False)
    out=Path(cfg["output_report"]);out.mkdir(parents=True,exist_ok=True)
    (out/"verification.json").write_bytes(raw.read_bytes())
    (out/"resource-monitor.json").write_bytes(resource_path.read_bytes())
    (out/"prebuild-verification.json").write_bytes((temp/"w20-prebuild-verification.json").read_bytes())
    write_json(out/"source_manifest.json",{"source_commit":receipt["source_commit"],
        "base_commit":receipt["base"],"source_files":cfg["source_files"]})
    write_json(out/"cache-binding.json",bound)
    write_json(out/"cohorts.json",{"accepted31":cfg["accepted31"],
        "selected_projects":cfg["projects"],"counts":cfg["counts"],
        "terminal16_leaf4_source_packet":cfg["source_packet"],
        "accepted34":cfg["accepted34"],"foundation191_inputs":cfg["foundation191_inputs"],
        "foundation157_inputs":cfg["foundation157_inputs"],
        "foundation157_composition":cfg["foundation157_composition"],"source_only_reviews":read_json(root/"SOURCE_PACKET.json")["selected_packages"],
        "lexical_parser_coverage":cfg["parser_coverage"],
        "actual_new4_lexical_parser_receipt_sha256":bound["new_source_parser_receipt_sha256"]})
    start,end="<!-- w20-terminal16-leaf4:start -->","<!-- w20-terminal16-leaf4:end -->"
    report_prefix=out.relative_to("reports").as_posix()
    for name in cfg["projects"]:
        path=Path("reports",name+".md");text=path.read_text()
        require(len(re.findall(r"^(?:Status:|UNCOMPILED:)",text,flags=re.M))==1,
                "Report must retain one canonical status line")
        text=re.sub(r"^(?:Status:|UNCOMPILED:).*$",
            "Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.",
            text,count=1,flags=re.M)
        text=re.sub(r"^# Source-only:\s*","# ",text,count=1,flags=re.I)
        require(start not in text and end not in text,"Unexpected earlier fixed4 report block")
        block=(start+"\n\n## Changed-only canonical verification\n\nVerification: source "
            +receipt["source_commit"]+" against the original accepted34 publication "+receipt["base"]
            +" passed the unchanged verifier for4 new modules,4 groups and4 endpoints. "
            "All4 received first official replay after dependency-ordered prebuilds with complete compiler output. "
             "All191 genuine foundation objects and154 prior selected keys remained unchanged, "
            "with zero new foundation compiler/checker invocations. "
             "The original6,639-entry saved ledger was preserved and4 official keys were added. "
            "The seven documented peer ledger absences retain their original receipt-authenticated object provenance. "
            "Historical object-bound costs and unknown earlier-cost qualifications remain explicit. "
            "The exact4 source versions and their independent source reviews are retained. The unchanged lexical parser checked only the4 new sources; the authenticated191 import graph was reused without reparsing it. "
            "The new modules satisfy the unchanged6GiB/1200-second resource contract. "
            "No cap witness or P196 resolution is asserted.\n\n"
            "[Canonical receipt]("+report_prefix+"/verification.json) | "
            "[Source manifest]("+report_prefix+"/source_manifest.json) | "
            "[Object and resource binding]("+report_prefix+"/cache-binding.json)\n\n"+end+"\n")
        path.write_text(text.rstrip()+"\n\n"+block)
    print("Fixed4 accepted:4 audits;191 foundation objects and154 prior keys preserved.")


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
        subprocess.run(["git", "commit", "-m", "Record fixed4 canonical acceptance and exact191 foundation reuse"], check=True)
        subprocess.run(["git", "push", "origin", "HEAD:refs/heads/" + branch], check=True)


if __name__ == "__main__":
    commands={"bootstrap":bootstrap,"source":source_guard,"cache":cache_guard,
              "report":report,"artifact":artifact_record,"publish":publish}
    require(len(sys.argv)==2 and sys.argv[1] in commands,"Unknown gate subcommand")
    commands[sys.argv[1]]()


