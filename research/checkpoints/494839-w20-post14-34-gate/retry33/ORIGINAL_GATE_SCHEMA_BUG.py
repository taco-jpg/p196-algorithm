"""Changed-only canonical verification of light6 on authentic accepted foundations."""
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
    require(cfg["ready"] is True and cfg["schema"] == "p196-post14-34-changed-cohort-v1",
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
            (expected["modules"], expected["projects"], expected["endpoints"]) == (34, 34, 44),
            "Fixed34 scope differs")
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
    require(cfg["comparison_base_kind"] == "explicit-disjoint-accepted14-source-union",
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
    require(len(cfg["current_import_closure_sha256"]) == 91
            and cfg["required_import_closure_sha256"] == cfg["current_import_closure_sha256"]
            and len(cfg["preservation_import_closure_sha256"]) == 191
            and set(cfg["preservation_import_closure_sha256"]) == selected | set(cfg["expected_existing157_sha256"])
            and len(cfg["expected_existing157_sha256"]) == 157
            and not selected & set(cfg["expected_existing157_sha256"]),
            "Selected91 or preserved191 source closure differs")
    require(cfg["accepted31"]["whole_workflow_conclusion"] == "success"
            and cfg["accepted31"]["canonical_status"] == "passed"
            and cfg["foundation157"]["counts"]["objects"] == 157
            and cfg["foundation157"]["counts"]["composed_ledger_entries"] == 6605
            and set(cfg["foundation157"]["cohorts"]) == {"light6", "priority8"},
            "Actual accepted31 plus the disjoint accepted14 foundation composition differs")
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
                ==cfg["source_packet"]["git_blob"],"Original fixed34 packet differs")
    for ref in (cfg["comparison_base_commit"],cfg["source_stage_commit"]):
        require(git("merge-base","--is-ancestor",ref,"HEAD",check=False).returncode==0,
                "Immutable comparison/source stage is not an ancestor")
    with Path(os.environ["GITHUB_ENV"]).open("a") as stream:
        for name,value in (("FRESH_MAIN_BASE",cfg["comparison_base_commit"]),
                           ("DOWNSTREAM_REPORT",cfg["output_report"])):
            require("\n" not in value,"Invalid environment value")
            print(name+"="+value,file=stream)
    print("Actual accepted31 plus disjoint14 comparison base and fixed34 source snapshots bound.")


def baseline_guard(cfg):
    for path in cfg["protected_tools"]:
        current=Path(path).read_bytes() if Path(path).is_file() else None
        require(current==git_file(cfg["comparison_base_commit"],path),
                "Protected base file changed: "+path)
    for path,pin in cfg["expected_foundation_registry_files"].items():
        require(check_file(path,pin)==git_file(cfg["comparison_base_commit"],path),
                "An accepted foundation registration changed")
    for module,fingerprint in cfg["expected_existing157_sha256"].items():
        path=module_path(module)
        require(sha(path)==fingerprint and Path(path).read_bytes()
                ==git_file(cfg["comparison_base_commit"],path),"Foundation source changed")
    for path,pin in cfg["expected_existing31_source_files"].items():
        require(check_file(path,pin)==git_file(cfg["comparison_base_commit"],path),
                "Actual accepted31 source bytes changed")
    for name,project in cfg["expected_existing31_projects"].items():
        require(read_json("lean/registry.d/"+name+".json")=={name:project},
                "Actual accepted31 registration differs")


    h = cfg["foundation157"]
    require(git("show", "-s", "--format=%P", cfg["comparison_base_commit"]).stdout.decode().split()
            == [h["cohorts"]["priority8"]["retained"]["commit"],
                h["cohorts"]["light6"]["retained"]["commit"]],
            "Explicit accepted14 comparison-base ancestry differs")
    for path, pin in h["canonical_reports"].items():
        require(check_file(path, pin) == git_file(cfg["comparison_base_commit"], path),
                "An actual accepted14 published report changed")

def source_guard():
    cfg, root = settings()
    baseline_guard(cfg)
    for name, field in (("SOURCE_PACKET.json", "source_packet"),
                        ("SOURCE_IDENTITY.json", "source_identity"),
                        ("PARSER_COVERAGE.json", "parser_coverage"),
                        ("REPORT_PREPARATION.json", "report_preparation"),
                        ("FOUNDATION157_INPUTS.json", "foundation157_inputs"),
                        ("FOUNDATION157_COMPOSITION.json", "foundation157_composition"),
                        ("PARTIAL_RETRY_INPUTS.json", "partial_retry_inputs")):
        check_file(root / name, cfg[field])
    require(read_json(root / "PARTIAL_RETRY_INPUTS.json") == cfg["partial_retry"],
            "Exact selective33 input fragment differs")
    packet = read_json(root / "SOURCE_PACKET.json")
    identity = read_json(root / "SOURCE_IDENTITY.json")
    coverage = read_json(root / "PARSER_COVERAGE.json")
    require(packet == json.loads(git_file(cfg["source_packet"]["commit"], cfg["source_packet"]["path"])),
            "Original fixed34 source packet changed")
    earlier_path = root / "REPAIR1_MAP.json"
    earlier = json.loads(check_file(earlier_path, cfg["oldest_repair_map"]))
    require(cfg["oldest_repair_map"]["path"] == str(earlier_path)
            and git_file(os.environ["GITHUB_SHA"], earlier_path) == earlier_path.read_bytes()
            and earlier["schema"] == "p196-post14-34-one-source-repair-map-v1"
            and earlier["original_source_commit"] == "1bcc6b32e5712d811479cd63fb52418d50c7c84e"
            and earlier["source_changes_ready"] is True and earlier["proof_acceptance_inferred"] is False
            and earlier["original_prebuild_status"] == "prebuilding"
            and earlier["original_canonical_status"] == "not-invoked"
            and earlier["original_ledger_entries"] == 6605
            and len(earlier["replacements"]) == 1
            and len(earlier["reused_unreplayed_modules"]) == 6,
            "Preserved earliest one-source/six-object revision map differs")
    previous_path = root / "REPAIR5_MAP.json"
    previous = json.loads(check_file(previous_path, cfg["earlier_repair_map"]))
    require(cfg["earlier_repair_map"]["path"] == str(previous_path)
            and git_file(os.environ["GITHUB_SHA"], previous_path) == previous_path.read_bytes()
            and previous["schema"] == "p196-post14-34-five-source-repair-map-v1"
            and previous["original_source_commit"] == "4d575a8547af9ac8229f9999c1359855ca7b16c1"
            and previous["source_changes_ready"] is True and previous["proof_acceptance_inferred"] is False
            and previous["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and previous["original_canonical_status"] == "not-invoked"
            and previous["original_ledger_entries"] == 6605
            and previous["previous_repair_map"] == cfg["oldest_repair_map"]
            and len(previous["replacements"]) == 5
            and len(previous["reused_unreplayed_modules"]) == 19
            and set(earlier["reused_unreplayed_modules"]) < set(previous["reused_unreplayed_modules"]),
            "Preserved five-source/nineteen-reuse map differs")
    historical_path = root / "REPAIR2_MAP.json"
    historical = json.loads(check_file(historical_path, cfg["previous_repair_map"]))
    require(cfg["previous_repair_map"]["path"] == str(historical_path)
            and git_file(os.environ["GITHUB_SHA"], historical_path) == historical_path.read_bytes()
            and historical["schema"] == "p196-post14-34-two-source-historical-map-v1"
            and historical["original_source_commit"] == "7fe18e844f532f5917da686b2b1002b6ef3e1a58"
            and historical["source_changes_ready"] is True and historical["proof_acceptance_inferred"] is False
            and historical["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and historical["original_canonical_status"] == "not-invoked"
            and historical["original_ledger_entries"] == 6605
            and historical["previous_repair_map"] == cfg["earlier_repair_map"]
            and len(historical["replacements"]) == 2
            and len(historical["reused_unreplayed_modules"]) == 31
            and set(previous["reused_unreplayed_modules"]) < set(historical["reused_unreplayed_modules"]),
            "Preserved two-source/thirty-one-reuse map differs")
    repair_path = root / "REPAIR1_UPSTREAM_MAP.json"
    repair = json.loads(check_file(repair_path, cfg["repair_map"]))
    require(cfg["repair_map"]["path"] == str(repair_path)
            and git_file(os.environ["GITHUB_SHA"], repair_path) == repair_path.read_bytes()
            and repair["schema"] == "p196-post14-34-one-upstream-source-repair-map-v1"
            and repair["original_source_commit"] == "576eb99ee028459eeb21fe38e5268fd9391ec326"
            and repair["source_changes_ready"] is True and repair["proof_acceptance_inferred"] is False
            and repair["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and repair["original_canonical_status"] == "not-invoked"
            and repair["original_ledger_entries"] == 6605
            and repair["previous_repair_map"] == cfg["previous_repair_map"]
            and len(repair["replacements"]) == 1
            and len(repair["reused_unreplayed_modules"]) == 33
            and set(repair["reused_unreplayed_modules"]) == set(cfg["partial_retry"]["reuse_modules"])
            and set(historical["reused_unreplayed_modules"]) < set(repair["reused_unreplayed_modules"]),
            "Authoritative one-source/thirty-three-reuse map differs")
    prospective_sources = dict(packet["source_files"])
    prospective_reports = dict(packet["reports"])
    require(identity["source_files"] == packet["source_files"], "Original fixed34 identity changed")
    for revision, preservation_field in (
            (earlier, "public_statements_public_proof_bodies_imports_options_unchanged"),
            (previous, "public_statements_imports_options_unchanged"),
            (historical, "public_statements_imports_options_unchanged"),
            (repair, "public_statements_imports_options_unchanged")):
        for row in revision["replacements"]:
            require(row["module"] == module_name(row["path"])
                    and row["path"] in prospective_sources
                    and prospective_sources[row["path"]] == row["original"]
                    and row["module"] not in revision["reused_unreplayed_modules"]
                    and row[preservation_field] is True,
                    "Sequential repair changes an unreviewed source or an object reused in that attempt")
            report_change = row["canonical_report"]
            require(prospective_reports[report_change["path"]] == report_change["original"],
                    "Sequential canonical report binding differs")
            prospective_sources[row["path"]] = row["successor"]
            prospective_reports[report_change["path"]] = report_change["successor"]
    packet = dict(packet, source_files=prospective_sources, reports=prospective_reports)
    identity = dict(identity, source_files=prospective_sources)
    require(packet["schema"] == "p196-post14-34-reviewed-source-packet-v1"
            and packet["counts"] == {"modules":34,"projects":34,"endpoints":44,"canonical_paths":102,
                "required_closure":91,"required_foundations":57,"preservation_sources":191}
            and packet["comparison_base_commit"] == cfg["comparison_base_commit"]
            and packet["source_files"] == cfg["source_files"]
            and packet["registry_files"] == cfg["registry_files"]
            and packet["reports"] == cfg["reports"] and packet["projects"] == cfg["projects"]
            and packet["accepted157_source_sha256"] == cfg["expected_existing157_sha256"]
            and packet["parser_coverage"] == cfg["parser_coverage"]
            and packet["new_selected_keys"] == packet["new_object_reuse_claimed"] == [],
            "Exact fixed34 source packet or authentic157 foundation boundary differs")
    require(len(packet["selected_packages"]) == 34
            and {p["module"] for p in packet["selected_packages"]}
                == {module_name(p) for p in cfg["source_files"]}
            and identity["source_packet"] == {k:cfg["source_packet"][k] for k in ("bytes","git_blob","sha256")}
            and identity["parser_coverage"] == cfg["parser_coverage"]
            and identity["source_files"] == cfg["source_files"]
            and identity["projects"] == cfg["projects"]
            and identity["authenticated157_source_sha256"] == cfg["expected_existing157_sha256"],
            "Fixed34 identity or package set differs")
    require(coverage["schema"] == "p196-post14-34-parser-coverage-v1"
            and coverage["counts"] == {"selected":34,"projects":34,"endpoints":44,
                "all_authenticated_foundations":157,"required_foundations":57,
                "required_closure":91,"preservation_closure":191}
            and coverage["all157_current_source_hashes"] == cfg["expected_existing157_sha256"]
            and coverage["prior_accepted_sources_reparsed"] == 0
            and set(coverage["inherited_foundation_imports"]) == set(cfg["expected_existing157_sha256"])
            and coverage["official_parser"]["sha256"] == sha("tools/lean_source.py"),
            "Inherited parser graph provenance differs")
    changed = {}
    for line in git("diff","--name-status",cfg["comparison_base_commit"],"HEAD","--","lean").stdout.decode().splitlines():
        cells = line.split("\t")
        require(len(cells) == 2, "Unexpected renamed active Lean path")
        changed[cells[1]] = cells[0]
    require(set(changed) == set(cfg["source_files"]) | set(cfg["registry_files"])
            and set(changed.values()) == {"A"}, "Changed scope must add exactly34 sources and34 registries")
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
    spec = importlib.util.spec_from_file_location("p196_post14_lean_source","tools/lean_source.py")
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    selected = {module_name(p) for p in cfg["source_files"]}
    imports = dict(coverage["inherited_foundation_imports"])
    observed_endpoints = {}
    for module in sorted(selected):
        text = Path(module_path(module)).read_text()
        imports[module] = parser.imports(text)
        require(imports[module] == coverage["selected_expected_imports"][module],
                "Actual official-parser selected imports differ: "+module)
        clean = parser.strip(text)
        require(not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean)),
                "Selected lexical proof-policy violation")
        namespace = module.removeprefix("P196.")
        require(re.search(r"^namespace[ \t]+"+re.escape(namespace)+r"[ \t]*$",clean,re.M),
                "Selected endpoint namespace differs")
        printed = re.findall(r"^[ \t]*#print[ \t]+axioms[ \t]+([A-Za-z0-9_.']+)[ \t]*$",clean,re.M)
        names = [x if "." in x else namespace+"."+x for x in printed]
        expected = [e for project in cfg["projects"].values()
                    if module in project["modules"] for e in project["endpoints"]]
        require(len(names) == len(set(names)) and set(names) == set(expected),
                "Selected explicit endpoint audit commands differ")
        observed_endpoints[module] = names
    seen, todo = set(), list(selected)
    while todo:
        module = todo.pop()
        if module in seen or module == "Std":
            continue
        require(module in imports, "Missing local import: "+module)
        seen.add(module)
        todo.extend(imports[module])
    require(seen == set(cfg["current_import_closure_sha256"])
            and sum(map(len, observed_endpoints.values())) == 44,
            "Actual selected91 closure or44 endpoint union differs")
    parser_result = {"schema":"p196-post14-34-actual-lexical-source-check-v1","status":"passed",
        "source_commit":os.environ["GITHUB_SHA"],"inputs_sha256":os.environ["INPUTS_SHA256"],
        "official_parser_sha256":sha("tools/lean_source.py"),"official_functions":["imports","strip"],
        "selected_sources_parsed":34,"prior_foundation_sources_reparsed":0,
        "selected_imports":{m:imports[m] for m in sorted(selected)},
        "registered_print_axioms":observed_endpoints,"endpoint_count":44,
        "required_closure_count":91,"preservation_source_hashes_checked":191,
        "compiler_or_checker_executed":False,"native_acceptance_claimed":False}
    temp = Path(os.environ["RUNNER_TEMP"])
    parser_path = temp/"w20-post14-34-parser.json"
    write_json(parser_path,parser_result)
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
        "inherited157_graph_reused_without_source_reparse":True}
    write_json(temp/"w20-downstream-input-binding.json",bound)
    print("Exactly34 selected sources,34 groups and44 endpoints bound; one reviewed repair and thirty-three unchanged unreplayed objects;157 foundation hashes unchanged.")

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
    require(fixture["schema"]=="p196-post14-34-prebuild-python-fixtures-v1"
            and fixture["status"]=="passed" and fixture["tests_run"]==18
            and fixture["failures"]==fixture["errors"]==0
            and fixture["memory_limit_bytes"]==2147483648
            and fixture["lean_or_checker_invoked"] is False
            and fixture["real_cache_installed_or_mutated"] is False
            and fixture["canonical_subprocesses_mocked"] is True,
            "Required18 prebuild fixture cases did not pass")
    for name in ("prebuild_verify.py","prebuild_monitor.py","test_prebuild_verify.py"):
        check_file(root/"gate"/name,fixture["source_files"][name])
    require(execution["schema"]=="p196-post14-34-prebuild-fixture-execution-v1"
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
    partial_path = temp/"w20-partial-retry-fixtures.json"
    partial_execution_path = temp/"w20-partial-retry-fixture-execution.json"
    partial, partial_execution = read_json(partial_path), read_json(partial_execution_path)
    require(partial["schema"] == "p196-post14-34-thirtythree-unreplayed-python-fixtures-v1"
            and partial["status"] == "passed" and partial["tests_run"] == 16
            and partial["failures"] == partial["errors"] == partial["returncode"] == 0
            and partial["source_commit"] == os.environ["GITHUB_SHA"]
            and partial["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and partial["helper_sha256"] == sha(root/"gate/partial_retry.py")
            and partial["test_source_sha256"] == sha(root/"gate/test_partial_retry.py")
            and partial["log_sha256"] == sha(temp/"w20-partial-retry-fixtures.log")
            and partial["process_virtual_memory_limit_bytes"] == 2147483648
            and partial["command_wall_limit_seconds"] == 120
            and partial["original_retained_bytes_authenticated"] is True
            and partial["compiler_or_checker_executed"] is False
            and partial["live_cache_or_ledger_modified"] is False,
            "Required16 bounded retained-thirty-three-object fixtures did not pass")
    require(partial_execution["schema"] == "p196-post14-34-partial-fixture-execution-v1"
            and partial_execution["status"] == "passed" and partial_execution["returncode"] == 0
            and partial_execution["timed_out"] is False
            and partial_execution["source_commit"] == os.environ["GITHUB_SHA"]
            and partial_execution["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and partial_execution["test_source_sha256"] == sha(root/"gate/test_partial_retry.py")
            and partial_execution["receipt_sha256"] == sha(partial_path)
            and partial_execution["log_sha256"] == sha(temp/"w20-partial-retry-fixtures.log")
            and partial_execution["process_virtual_memory_limit_bytes"] == 2147483648
            and partial_execution["command_wall_limit_seconds"] == 120,
            "Exact hosted selective-object fixture execution differs")
    return {"partial_fixture_receipt_sha256":sha(partial_path),
            "partial_fixture_execution_sha256":sha(partial_execution_path),
            "foundation_fixture_receipt_sha256":sha(foundation_path),
            "foundation157_fixture_receipt_sha256":sha(adoption_path),
            "prebuild_fixture_receipt_sha256":sha(fixture_path),
            "prebuild_fixture_execution_sha256":sha(execution_path)}



def bind_partial_retry(cfg, root, temp, foundation_intake_path, raw_ledger):
    intake_path = temp/"w20-partial-retry-intake.json"
    value = read_json(intake_path)
    pins = cfg["partial_retry"]
    reused = set(pins["reuse_modules"])
    prior_reused = set(pins["prior_reuse_modules"])
    new_reused = set(pins["new_reuse_modules"])
    earliest_reused = set(pins["earlier_reuse_modules"])
    middle_reused = set(pins["middle_reuse_modules"])
    recent_reused = set(pins["recent_reuse_modules"])
    selected = {module_name(p) for p in cfg["source_files"]}
    require(len(reused) == 33 and reused < selected
            and len(prior_reused) == 31 and len(new_reused) == 2
            and len(earliest_reused) == 6 and len(middle_reused) == 13
            and len(recent_reused) == 12
            and earliest_reused.isdisjoint(middle_reused)
            and (earliest_reused | middle_reused).isdisjoint(recent_reused)
            and prior_reused == earliest_reused | middle_reused | recent_reused
            and not prior_reused & new_reused and reused == prior_reused | new_reused
            and value["schema"] == "p196-post14-34-thirtythree-unreplayed-intake-v1"
            and value["status"] == "UNACCEPTED_THIRTYTHREE_OBJECTS_RESTORED"
            and value["source_commit"] == os.environ["GITHUB_SHA"]
            and value["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and value["helper_sha256"] == sha(root/"gate/partial_retry.py")
            and value["original_source_commit"] == pins["source_commit"]
                == "576eb99ee028459eeb21fe38e5268fd9391ec326"
            and value["original_run_id"] == pins["run_id"] == 51787931614
            and value["original_job_id"] == pins["job_id"] == 160102310899
            and value["original_canonical_status"] == "not-invoked"
            and value["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and value["restored_module_count"] == 33
            and value["installed_output_count"] == value["restored_output_count"] == 231
            and value["retention_commit"] == pins["retention_commit"]
            and value["prior_retention"] == pins["prior_retention"]
            and value["earlier_retention"] == pins["earlier_retention"]
            and value["earliest_retention"] == pins["earliest_retention"]
            and value["repair_map"] == cfg["repair_map"]
            and value["original_authentication"] == pins["records"]["AUTHENTICATION.json"],
            "Exact retained-thirty-three-object intake differs")
    require(value["ledger_before_sha256"] == value["ledger_after_sha256"] == digest(raw_ledger)
            and value["ledger_entries"] == 6605
            and value["foundation_intake_sha256"] == sha(foundation_intake_path)
            and value["all_foundation_outputs_unchanged"] is True
            and value["archived_ledger_installed"] is False
            and value["acceptance_inferred"] is False and value["ledger_modified"] is False
            and value["new_replay_entries"] == 0 and value["compiler_or_checker_executed"] is False
            and value["original_zip_read"] is False and value["original_inner_archive_read"] is False
            and value["original_completed_failure_receipt_preserved"] is True
            and value["prior_interrupted_receipt_preserved"] is True
            and value["prior_successful_object_count"] == 31
            and value["current_successful_object_count"] == 2
            and value["recent_successful_object_count"] == 12
            and value["earliest_successful_object_count"] == 6
            and value["middle_successful_object_count"] == 13
            and value["existing_original_import_graph_reused"] is True
            and value["new_parser_execution"] is False,
            "Selective restore changed the ledger/foundation/native boundary")
    original_resource = json.loads(check_file(temp/"w20-partial-retry-prior-resource.json",
        pins["raw_pins"]["evidence/w20-resource-monitor.json"]))
    original_prebuild = json.loads(check_file(temp/"w20-partial-retry-prior-prebuild.json",
        pins["raw_pins"]["evidence/w20-prebuild-verification.json"]))
    earlier_resource = json.loads(check_file(temp/"w20-partial-retry-earlier-resource.json",
        pins["raw_pins"]["evidence/w20-partial-retry-prior-resource.json"]))
    earlier_prebuild = json.loads(check_file(temp/"w20-partial-retry-earlier-prebuild.json",
        pins["raw_pins"]["evidence/w20-partial-retry-prior-prebuild.json"]))
    oldest_resource = json.loads(check_file(temp/"w20-partial-retry-oldest-resource.json",
        pins["raw_pins"]["evidence/w20-partial-retry-earlier-resource.json"]))
    oldest_prebuild = json.loads(check_file(temp/"w20-partial-retry-oldest-prebuild.json",
        pins["raw_pins"]["evidence/w20-partial-retry-earlier-prebuild.json"]))
    earliest_resource = json.loads(check_file(temp/"w20-partial-retry-earliest-resource.json",
        pins["raw_pins"]["evidence/w20-partial-retry-oldest-resource.json"]))
    earliest_prebuild = json.loads(check_file(temp/"w20-partial-retry-earliest-prebuild.json",
        pins["raw_pins"]["evidence/w20-partial-retry-oldest-prebuild.json"]))
    history = json.loads(check_file(temp/"w20-partial-retry-failed-source-history.json",
        pins["records"]["FAILED_SOURCE_HISTORY.json"]))
    earlier_history = json.loads(check_file(temp/"w20-partial-retry-earlier-failed-source-history.json",
        pins["records"]["prior188/FAILED_SOURCE_HISTORY.json"]))
    oldest_history = json.loads(check_file(temp/"w20-partial-retry-oldest-failed-source-history.json",
        pins["raw_pins"]["evidence/w20-partial-retry-earlier-failed-source-history.json"]))
    earliest_history = json.loads(check_file(temp/"w20-partial-retry-earliest-failed-source-history.json",
        pins["raw_pins"]["evidence/w20-partial-retry-oldest-failed-source-history.json"]))
    require(original_resource["source_commit"] == original_prebuild["source_commit"] == pins["source_commit"]
            and original_prebuild["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and original_prebuild["phase"] == "complete" and original_prebuild["errors"] == []
            and original_prebuild["canonical_started"] is False
            and original_resource["canonical_was_started"] is False
            and history == pins["failed_source_cost_history"] == value["failed_source_cost_history"]
            and history["current_source_commit"] == pins["source_commit"]
            and len(history["current_failures"]) == 1
            and history["budget_reset"] is False and history["acceptance_inferred"] is False
            and history["failed_costs_applied_to_successful_objects"] is False,
            "Original completed retry failure history changed")
    for module, failed in history["current_failures"].items():
        require(failed["module"] == module
                and failed["observed_compile_seconds"] == original_resource["module_totals_seconds"][module]
                and failed["budget_reset"] is False and failed["acceptance_inferred"] is False
                and failed["failed_module_object_adopted"] is False,
                "Actual current failed-source cost changed")
    require(earlier_resource["source_commit"] == earlier_prebuild["source_commit"]
                == "7fe18e844f532f5917da686b2b1002b6ef3e1a58"
            and earlier_prebuild["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and earlier_prebuild["phase"] == "complete" and earlier_prebuild["errors"] == []
            and earlier_prebuild["canonical_started"] is False
            and earlier_resource["canonical_was_started"] is False
            and earlier_history == pins["prior_failed_source_cost_history"]
                == value["prior_failed_source_cost_history"]
            and earlier_history["current_source_commit"] == earlier_resource["source_commit"]
            and len(earlier_history["current_failures"]) == 2
            and earlier_history["budget_reset"] is False and earlier_history["acceptance_inferred"] is False
            and earlier_history["failed_costs_applied_to_successful_objects"] is False,
            "Earlier completed failure history changed")
    for module, failed in earlier_history["current_failures"].items():
        require(failed["module"] == module
                and failed["observed_compile_seconds"] == earlier_resource["module_totals_seconds"][module]
                and failed["budget_reset"] is False and failed["acceptance_inferred"] is False
                and failed["failed_module_object_adopted"] is False,
                "Actual earlier failed-source cost changed")
    require(oldest_resource["source_commit"] == oldest_prebuild["source_commit"]
                == "4d575a8547af9ac8229f9999c1359855ca7b16c1"
            and oldest_prebuild["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and oldest_prebuild["phase"] == "complete" and oldest_prebuild["errors"] == []
            and oldest_prebuild["canonical_started"] is False
            and oldest_resource["canonical_was_started"] is False
            and oldest_history == pins["earlier_failed_source_cost_history"]
                == value["earlier_failed_source_cost_history"]
            and oldest_history["current_source_commit"] == oldest_resource["source_commit"]
            and len(oldest_history["current_failures"]) == 5
            and oldest_history["budget_reset"] is False and oldest_history["acceptance_inferred"] is False
            and oldest_history["failed_costs_applied_to_successful_objects"] is False,
            "Older completed failure history changed")
    for module, failed in oldest_history["current_failures"].items():
        require(failed["module"] == module
                and failed["observed_compile_seconds"] == oldest_resource["module_totals_seconds"][module]
                and failed["budget_reset"] is False and failed["acceptance_inferred"] is False
                and failed["failed_module_object_adopted"] is False,
                "Actual older failed-source cost changed")
    require(earliest_resource["source_commit"] == earliest_prebuild["source_commit"]
                == "1bcc6b32e5712d811479cd63fb52418d50c7c84e"
            and earliest_prebuild["status"] == "prebuilding" and earliest_prebuild["errors"] == []
            and earliest_prebuild["canonical_started"] is False
            and earliest_resource["canonical_was_started"] is False
            and earliest_history == pins["earliest_failed_source_cost_history"]
                == value["earliest_failed_source_cost_history"]
            and earliest_history["raw_active_target"] == earliest_prebuild["active_target"]
            and earliest_history["observed_compile_seconds"]
                == earliest_resource["module_totals_seconds"][earliest_history["module"]] == 1200.234251417
            and earliest_history["budget_reset"] is False and earliest_history["acceptance_inferred"] is False,
            "Earliest interrupted timeout history changed")
    objects, costs = value["objects"], value["prior_object_resources"]
    require(objects == pins["objects"] and costs == pins["prior_object_resources"]
            and set(objects) == set(costs) == reused,
            "Actual thirty-three object identities or original cost rows differ")
    expected_files = {"lean/" + name: p for name, p in pins["output_files"].items()}
    require(value["output_files"] == expected_files and len(expected_files) == 231
            and set(expected_files) == {"lean/" + p for m in reused for p in outputs(m)},
            "Selective231-output identity differs")
    for output_path, output_pin in expected_files.items():
        check_file(output_path, output_pin)
    api, toolchain = object_api(root), Path("lean/lean-toolchain").read_text().strip()
    for module, obj in objects.items():
        row = costs[module]
        if module in earliest_reused:
            origin, origin_run, origin_job = earliest_resource, 51757534685, 160004742143
        elif module in middle_reused:
            origin, origin_run, origin_job = oldest_resource, 51769738906, 160043974554
        elif module in recent_reused:
            origin, origin_run, origin_job = earlier_resource, 51777016586, 160067409596
        else:
            origin, origin_run, origin_job = original_resource, 51787931614, 160102310899
        stem = Path("lean/.lake/build/lib/lean", *module.split("."))
        require(api["object_key"](module, toolchain) == obj["actual_object_key"]
                and sha(str(stem)+".olean") == obj["olean_sha256"]
                and sha(str(stem)+".trace") == obj["trace_sha256"]
                and obj["source_sha256"] == cfg["source_files"][module_path(module)]["sha256"]
                and row["actual_object_key"] == obj["actual_object_key"]
                and numeric_cost(row["compile_replay_seconds"])
                and row["compile_replay_seconds"] == row["known_same_object_compile_replay_seconds"]
                    == origin["module_totals_seconds"][module]
                and row["original_source_commit"] == origin["source_commit"]
                and row["original_run_id"] == origin_run and row["original_job_id"] == origin_job
                and row["official_replay_performed"] is False and row["accepted"] is False,
                "Unchanged reused object or its original6+13+12+2 cost origin differs")
    return dict(partial_retry_intake_sha256=sha(intake_path),
        unreplayed_reused_objects=objects, prior_unreplayed_object_resources=costs,
        unreplayed_output_files=expected_files,
        prior_failed_source_cost_history=value["failed_source_cost_history"],
        earlier_failed_source_cost_history=value["prior_failed_source_cost_history"],
        oldest_failed_source_cost_history=value["earlier_failed_source_cost_history"],
        earliest_failed_source_cost_history=value["earliest_failed_source_cost_history"],
        prior_resource_sha256=sha(temp/"w20-partial-retry-prior-resource.json"),
        prior_prebuild_sha256=sha(temp/"w20-partial-retry-prior-prebuild.json"),
        failed_source_history_sha256=sha(temp/"w20-partial-retry-failed-source-history.json"),
        earlier_resource_sha256=sha(temp/"w20-partial-retry-earlier-resource.json"),
        earlier_prebuild_sha256=sha(temp/"w20-partial-retry-earlier-prebuild.json"),
        earlier_failed_source_history_sha256=sha(temp/"w20-partial-retry-earlier-failed-source-history.json"),
        oldest_resource_sha256=sha(temp/"w20-partial-retry-oldest-resource.json"),
        oldest_prebuild_sha256=sha(temp/"w20-partial-retry-oldest-prebuild.json"),
        oldest_failed_source_history_sha256=sha(temp/"w20-partial-retry-oldest-failed-source-history.json"),
        earliest_resource_sha256=sha(temp/"w20-partial-retry-earliest-resource.json"),
        earliest_prebuild_sha256=sha(temp/"w20-partial-retry-earliest-prebuild.json"),
        earliest_failed_source_history_sha256=sha(temp/"w20-partial-retry-earliest-failed-source-history.json"))

def cache_guard():
    cfg, root = settings()
    temp = Path(os.environ["RUNNER_TEMP"])
    intake_path = temp/"w20-foundation157-intake.json"
    first = read_json(intake_path)
    require(first["schema"] == 1
            and first["status"] == "accepted14-and-authenticated-foundation157-restored"
            and first["source_commit"] == os.environ["GITHUB_SHA"]
            and first["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and first["helper_sha256"] == sha(root/"gate/foundation157.py")
            and first["foundation_input_sha256"] == sha(root/"FOUNDATION157_INPUTS.json")
            and first["base_intake_sha256"] == sha(temp/"w20-foundation31-intake.json")
            and first["full_closure_source_count"] == 157 and first["full_closure_file_count"] == 1100
            and first["installed_output_count"] == 1099 and first["full_closure_ledger_written"] is True
            and first["ledger_composed_from_exact_authenticated_original_entries"] is True
            and first["ledger_entries_synthesized"] is False and first["no_ledger_keys_synthesized"] is True
            and first["original143_outputs_unchanged"] is True
            and first["original143_resources_unchanged"] is True
            and first["first_six_selected_outputs_unchanged_during_eight_adoption"] is True
            and first["native_invocations"] == 0 and first["compiler_or_checker_executed"] is False,
            "Current exact foundation157 installation contract differs")
    fixture_pins = fixture_guard(cfg,root,temp)
    raw_ledger = Path("lean/.lake/kernel-replay-ok.json").read_bytes()
    ledger = json.loads(raw_ledger)
    composed_pin = cfg["foundation157"]["union_files"]["COMPOSED_LEDGER.json"]
    require(raw_ledger == check_file(root/composed_pin["path"],composed_pin)
            and digest(raw_ledger) == first["ledger_after_closure_sha256"]
                == first["composed_actual_ledger_sha256"]
            and len(ledger) == first["composed_actual_ledger_entries"] == 6605,
            "Exact actual-ledger composition differs")
    objects = first["objects"]
    require(set(objects) == set(cfg["expected_existing157_sha256"]) and len(objects) == 157,
            "Foundation157 scope differs")
    api, toolchain = object_api(root),Path("lean/lean-toolchain").read_text().strip()
    output_files = first["foundation_output_files"]
    require(len(output_files) == 1099
            and set(output_files) == {p for m in objects for p in outputs(m)},
            "Complete157 seven-output union differs")
    for path, pin in output_files.items():
        check_file(Path("lean")/path,pin)
    ledger_entries = {m:ledger.get(m) for m in objects}
    require(ledger_entries == first["ledger_entries_for_closure"],"Foundation actual entries changed")
    peers = first["receipt_authenticated_unselected_keys"]
    require(set(peers) == set(cfg["accepted31_retained"]["unselected_without_ledger"])
            and len(peers) == 7,"Seven documented absence identities differ")
    for module, obj in objects.items():
        stem = Path("lean/.lake/build/lib/lean",*module.split("."))
        require(api["object_key"](module,toolchain) == obj["actual_object_key"]
                and sha(str(stem)+".olean") == obj["olean_sha256"]
                and sha(str(stem)+".trace") == obj["trace_sha256"]
                and obj["source_sha256"] == cfg["expected_existing157_sha256"][module],
                "Actual foundation source/object differs")
        if module in peers:
            require(module not in ledger and peers[module]["accepted_key"] == obj["actual_object_key"],
                    "Original documented peer absence changed")
        else:
            require(ledger.get(module) == obj["actual_object_key"],"Original foundation key changed")
    old, new = first["accepted_prior_module_keys"],first["accepted_module_keys"]
    accepted = {**old,**new}
    require(len(old) == 106 and len(new) == 14 and not set(old)&set(new)
            and len(accepted) == 120 and all(ledger.get(m) == k for m,k in accepted.items()),
            "Original106 plus disjoint14 actual accepted entries differ")
    partial = bind_partial_retry(cfg, root, temp, intake_path, raw_ledger)
    reused = set(partial["unreplayed_reused_objects"])
    for module in (module_name(p) for p in cfg["source_files"]):
        require(module not in ledger,"Selected unreplayed module already has a saved key")
        if module in reused:
            continue
        stem = module.replace(".","/")
        for prefix in (".lake/build/lib/lean/",".lake/build/ir/"):
            path = Path("lean",prefix+stem)
            require(not list(path.parent.glob(path.name+".*")),"Unbound fresh34 output already exists")
    costs = first["prior_object_resources"]
    require(set(costs) == set(objects),"Original object cost coverage differs")
    for module, row in costs.items():
        require(row["actual_object_key"] == objects[module]["actual_object_key"]
                and numeric_cost(row["known_same_object_compile_replay_seconds"]),
                "Original source/object cost identity differs")
    bound = read_json(temp/"w20-downstream-input-binding.json")
    require(bound["new_source_parser_receipt_sha256"] == sha(temp/"w20-post14-34-parser.json"),
            "Hosted selected-source lexical receipt changed")
    bound.update(status="actual157-foundation-and-thirtythree-unreplayed-bound-before1",
        accepted31=cfg["accepted31"],foundation157_inputs=cfg["foundation157_inputs"],
        foundation157_composition=cfg["foundation157_composition"],
        foundation_intake_sha256=sha(intake_path),
        original143_intake_sha256=first["base_intake_sha256"],
        authenticated_foundation_objects=objects,foundation_ledger_entries=ledger_entries,
        accepted_prior_module_keys=accepted,receipt_authenticated_unselected_keys=peers,
        prior_object_resources=costs,foundation_output_files=output_files,
        prebuild_ledger_sha256=digest(raw_ledger),prebuild_ledger_entries=len(ledger),
        no_ledger_keys_synthesized=True,ledger_modified_by_guard=False,
        ledger_composed_from_exact_authenticated_original_entries=True,
        actual_original_ledgers=first["actual_original_ledgers"],**partial,**fixture_pins)
    (temp/"w20-foundation157-prebuild-ledger.json").write_bytes(raw_ledger)
    write_json(temp/"w20-downstream-cache-binding.json",bound)
    print("All157 genuine foundations plus thirty-three unreplayed objects bound;1 prebuild target;6605 saved entries unchanged.")

def prebuild_report_guard(cfg, root, temp, bound, resource):
    path = temp / "w20-prebuild-verification.json"
    value = read_json(path)
    command = ["python3", "tools/verify.py", "--changed", cfg["comparison_base_commit"],
               "--report-json", str(temp / "w20-downstream-verification.json")]
    require(resource["command"] == ["python3", str(root / "gate/prebuild_verify.py")]
            and resource["canonical_command"] == command
            and resource["scope_adapter_sha256"] == sha(root / "gate/prebuild_monitor.py")
            and resource["scope_driver_sha256"] == sha(root / "gate/prebuild_verify.py")
            and resource["monitored_command_kind"] == "prebuild1-reuse33-then-unchanged-canonical"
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
    require(value["schema"] == "p196-post14-34-prebuild-then-canonical-v1"
            and value["status"] == "CANONICAL_RETURNED_ZERO" and value["phase"] == "complete"
            and value["source_commit"] == os.environ["GITHUB_SHA"]
            and value["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and value["driver_sha256"] == sha(root / "gate/prebuild_verify.py")
            and value["canonical_verifier_sha256"] == sha("tools/verify.py")
            and value["canonical_command"] == command and value["canonical_started"] is True
            and value["canonical_returncode"] == 0 and value["errors"] == []
            and value["intake_sha256"] == bound["foundation_intake_sha256"]
            and value["prebuild_target_count"] == 1
            and value["partial_retry_intake_sha256"] == bound["partial_retry_intake_sha256"]
            and value["all_selected_modules_fresh"] is False
            and value["preserved_foundation_count"] == 157 and value["preserved_unreplayed_count"] == 33
            and value["prebuild_ledger_modified"] is False
            and value["replay_keys_written_by_driver"] is False
            and value["prior_failed_costs_applied_to_new_objects"] is False
            and value["all_preserved_outputs_unchanged"] is True
            and value["canonical_selected_outputs_unchanged"] is True,
            "Prebuild/canonical stage did not satisfy the reviewed contract")
    reused = set(bound["unreplayed_reused_objects"])
    require(len(reused) == 33, "Exact reused-object scope differs")
    selected = set(bound["modules"])
    expected_order = [m for layer in cfg["topological_layers"] for m in layer if m not in reused]
    require([x["module"] for x in value["rows"]] == expected_order and len(value["rows"]) == 1
            and value["preserved_unreplayed_modules"] == sorted(reused)
            and value["prior_unreplayed_object_resources"] == bound["prior_unreplayed_object_resources"]
            and value["prior_foundation_object_resources"] == bound["prior_object_resources"]
            and value["ledger_before_sha256"] == value["precanonical_ledger_sha256"] == bound["prebuild_ledger_sha256"],
            "Exact1-prebuild order or157+33 preserved resource identity differs")
    expected_files = {"lean/" + p for m in selected for p in outputs(m)}
    require(set(value["precanonical_selected_output_files"]) == expected_files
            and len(expected_files) == 238, "Full34 pre-replay output coverage differs")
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
    require(build["selected_module_count"]==34 and build["returncode"]==0,"Build coverage differs")
    require(replay["module_count"]==replay["requested_replay_count"]==34
            and replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
            and set(replay["accepted_module_keys"])==set(bound["modules"]),
            "All34 new modules require first official replay")
    require(axioms["endpoint_entries_checked"]==44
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
    for name,field in (("w20-foundation157-intake.json","foundation_intake_sha256"),
                       ("w20-foundation31-intake.json","original143_intake_sha256"),
                       ("w20-foundation157-fixtures.json","foundation157_fixture_receipt_sha256"),
                       ("w20-post14-34-parser.json","new_source_parser_receipt_sha256"),
                       ("w20-foundation43-fixtures.json","foundation_fixture_receipt_sha256"),
                       ("w20-prebuild-fixtures.json","prebuild_fixture_receipt_sha256"),
                       ("w20-prebuild-fixtures-execution.json","prebuild_fixture_execution_sha256"),
                       ("w20-partial-retry-intake.json","partial_retry_intake_sha256"),
                       ("w20-partial-retry-fixtures.json","partial_fixture_receipt_sha256"),
                       ("w20-partial-retry-fixture-execution.json","partial_fixture_execution_sha256"),
                       ("w20-partial-retry-prior-resource.json","prior_resource_sha256"),
                       ("w20-partial-retry-prior-prebuild.json","prior_prebuild_sha256"),
                       ("w20-partial-retry-failed-source-history.json","failed_source_history_sha256"),
                       ("w20-partial-retry-earlier-resource.json","earlier_resource_sha256"),
                       ("w20-partial-retry-earlier-prebuild.json","earlier_prebuild_sha256"),
                       ("w20-partial-retry-earlier-failed-source-history.json","earlier_failed_source_history_sha256"),
                       ("w20-partial-retry-oldest-resource.json","oldest_resource_sha256"),
                       ("w20-partial-retry-oldest-prebuild.json","oldest_prebuild_sha256"),
                       ("w20-partial-retry-oldest-failed-source-history.json","oldest_failed_source_history_sha256"),
                       ("w20-partial-retry-earliest-resource.json","earliest_resource_sha256"),
                       ("w20-partial-retry-earliest-prebuild.json","earliest_prebuild_sha256"),
                       ("w20-partial-retry-earliest-failed-source-history.json","earliest_failed_source_history_sha256")):
        require(sha(temp/name)==bound[field],"Intake evidence changed during verification")
    api,ledger=object_api(root),read_json("lean/.lake/kernel-replay-ok.json")
    before=read_json(temp/"w20-foundation157-prebuild-ledger.json")
    require(sha(temp/"w20-foundation157-prebuild-ledger.json")==bound["prebuild_ledger_sha256"]
            and len(before)==6605 and len(ledger)==6639
            and set(ledger)-set(before)==set(bound["modules"])
            and all(ledger[m]==k for m,k in before.items()),
            "Canonical ledger must preserve the actual map and add exactly34 official keys")
    for path,pin in bound["foundation_output_files"].items():
        check_file(Path("lean")/path,pin)
    costs,deps={},{}
    for module,key in replay["accepted_module_keys"].items():
        require(ledger.get(module)==key==api["object_key"](module,receipt["toolchain"]),
                "New accepted object/trace/ledger mismatch")
        require(module in resource["module_totals_seconds"],"Missing new-module resource observation")
        current=resource["module_totals_seconds"][module]
        prior_row=bound["prior_unreplayed_object_resources"].get(module)
        prior=0 if prior_row is None else prior_row["compile_replay_seconds"]
        require(numeric_cost(current) and numeric_cost(prior)
                and numeric_cost(prior+current)
                and resource["known_prior_plus_current_module_seconds"][module]==prior+current,
                "New-module same-object prior plus current resource observation differs")
        if prior_row is not None:
            require(prior_row["actual_object_key"] == key
                    == bound["unreplayed_reused_objects"][module]["actual_object_key"]
                    and not any(x.get("module")==module and x.get("kind")=="compile"
                                for x in resource["invocations"]),
                    "A reused object changed or received a duplicate compiler invocation")
        costs[module]={"actual_accepted_key":key,"actual_object_key":key,
            "recognized_current_compile_replay_seconds":current,"recognized_prior_compile_seconds":prior,
            "known_same_object_compile_replay_seconds":prior+current,
            "earlier_historical_cost_unknown":False,"no_historical_cost_reset":True}
        if prior_row is not None:
            costs[module]["original_unreplayed_object_cost_record"]=prior_row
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
    require(len(requested)==len(set(requested))==44,"Exact unique endpoint union differs")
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
        all120_prior_selected_keys_preserved=True,all157_foundation_objects_preserved=True,
        all34_selected_modules_fresh=False,reused_unreplayed_object_count=33,
        fresh_prebuild_count=3,zero_lifetime_cost_inferred=False)
    out=Path(cfg["output_report"]);out.mkdir(parents=True,exist_ok=True)
    (out/"verification.json").write_bytes(raw.read_bytes())
    (out/"resource-monitor.json").write_bytes(resource_path.read_bytes())
    (out/"prebuild-verification.json").write_bytes((temp/"w20-prebuild-verification.json").read_bytes())
    write_json(out/"source_manifest.json",{"source_commit":receipt["source_commit"],
        "base_commit":receipt["base"],"source_files":cfg["source_files"]})
    write_json(out/"cache-binding.json",bound)
    write_json(out/"cohorts.json",{"accepted31":cfg["accepted31"],
        "selected_projects":cfg["projects"],"counts":cfg["counts"],
        "post14_fixed34_source_packet":cfg["source_packet"],
        "active_one_upstream_source_repair_map":cfg["repair_map"],
        "previous_two_source_repair_map":cfg["previous_repair_map"],
        "earlier_five_source_repair_map":cfg["earlier_repair_map"],
        "oldest_one_source_repair_map":cfg["oldest_repair_map"],
        "original_failed_attempt_retention":cfg["partial_retry"]["retention_commit"],
        "reused_unreplayed_object_count":33,"fresh_prebuild_count":1,
        "foundation157_inputs":cfg["foundation157_inputs"],
        "foundation157_composition":cfg["foundation157_composition"],"source_only_reviews":read_json(root/"SOURCE_PACKET.json")["selected_packages"],
        "lexical_parser_coverage":cfg["parser_coverage"],
        "actual_new34_lexical_parser_receipt_sha256":bound["new_source_parser_receipt_sha256"]})
    start,end="<!-- w20-post14-34:start -->","<!-- w20-post14-34:end -->"
    report_prefix=out.relative_to("reports").as_posix()
    for name in cfg["projects"]:
        path=Path("reports",name+".md");text=path.read_text()
        require(len(re.findall(r"^(?:Status:|UNCOMPILED:)",text,flags=re.M))==1,
                "Report must retain one canonical status line")
        text=re.sub(r"^(?:Status:|UNCOMPILED:).*$",
            "Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.",
            text,count=1,flags=re.M)
        text=re.sub(r"^# Source-only:\s*","# ",text,count=1,flags=re.I)
        require(start not in text and end not in text,"Unexpected earlier fixed34 report block")
        block=(start+"\n\n## Changed-only canonical verification\n\nVerification: source "
            +receipt["source_commit"]+" against the explicit disjoint accepted14 comparison base "+receipt["base"]
            +" passed the unchanged verifier for34 new modules,34 groups and44 endpoints. "
            "All34 received first official replay after1 dependency-ordered prebuild with complete compiler output. "
            "Thirty-three genuine previously compiled objects were reused with their exact6+13+12+2 original compilation costs. "
            "The old timed-out source, its interrupted receipts and all three later failed-source histories remain separate failed-attempt evidence. "
            "All157 genuine foundation objects and120 prior selected keys remained unchanged, "
            "with zero new foundation compiler/checker invocations. "
            "The explicit6,605-entry composition of the actual6,591/6,597/6,599 saved ledgers was preserved and34 official keys were added. "
            "The seven documented peer ledger absences retain their original receipt-authenticated object provenance. "
            "Historical object-bound costs and unknown earlier-cost qualifications remain explicit. "
            "The exact34 source versions and their independent source reviews are retained. The unchanged lexical parser checked only the34 new sources; the authenticated157 import graph was reused without reparsing it. "
            "The new modules satisfy the unchanged6GiB/1200-second resource contract. "
            "No cap witness or P196 resolution is asserted.\n\n"
            "[Canonical receipt]("+report_prefix+"/verification.json) | "
            "[Source manifest]("+report_prefix+"/source_manifest.json) | "
            "[Object and resource binding]("+report_prefix+"/cache-binding.json)\n\n"+end+"\n")
        path.write_text(text.rstrip()+"\n\n"+block)
    print("Fixed34 accepted:44 audits;157 foundation objects and120 prior keys preserved.")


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
        subprocess.run(["git", "commit", "-m", "Record fixed34 canonical acceptance and exact157 foundation reuse"], check=True)
        subprocess.run(["git", "push", "origin", "HEAD:refs/heads/" + branch], check=True)


if __name__ == "__main__":
    commands={"bootstrap":bootstrap,"source":source_guard,"cache":cache_guard,
              "report":report,"artifact":artifact_record,"publish":publish}
    require(len(sys.argv)==2 and sys.argv[1] in commands,"Unknown gate subcommand")
    commands[sys.argv[1]]()


