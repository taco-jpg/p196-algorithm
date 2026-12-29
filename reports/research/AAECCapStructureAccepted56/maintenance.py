#!/usr/bin/env python3
"""Run current repository metadata checks without invoking Lean or modifying proof bytes."""
import argparse
import collections
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")
REPORT = "reports/research/AAECCapStructureAccepted56/maintenance.json"
AUDIT_OUTPUTS = {"docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv"}
TEMP_WORKFLOW = ".github/workflows/ci-aaec-cap04-main-integration.yml"
EVIDENCE = None


def need(value, message):
    if not value:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def safe_rel(name):
    need(isinstance(name, str), "path must be text")
    rel = PurePosixPath(name)
    need(name and not rel.is_absolute() and ".." not in rel.parts and str(rel) == name,
         "unsafe relative path: " + repr(name))
    p = ROOT.joinpath(*rel.parts)
    for ancestor in [p, *p.parents]:
        if ancestor == ROOT:
            break
        need(not ancestor.is_symlink(), "symlink in source path: " + name)
    need(p.resolve().is_relative_to(ROOT), "source path escapes checkout")
    return p


def raw_file(name):
    p = safe_rel(name)
    need(p.is_file(), "missing regular file: " + name)
    return p.read_bytes()


def check_pin(name, pin):
    data = raw_file(name)
    if "git_blob" in pin:
        need(blob_id(data) == pin["git_blob"], "Git blob mismatch: " + name)
    if "sha256" in pin:
        need(digest(data) == pin["sha256"], "SHA256 mismatch: " + name)
    if "bytes" in pin:
        need(len(data) == pin["bytes"], "byte count mismatch: " + name)
    return data


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


def commit_parents(commit):
    need(isinstance(commit, str) and HEX40.fullmatch(commit), "invalid commit identity")
    raw = git("--no-replace-objects", "cat-file", "commit", commit)
    actual = hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    need(actual == commit, "immutable commit object hash mismatch")
    header, separator, _ = raw.partition(b"\n\n")
    need(separator == b"\n\n", "missing commit header separator")
    parents = [line[7:].decode("ascii") for line in header.split(b"\n")
               if line.startswith(b"parent ")]
    need(all(HEX40.fullmatch(parent) for parent in parents), "invalid raw parent header")
    return parents


def read_json(name, pin=None):
    data = check_pin(name, pin) if pin else raw_file(name)
    return json.loads(data)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def tracked_tree(ref):
    records = {}
    for entry in git("ls-tree", "-r", "-z", ref).split(b"\0"):
        if not entry:
            continue
        header, name = entry.split(b"\t", 1)
        mode, kind, sha = header.decode().split()
        records[name.decode()] = {"mode": mode, "type": kind, "sha": sha}
    return records


def settings():
    global EVIDENCE
    cfg_data = (HERE / "INPUTS.json").read_bytes()
    need(digest(cfg_data) == os.environ.get("INPUTS_SHA256"), "INPUTS hash mismatch")
    cfg = json.loads(cfg_data)
    need(cfg["ready"] is True and cfg["mode"] == "accepted-selected-native-metadata",
         "inert or wrong mode")
    need(cfg["repository"] == os.environ.get("GITHUB_REPOSITORY"), "repository mismatch")
    need(cfg["branch"] == os.environ.get("GITHUB_REF_NAME"), "temporary branch mismatch")
    need(os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "only original push attempt is allowed")
    source = os.environ.get("GITHUB_SHA", "")
    need(HEX40.fullmatch(source), "invalid source commit")
    need(git("rev-parse", "HEAD").decode().strip() == source, "HEAD/GITHUB_SHA mismatch")
    need(os.environ.get("GITHUB_RUN_ID", "").isdigit(), "missing actual run ID")
    temporary = Path(os.environ["RUNNER_TEMP"]).resolve()
    need(temporary.is_absolute() and not temporary.is_relative_to(ROOT),
         "RUNNER_TEMP must be outside checkout")
    EVIDENCE = temporary / "p196-cap04-main-maintenance"
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    for name, pin in cfg["support_files"].items():
        check_pin(name, pin)
    template = raw_file(cfg["workflow_template"]).decode("utf-8")
    need(template.count("@@INPUTS_SHA256@@") == 1, "workflow template token changed")
    need(cfg["workflow"] == TEMP_WORKFLOW and
         git("show", source + ":" + cfg["workflow"]).decode("utf-8") ==
         template.replace("@@INPUTS_SHA256@@", os.environ["INPUTS_SHA256"]),
         "rendered workflow changed")
    inv = read_json(cfg["inventory_path"], cfg["inventory"])
    need(inv["base"]["commit"] == cfg["base_commit"], "inventory/base mismatch")
    need(inv["repository"] == cfg["repository"], "inventory/repository mismatch")
    need(len(inv["source_files"]) == 5 and len(inv["registry_files"]) == 1
         and len(inv["contexts"]) == 87, "selected source/context counts changed")
    need(inv["counts"] == {"targets": 5, "endpoints": 31, "contexts": 87, "cold": 92},
         "canonical scope changed")
    need(commit_parents(source) ==
         [cfg["base_commit"], cfg["publication"]["archival_second_parent"]],
         "curated two-parent ancestry changed")
    ancestry = cfg["publication"]["preserved_failed_ancestry"]
    need(len(ancestry) == 3 and
         all(len(row["parents"]) == 2 and
             row["parents"][0] == (cfg["publication"]["archival_previous_base_commit"]
                                   if number == 0 else cfg["publication"]["archival_base_commit"]) and
             HEX40.fullmatch(row["commit"]) and
             all(HEX40.fullmatch(parent) for parent in row["parents"])
             for number, row in enumerate(ancestry)) and
         ancestry[0]["commit"] == cfg["publication"]["archival_second_parent"] and
         ancestry[0]["parents"][1] == ancestry[1]["commit"] and
         ancestry[1]["parents"][1] == ancestry[2]["commit"] and
         ancestry[2]["parents"][1] == cfg["original_source_commit"],
         "frozen failed-branch ancestry contract changed")
    for row in ancestry:
        need(commit_parents(row["commit"])
             == row["parents"], "failed maintenance ancestry changed")
    return cfg, inv, source


def fetch_history(cfg):
    commits = set(cfg["historical_commits"])
    for path in ROOT.rglob("source_manifest.json"):
        if ".git" in path.relative_to(ROOT).parts:
            continue
        obj = json.loads(path.read_text(encoding="utf-8"))
        source = obj.get("verified_source_commit") or obj.get("source_commit")
        if source is not None:
            need(isinstance(source, str) and HEX40.fullmatch(source),
                 "invalid pinned source in " + str(path))
            commits.add(source)
    need(all(HEX40.fullmatch(x) for x in commits), "invalid historical commit")
    observations = []
    for number, source in enumerate(sorted(commits)):
        started = time.monotonic()
        proc = subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", source],
                              cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              timeout=180)
        (EVIDENCE / ("fetch-%03d.stdout" % number)).write_bytes(proc.stdout)
        (EVIDENCE / ("fetch-%03d.stderr" % number)).write_bytes(proc.stderr)
        observations.append({"source_commit": source, "returncode": proc.returncode,
                             "seconds": time.monotonic() - started})
        write_json(EVIDENCE / "historical-fetches.json", observations)
        need(proc.returncode == 0, "historical fetch failed: " + source)


def selection_guard(cfg, inv, tree):
    spec = importlib.util.spec_from_file_location("cap04_current_import_parser",
                                                 ROOT / "tools/lean_source.py")
    support = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(support)
    sources = {}
    registry = read_json("lean/registry.json")["projects"]
    for name in sorted(tree):
        if name.startswith("lean/registry.d/") and name.endswith(".json") and name.count("/") == 2:
            entry = read_json(name)
            need(list(entry) == [Path(name).stem] and not set(entry) & set(registry),
                 "duplicate or malformed registry fragment: " + name)
            registry.update(entry)
        if name.startswith("lean/P196/") and name.endswith(".lean"):
            body = check_pin(name, {"git_blob": tree[name]["sha"]}).decode("utf-8")
            module = name[5:-5].replace("/", ".")
            sources[module] = list(support.imports(support.strip(body)))
    registered = {m for p in registry.values() for m in p["modules"]}
    need(registered == set(sources), "current registry/source universe mismatch")
    targets = set(inv["selected_modules"])
    importers = collections.defaultdict(set)
    for module, dependencies in sources.items():
        for dependency in dependencies:
            importers[dependency].add(module)
    affected = set()
    todo = list(targets)
    while todo:
        module = todo.pop()
        if module not in affected:
            affected.add(module)
            todo.extend(importers[module])
    need(affected == targets, "new outside importer expands canonical selection")
    selected_projects = {name for name, p in registry.items() if set(p["modules"]) & affected}
    need(selected_projects == {"AAECCapStructure"}, "changed endpoint-project selection")
    p = registry["AAECCapStructure"]
    batches = collections.defaultdict(list)
    for endpoint in p["endpoints"]:
        batches[(p["endpoint_modules"][endpoint],)].append(endpoint)
    replay_targets = affected | {m for imports in batches for m in imports}
    cold = set()
    todo = list(replay_targets)
    while todo:
        module = todo.pop()
        if module in cold:
            continue
        need(module in sources, "missing selected import: " + module)
        cold.add(module)
        todo.extend(x for x in sources[module] if x.startswith("P196."))
    need(replay_targets == targets and len(batches) == 5 and
         sum(len(x) for x in batches.values()) == 31, "canonical target/endpoint scope changed")
    need(cold == set(inv["closed_modules"]) and len(cold) == 92,
         "current cold closure differs from accepted native closure")
    result = {"targets": sorted(targets), "projects": sorted(selected_projects),
              "endpoint_batches": [{"imports": list(k), "endpoints": v}
                                   for k, v in sorted(batches.items())],
              "cold_modules": sorted(cold), "source_modules": len(sources),
              "native_invocations": 0, "qualification": "Pure current canonical selection only."}
    write_json(EVIDENCE / "current-selection.json", result)
    return result


def source_guard(cfg, inv, source):
    tree = tracked_tree("HEAD")
    base_tree = tracked_tree(cfg["base_commit"])
    expected = {}
    for entry in inv["entries"]:
        name = entry["path"]
        need(name not in expected, "duplicate inventory path")
        expected[name] = entry["pin"]
        need(tree.get(name) == {"mode": "100644", "type": "blob",
                               "sha": entry["pin"]["git_blob"]}, "staged payload mismatch: " + name)
        check_pin(name, entry["pin"])
    allowed = set(expected) | set(cfg["own_source_paths"])
    delta = git("diff", "--no-renames", "--name-status", cfg["base_commit"], "HEAD").decode()
    observed = set()
    for line in delta.splitlines():
        state, name = line.split("\t")
        need(state == "A" and name in allowed, "unexpected current-main delta: " + line)
        observed.add(name)
    need(observed == allowed and not allowed & set(base_tree), "addition set is incomplete or collides")
    need(all(tree.get(name) == entry for name, entry in base_tree.items()),
         "an existing current-main entry changed")
    for name, pin in cfg["protected_files"].items():
        check_pin(name, pin)
        need(base_tree.get(name, {}).get("sha") == pin["git_blob"],
             "protected current-main pin changed: " + name)
    for name, pin in inv["source_files"].items():
        data = check_pin(name, pin)
        need(git("show", cfg["original_source_commit"] + ":" + name) == data,
             "selected source differs from accepted original: " + name)
    for item in inv["contexts"]:
        data = check_pin(item["path"], item["pin"])
        need(base_tree[item["path"]]["sha"] == item["pin"]["git_blob"],
             "context differs from current main")
        need(git("show", cfg["original_source_commit"] + ":" + item["path"]) == data,
             "context differs from accepted original")
    for name, pin in inv["registry_files"].items():
        check_pin(name, pin)
    fragment = read_json(inv["registry_path"])
    original_fragment = json.loads(git("show", cfg["original_source_commit"] + ":" + inv["registry_path"]))
    need(list(fragment) == ["AAECCapStructure"] and list(original_fragment) == ["AAECCapStructure"],
         "canonical project changed")
    need(fragment["AAECCapStructure"]["scope"] == inv["registry_scope_after"],
         "maintained scope prose changed")
    before = dict(original_fragment["AAECCapStructure"])
    after = dict(fragment["AAECCapStructure"])
    before.pop("scope")
    after.pop("scope")
    need(before == after, "registry theorem contract changed")
    endpoints = fragment["AAECCapStructure"]["endpoints"]
    selected = sorted(inv["selected_modules"])
    need(len(endpoints) == 31 and len(set(endpoints)) == 31 and len(selected) == 5,
         "selected counts changed")
    selection = selection_guard(cfg, inv, tree)
    raw = {}
    for name, pin in cfg["raw_receipts"].items():
        raw[name] = check_pin(cfg["original_report"] + "/" + name + ".raw", pin)
    report = json.loads(raw["verification_report.json"])
    need(report["status"] == "passed" and report["errors"] == [] and report["mode"] == "changed",
         "original canonical verification is not passed")
    need(report["source_commit"] == cfg["original_source_commit"]
         and report["base"] == cfg["original_comparison"], "original canonical identity changed")
    need(report["requested_build_modules"] == selected
         and report["requested_audit_projects"] == ["AAECCapStructure"], "original selection changed")
    need(report["phases"]["rules"]["status"] == "passed"
         and report["phases"]["build"] == {"returncode": 0, "selected_module_count": 5, "status": "passed"},
         "original rules/build failure")
    kr = report["phases"]["kernel_replay"]
    need((kr["status"], kr["module_count"], kr["requested_replay_count"],
          kr["accepted_unchanged_count"], kr["incomplete_count"], kr["errors"])
         == ("passed", 5, 5, 0, 0, []), "original official replay incomplete")
    need(report["phases"]["axioms"] ==
         {"endpoint_entries_checked": 31, "errors": [], "status": "passed"},
         "original endpoint audit incomplete")
    audit = report["endpoint_audits"]["AAECCapStructure"]
    need(audit["requested"] == endpoints and set(audit["observed_axioms"]) == set(endpoints),
         "original endpoint correspondence changed")
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    need(set(report["allowed_axioms"]) == allowed_axioms
         and all(set(v) <= allowed_axioms for v in audit["observed_axioms"].values()),
         "unapproved axiom")
    need(report["toolchain"] == "leanprover/lean4:v4.19.0"
         and report["verification_script_sha256"] == digest(raw_file("tools/verify.py"))
         and report["verification_support_sha256"]["lean_source.py"] == digest(raw_file("tools/lean_source.py")),
         "canonical implementation changed")
    for name, pin in inv["source_files"].items():
        module = name[5:-5].replace("/", ".")
        need(report["source_modules_sha256"][module] == pin["sha256"],
             "selected source/report hash mismatch")
    replay = json.loads(raw["kernel-replay-ok.after.json"])
    need(replay == kr["accepted_module_keys"] and set(replay) == set(selected)
         and all(HEX64.fullmatch(x) for x in replay.values()), "exact five replay keys changed")
    receipt = json.loads(raw["canonical_verify/receipt.json"])
    need(receipt["status"] == "PASS" and receipt["native_returncode"] == 0
         and receipt["watchdog_trigger"] is None and receipt["sampling_complete"] is False,
         "native receipt or its sampling qualification changed")
    need(receipt["stdout_sha256"] == digest(raw["canonical_verify/stdout.log"])
         and receipt["stderr_sha256"] == digest(raw["canonical_verify/stderr.log"]),
         "native stdout/stderr identity changed")
    binding = json.loads(raw["ACCEPTANCE_BINDING.json"])
    exported = json.loads(raw["OUTPUT_STATUS.json"])
    need(binding["status"] == "PASS" and len(binding["checks"]) == 19
         and all(v is True for v in binding["checks"].values()), "original binding failed")
    need(exported["status"] == "ACCEPTED_BY_BOUND_CANONICAL_GATE"
         and len(exported["final_checks"]) == 13
         and all(v is True for v in exported["final_checks"].values()), "original output status failed")
    need(binding["raw_report_sha256"] == digest(raw["verification_report.json"])
         and binding["native_receipt_sha256"] == digest(raw["canonical_verify/receipt.json"]),
         "report/receipt binding changed")
    acceptance = read_json(cfg["acceptance_path"], cfg["acceptance"])
    peer = read_json(cfg["independent_peer_path"], cfg["independent_peer"])
    need(acceptance["native_acceptance"] is True and
         acceptance["strict_conjunction"] ==
         {"binding_pass": True, "native_reported_success": True, "capture_complete": True},
         "additive native acceptance failed")
    need(acceptance["original"] == cfg["original"]
         and peer["original"] == cfg["original"], "independent accepted-original identity changed")
    need((acceptance["selected_modules"], acceptance["endpoints"], acceptance["source_contexts"],
          acceptance["cold_sources"], acceptance["official_fresh_replays"],
          acceptance["context_replay_credit"]) == (5, 31, 87, 92, 5, 0), "accepted scope changed")
    need(peer["status"] == "PASS_INDEPENDENT_EXACT_ARTIFACT_NATIVE_EVIDENCE"
         and peer["reviewer"] != peer["author"]
         and all(v is True for v in peer["independent_result"].values()), "independent peer is not passed")
    need(acceptance["proof_inventory"]["requested"] == endpoints
         and acceptance["proof_inventory"]["observed_axioms"] == audit["observed_axioms"]
         and acceptance["raw_selected_replay_keys"] == replay, "accepted inventories/replay keys changed")
    need(acceptance["provider_job_log_returned"] is False
         and acceptance["synthetic_provider_log_created"] is False, "provider-log absence was erased")
    frozen = read_json(cfg["frozen_terminal_path"], cfg["frozen_terminal"])
    need(frozen["status"] == cfg["frozen_terminal_status"], "frozen earlier outcome changed")
    return {"payload_files": len(expected), "selected_sources": 5, "projects": 1,
            "endpoint_audits": 31, "import_context_sources": 87, "cold_sources": 92,
            "current_source_commit": source, "base_commit": cfg["base_commit"],
            "original_source_commit": cfg["original_source_commit"],
            "accepted_module_keys_sha256": digest(json.dumps(replay, sort_keys=True,
                                                               separators=(",", ":")).encode()),
            "current_selection": selection, "new_lean_invocations": [],
            "current_canonical_native_verification_executed": False,
            "source_contexts_and_theorem_contracts_preserved": True,
            "provider_log_absent_preserved": True}


def outputs():
    spec = importlib.util.spec_from_file_location("current_research_catalog",
                                                 ROOT / "tools/research_catalog.py")
    sys.path.insert(0, str(ROOT / "tools"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    result = {str(p) for p in module.OUTPUTS}
    need(result and all(not Path(p).is_absolute() for p in result), "invalid current OUTPUTS")
    return result | AUDIT_OUTPUTS | {REPORT, TEMP_WORKFLOW}


def worktree_guard(allowed):
    paths = set()
    for record in git("status", "--porcelain=v1", "-z", "--untracked-files=all").split(b"\0"):
        if not record:
            continue
        state = record[:2].decode()
        name = record[3:].decode()
        need("R" not in state and "C" not in state
             and ("D" not in state or (name == TEMP_WORKFLOW and state == "D ")),
             "unexpected removal/rename: " + name)
        need(name in allowed, "unexpected working-tree change: " + name)
        paths.add(name)
    return sorted(paths)


def command(argv, index):
    need(isinstance(argv, list) and all(isinstance(x, str) for x in argv), "bad command")
    started = time.monotonic()
    stdout = EVIDENCE / ("%02d.stdout.log" % index)
    stderr = EVIDENCE / ("%02d.stderr.log" % index)
    with stdout.open("wb") as out, stderr.open("wb") as err:
        try:
            proc = subprocess.run(argv, cwd=ROOT, stdout=out, stderr=err, timeout=600)
            result = proc.returncode
        except subprocess.TimeoutExpired:
            result = 124
    record = {"argv": argv, "returncode": result, "seconds": time.monotonic() - started,
              "stdout": stdout.name, "stderr": stderr.name,
              "stdout_sha256": digest(stdout.read_bytes()), "stderr_sha256": digest(stderr.read_bytes())}
    print(json.dumps(record), flush=True)
    for path in [stdout, stderr]:
        tail = path.read_text(encoding="utf-8", errors="replace")[-12000:]
        if tail:
            print(tail, flush=True)
    return record


def prepare():
    cfg, inv, source = settings()
    need(git("status", "--porcelain=v1", "--untracked-files=all").strip() == b"",
         "checkout is not clean")
    fetch_history(cfg)
    observations = source_guard(cfg, inv, source)
    observations.update({"schema": "cap04-current-main-metadata-preparation-v1",
                         "inputs_sha256": os.environ["INPUTS_SHA256"]})
    write_json(EVIDENCE / "preparation.json", observations)


def maintain():
    cfg, inv, source = settings()
    preparation = json.loads((EVIDENCE / "preparation.json").read_text())
    need(preparation["current_source_commit"] == source
         and preparation["inputs_sha256"] == os.environ["INPUTS_SHA256"], "stale preparation")
    source_guard(cfg, inv, source)
    allowed = outputs()
    need(worktree_guard(allowed) == [], "maintenance did not begin cleanly")
    workflow_before = raw_file(TEMP_WORKFLOW)
    need(workflow_before == git("show", source + ":" + TEMP_WORKFLOW),
         "one-use workflow changed before retirement")
    git("rm", "--", TEMP_WORKFLOW)
    need(worktree_guard(allowed) == [TEMP_WORKFLOW], "workflow retirement changed other paths")
    results = []
    final_results = []
    try:
        for argv in cfg["maintenance_commands"]:
            record = command(argv, len(results) + 1)
            results.append(record)
            write_json(EVIDENCE / "maintenance-results.json", results)
            need(record["returncode"] == 0, "maintenance command failed")
        receipt = {
            "schema": "cap04-current-main-metadata-reconciliation-v1",
            "status": "maintenance-passed-historical-mathematics-preserved",
            "source_commit": source, "base_commit": cfg["base_commit"],
            "run_id": int(os.environ["GITHUB_RUN_ID"]),
            "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
            "workflow": cfg["workflow"], "branch": cfg["branch"],
            "inputs_sha256": os.environ["INPUTS_SHA256"],
            "inventory": cfg["inventory"],
            "accepted_original56": cfg["acceptance"],
            "independent_artifact_peer": cfg["independent_peer"],
            "selected_source_count": 5, "selected_project_count": 1, "historical_endpoint_audits": 31,
            "source_bytes_and_registry_contracts_unchanged": True, "current_tools_unchanged": True,
            "registry_prose_only_successor": True,
            "temporary_workflow_excluded_from_final_main_tree": True,
            "retired_workflow": {"path": TEMP_WORKFLOW, "git_blob": blob_id(workflow_before),
                                 "sha256": digest(workflow_before), "bytes": len(workflow_before)},
            "current_canonical_verification_executed": False,
            "new_lean_invocations": [], "cache_or_ledger_writes": [],
            "maintenance_commands": cfg["maintenance_commands"], "maintenance_results": results,
            "final_checks_required_before_publish": cfg["final_commands"],
            "publication_run_must_finish_successfully": True,
            "excluded_packets_remain_excluded": True,
        }
        write_json(safe_rel(REPORT), receipt)
        for argv in cfg["final_commands"]:
            record = command(argv, len(results) + len(final_results) + 1)
            final_results.append(record)
            write_json(EVIDENCE / "final-check-results.json", final_results)
            need(record["returncode"] == 0, "post-receipt check failed")
        source_guard(cfg, inv, source)
        changed = worktree_guard(allowed)
        members = {}
        for name in changed:
            if name == TEMP_WORKFLOW:
                need(not safe_rel(name).exists(), "retired workflow returned")
                members[name] = {"deleted": True, "original_git_blob": blob_id(workflow_before)}
                continue
            data = raw_file(name)
            dest = EVIDENCE / "reviewed-changes" / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            members[name] = {"bytes": len(data), "sha256": digest(data), "git_blob": blob_id(data)}
        complete = {"schema": "cap04-current-main-metadata-completion-v1", "status": "passed",
                    "source_commit": source, "inputs_sha256": os.environ["INPUTS_SHA256"],
                    "maintenance_results": results, "final_check_results": final_results,
                    "changed_files": members, "new_lean_invocations": []}
        write_json(EVIDENCE / "completion.json", complete)
    except BaseException as exc:
        write_json(EVIDENCE / "failure.json", {"source_commit": source, "error": str(exc),
                   "maintenance_results": results, "final_check_results": final_results,
                   "new_lean_invocations": []})
        raise


def publish():
    cfg, inv, source = settings()
    complete = json.loads((EVIDENCE / "completion.json").read_text())
    need(complete["status"] == "passed" and complete["source_commit"] == source
         and complete["inputs_sha256"] == os.environ["INPUTS_SHA256"], "no successful maintenance")
    source_guard(cfg, inv, source)
    paths = worktree_guard(outputs())
    need(set(paths) == set(complete["changed_files"]), "changed-file set changed after checks")
    for name, pin in complete["changed_files"].items():
        if pin.get("deleted") is True:
            need(name == TEMP_WORKFLOW and not safe_rel(name).exists()
                 and pin["original_git_blob"] == blob_id(git("show", source + ":" + name)),
                 "unauthorized or changed deletion")
        else:
            check_pin(name, pin)
    remote = git("ls-remote", "origin", "refs/heads/" + cfg["branch"]).decode().split()
    need(len(remote) == 2 and remote[0] == source, "temporary branch advanced; refusing publication")
    remote_main = git("ls-remote", "origin", "refs/heads/main").decode().split()
    need(len(remote_main) == 2 and remote_main[0] == cfg["base_commit"],
         "current main advanced; preserve the checked result for reconciliation")
    need(paths, "no metadata/report files to publish")
    git("config", "user.name", "github-actions[bot]")
    git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    add_paths = [name for name in paths if name != TEMP_WORKFLOW]
    if add_paths:
        git("add", "-A", "--", *add_paths)
    staged = set(git("diff", "--cached", "--name-only", "-z").decode().split("\0")) - {""}
    need(staged == set(paths), "staged files differ from reviewed metadata")
    git("commit", "-m", "[skip ci] Reconcile accepted Cap04 evidence with current main metadata")
    child = git("rev-parse", "HEAD").decode().strip()
    need(git("show", "-s", "--format=%P", child).decode().strip() == source,
         "publication commit must be a direct child")
    git("push", "origin", "HEAD:refs/heads/" + cfg["branch"])
    write_json(EVIDENCE / "publication.json", {"source_commit": source, "receipt_commit": child,
                "branch": cfg["branch"], "new_lean_invocations": [], "force_push": False})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["prepare", "maintain", "publish"])
    args = parser.parse_args()
    {"prepare": prepare, "maintain": maintain, "publish": publish}[args.mode]()


if __name__ == "__main__":
    main()
