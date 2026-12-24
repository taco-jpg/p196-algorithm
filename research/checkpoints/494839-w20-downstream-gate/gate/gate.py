"""Source-bound research gate. This script never writes a replay-ledger entry."""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def read_json(path):
    return json.loads(Path(path).read_text())


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def git(*args, check=True):
    return subprocess.run(["git", *args], capture_output=True, check=check)


def git_file(ref, path):
    result = git("show", ref + ":" + path, check=False)
    return result.stdout if result.returncode == 0 else None


def module_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def module_name(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def check_file(path, pin):
    data = Path(path).read_bytes()
    require(len(data) == pin["bytes"] and digest(data) == pin["sha256"], "File identity differs: " + str(path))
    if pin.get("git_blob"):
        actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(actual == pin["git_blob"], "Git blob differs: " + str(path))


def settings():
    root = Path(os.environ["GATE_ROOT"])
    raw = (root / "INPUTS.json").read_bytes()
    expected = os.environ["INPUTS_SHA256"]
    require(re.fullmatch(r"[0-9a-f]{64}", expected), "Fill the exact INPUTS_SHA256 before launching.")
    require(digest(raw) == expected, "Reviewed gate-input bytes differ.")
    cfg = json.loads(raw)
    require(cfg["schema"] == "p196-w20-split-downstream-gate-v2" and cfg["ready"] is True,
            "Excluded draft is not ready: bind the successful accepted21 artifact and final fresh main first.")
    require(cfg["repository"] == os.environ["GITHUB_REPOSITORY"], "Repository differs.")
    require(cfg["branch"] == os.environ["GITHUB_REF_NAME"], "Research branch differs.")
    require(os.environ["GITHUB_WORKFLOW_REF"].split("@", 1)[0].endswith("/" + cfg["workflow"]), "Workflow identity differs.")
    require(cfg["gate_root"] == root.as_posix(), "Gate source location differs.")
    require(re.fullmatch(r"[0-9a-f]{40}", cfg["fresh_main_base"]), "Fresh-main pin is not a full commit.")
    require(cfg["operating_limits"] == {
        "job_minutes": 120, "canonical_minutes": 100, "replay_budget_minutes": 80,
        "replay_batch_size": 1, "lean_threads": 1, "replay_jobs": 1,
        "virtual_memory_bytes": 6442450944, "per_invocation_wall_seconds": 1200,
        "per_module_compile_replay_wall_seconds": 1200},
        "Preserve reviewed one-worker/6GiB/1200s and120/100/80-minute operating bounds.")
    retry = cfg["retry_bootstrap"]
    require(retry["mode"] == "fresh-authenticated-historical21"
            and retry["mutable_cache_restore"] is False
            and retry["pending_object_reuse_allowed"] is False
            and retry["resource_cost_basis"] == "actual-current-object-compile-plus-replay",
            "This retry requires clean immutable historical bootstrap and current-object resource accounting.")
    identity_path = root / cfg["identity_file"]["path"]
    check_file(identity_path, cfg["identity_file"])
    identity = read_json(identity_path)
    require(re.fullmatch(r"w20-owned[0-9]+-source-identity-v1", identity["schema"]) is not None, "Unexpected source-identity schema.")
    for field in ("repository", "branch", "fresh_main_base", "source_files", "registry_files",
                  "projects", "required_baseline_files", "allowed_axioms", "counts", "peer_receipts"):
        require(cfg[field] == identity[field], "Reviewed source identity differs: " + field)
    require(cfg["source_stage_commit"] == identity["source_stage_commit"], "Staged source commit differs.")
    for key, value in identity["historical_artifact"].items():
        require(cfg["accepted21"].get(key) == value, "Historical artifact pin differs: " + key)

    projects = cfg["projects"]
    require(set(cfg["foundation_projects"]).isdisjoint(cfg["pending_projects"]), "Project cohorts overlap.")
    require(set(projects) == set(cfg["foundation_projects"]) | set(cfg["pending_projects"]), "Project coverage differs.")
    historical = cfg["counts"]["historical_accepted"]
    split = cfg["counts"]["split_additions"]
    pending = cfg["counts"]["pending_consumers"]
    total = cfg["counts"]["total"]
    require(historical == {"modules": 21, "projects": 6, "endpoints": 78}
            and split == {"modules": 6, "endpoints": 5}, "Historical cohort or split declaration count differs.")
    foundation = (6, historical["modules"] + split["modules"], historical["endpoints"] + split["endpoints"])
    require(total == {"projects": foundation[0] + pending["projects"],
                      "modules": foundation[1] + pending["modules"],
                      "endpoints": foundation[2] + pending["endpoints"]}, "Union arithmetic differs.")
    for names, wanted in ((cfg["foundation_projects"], foundation),
                          (cfg["pending_projects"], (pending["projects"], pending["modules"], pending["endpoints"]))):

        modules = [m for n in names for m in projects[n]["modules"]]
        endpoints = [e for n in names for e in projects[n]["endpoints"]]
        require((len(names), len(modules), len(endpoints)) == wanted
                and len(modules) == len(set(modules)) and len(endpoints) == len(set(endpoints)),
                "Current source cohort count differs.")
    modules = [m for p in projects.values() for m in p["modules"]]
    endpoints = [e for p in projects.values() for e in p["endpoints"]]
    require(len(modules) == len(set(modules)) == total["modules"] and len(endpoints) == len(set(endpoints)) == total["endpoints"], "Union counts differ.")
    require(set(cfg["source_files"]) == {module_path(m) for m in modules}, "Source coverage differs.")
    require(set(cfg["registry_files"]) == {"lean/registry.d/" + n + ".json" for n in projects}, "Registry coverage differs.")
    require(set(cfg["allowed_axioms"]) == {"Classical.choice", "Quot.sound", "propext"}, "Allowed-axiom policy differs.")
    require(set(cfg["support_files"]) == {
        "gate/gate.py", "gate/historical_cache.py", "gate/w20_accepted_cache.py",
        "gate/resource_monitor.py", "gate/bundle.py"}, "Reviewed helper coverage differs.")
    require(cfg["support_files"]["gate/w20_accepted_cache.py"]["sha256"]
            == "684e51cb4ca20e8c48f8aa9ceb04396e8a1997e1e9031ade20a593e1b3c41084",
            "Historical intake helper must remain byte-identical.")
    for name, pin in cfg["support_files"].items():

        require(isinstance(pin, dict), "Fill all reviewed support-file identities.")
        check_file(root / name, pin)
    old = cfg["accepted21"]
    require(old["source_commit"] == "2769d8645037f2d0a459ef804a2adb72b68ef66d" and old["run_id"] == 51570179554,
            "Accepted21 source/run differs from the reserved recovery gate.")
    require(re.fullmatch(r"[0-9a-f]{40}", old.get("receipt_commit") or ""), "Successful accepted21 receipt commit is missing.")
    require(isinstance(old.get("files"), dict) and set(old["files"]) == {
        "verification.json", "source_manifest.json", "cache-binding.json", "cohorts.json", "artifact.json", "artifact-source.json"},
        "Bind all six actual accepted21 evidence files.")
    require(isinstance(old.get("artifact_id"), int) and old["artifact_id"] > 0, "Accepted artifact ID is missing.")
    require(re.fullmatch(r"(?:sha256:)?[0-9a-f]{64}", old.get("artifact_digest") or ""), "Accepted artifact digest is missing.")
    require(re.fullmatch(r"[0-9a-f]{64}", old.get("archive_sha256") or ""), "Accepted archive digest is missing.")
    return cfg, root


def foundation_modules(cfg):
    return {m for n in cfg["foundation_projects"] for m in cfg["projects"][n]["modules"]}


def helper(root):
    return runpy.run_path(str(root / "gate/w20_accepted_cache.py"))


def baseline_guard(cfg):
    base = cfg["fresh_main_base"]
    require(git("merge-base", "--is-ancestor", base, "HEAD", check=False).returncode == 0, "Fresh main is not an ancestor.")
    require(git("merge-base", "--is-ancestor", cfg["source_stage_commit"], "HEAD", check=False).returncode == 0,
            "Reviewed source stage is not an ancestor.")

    missing49 = [p for p in cfg["required_baseline_files"] if "OuterThird49" in p and git_file(base, p) is None]
    require(not missing49, "Peer OuterThird49 is absent from fresh main: adding it requires an explicitly reviewed +2 modules/+1 project/+2 endpoints, outside the reviewed union. Missing: " + ", ".join(missing49))
    for path in cfg["protected_main_paths"]:
        before = git_file(base, path)
        now = Path(path).read_bytes() if Path(path).is_file() else None
        require(before == now, "Protected current-main input changed: " + path)
    for path, pin in cfg["required_baseline_files"].items():
        before = git_file(base, path)
        require(before is not None and digest(before) == pin["sha256"], "Required peer dependency differs in fresh main: " + path)
        check_file(path, pin)
    for prefix, expected in (("lean/P196", set(cfg["source_files"])), ("lean/registry.d", set(cfg["registry_files"]))):
        raw = git("diff", "--name-status", "--no-renames", base, "HEAD", "--", prefix).stdout.decode()
        rows = [line.split("\t") for line in raw.splitlines()]
        require(all(len(r) == 2 and r[0] == "A" for r in rows), "The gate must add files without altering existing " + prefix)
        require({r[1] for r in rows} == expected, "Actual source/registry delta differs from the exact selected scope: " + prefix)
        untracked = git("ls-files", "--others", "--exclude-standard", "--", prefix).stdout
        require(not untracked.strip(), "Untracked source/registry files alter canonical selection.")
    catalog = ast.parse(Path("tools/research_catalog.py").read_text())
    outputs = next(ast.literal_eval(n.value) for n in catalog.body if isinstance(n, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == "OUTPUTS" for t in n.targets))
    require(len(outputs) == 14 and {"docs/catalog/audits.json", "docs/catalog/endpoints.csv"} <= set(outputs),
            "Use the reviewed current 14-output catalog.")


def bootstrap():
    cfg, _ = settings()
    commits = {cfg["fresh_main_base"], cfg["source_stage_commit"], cfg["accepted21"]["source_commit"],
               cfg["accepted21"]["receipt_commit"], "4d4dd7f7a6b7310187c28fd19a79ecd81b584b27"}
    # Dated source_manifest variants also need their actual historical snapshots.
    def collect(value):
        if isinstance(value, dict):
            for key, item in value.items():
                if key in ("source_commit", "verified_source_commit") and isinstance(item, str) and re.fullmatch(r"[0-9a-f]{40}", item):
                    commits.add(item)
                collect(item)
        elif isinstance(value, list):
            for item in value:
                collect(item)
    for name in git("ls-files", "-z").stdout.decode().split("\0"):
        path = Path(name)
        if name and path.suffix == ".json" and "manifest" in path.name.lower():
            collect(read_json(path))
    for source in sorted(commits):
        if git("cat-file", "-e", source + "^{commit}", check=False).returncode != 0:
            subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", source], check=True)
    with Path(os.environ["GITHUB_ENV"]).open("a") as stream:
        for key, value in {"FRESH_MAIN_BASE": cfg["fresh_main_base"], "DOWNSTREAM_REPORT": cfg["output_report"]}.items():
            require("\n" not in value, "Invalid workflow environment value.")
            print(key + "=" + value, file=stream)


def source_guard():
    cfg, root = settings()
    baseline_guard(cfg)
    for path, pin in {**cfg["source_files"], **cfg["registry_files"], **cfg["pending_reports"]}.items():
        check_file(path, pin)
        require(git_file("HEAD", path) == Path(path).read_bytes(), "Staged source input differs from committed HEAD: " + path)
    for name, project in cfg["projects"].items():
        require(read_json("lean/registry.d/" + name + ".json") == {name: project}, "Selected registry differs: " + name)
    old = cfg["accepted21"]
    preserved = {}
    for name, pin in old["files"].items():
        path = old["report"] + "/" + name
        check_file(path, pin)
        require(git_file(old["receipt_commit"], path) == Path(path).read_bytes(), "Accepted evidence differs from its receipt commit: " + path)
        preserved[path] = pin["sha256"]
    api = helper(root)
    receipt, manifest, binding, record, artifact = api["evidence"]()
    require(receipt["source_commit"] == old["source_commit"], "Accepted source identity differs.")
    run = api["api"]("/repos/" + cfg["repository"] + "/actions/runs/" + str(old["run_id"]))
    require(run["status"] == "completed" and run["conclusion"] == "success", "Accepted21 recovery run is not completely successful.")
    require(run["head_sha"] == old["source_commit"] and run["run_attempt"] == old["run_attempt"]
            and run["head_branch"] == api["BRANCH"] and run["event"] == "push"
            and run["path"].split("@", 1)[0] == api["WORKFLOW"], "Accepted21 successful-run identity differs.")
    require(Path("lean/lean-toolchain").read_text().strip() == receipt["toolchain"], "Accepted21 toolchain differs.")
    require(sha("tools/verify.py") == receipt["verification_script_sha256"]
            and sha("tools/lean_source.py") == receipt["verification_support_sha256"]["lean_source.py"],
            "Accepted21 canonical verifier/support differs.")
    for path in ("lean/lean-toolchain", "lean/lakefile.toml", "lean/lakefile.lean", "lean/lake-manifest.json"):
        current = Path(path).read_bytes() if Path(path).is_file() else None
        require(git_file(old["source_commit"], path) == current, "Accepted21 build configuration differs: " + path)
    for key in ("source_commit", "run_id", "run_attempt", "artifact_id", "artifact_name", "artifact_digest", "archive_sha256"):
        require(record[key] == old[key], "Accepted artifact identity differs: " + key)
    require(binding["projects"] == cfg["historical_projects"], "Historical selected registry identities differ.")
    changed_historical_sources = []
    for path, pin in manifest["source_files"].items():
        historical_bytes = git_file(old["receipt_commit"], path)
        require(historical_bytes is not None and len(historical_bytes) == pin["bytes"]
                and digest(historical_bytes) == pin["sha256"], "Historical source snapshot differs: " + path)
        if cfg["source_files"][path]["sha256"] != pin["sha256"]:
            changed_historical_sources.append(path)
    require(changed_historical_sources == ["lean/P196/W20ScalarT240/PrefixWindow45.lean"],
            "Only the reviewed split facade may alter an earlier selected source.")
    for cohort in binding.get("cohorts", []):
        for kind in ("receipt", "manifest"):
            require(sha(cohort[kind]) == cohort[kind + "_sha256"], "Original cohort evidence differs.")
            preserved[cohort[kind]] = cohort[kind + "_sha256"]
    for path, value in binding.get("exports_sha256", {}).items():
        require(sha(path) == value, "Original direct Lean export differs: " + path)
        preserved[path] = value
    for peer in cfg["peer_receipts"]:
        check_file(peer["path"], peer)
        evidence = read_json(peer["path"])
        require(evidence["status"] == "passed" and not evidence["errors"], "Peer receipt is not accepted.")
        require(evidence["source_commit"] == peer["source_commit"] and set(evidence["requested_build_modules"]) == set(peer["modules"]), "Peer receipt scope differs.")
        require(set(evidence["endpoint_audits"][peer["project"]]["requested"]) == set(peer["endpoints"]), "Peer endpoints differ.")
        for module in peer["modules"]:
            require(evidence["source_modules_sha256"][module] == sha(module_path(module)), "Peer accepted source differs: " + module)
        preserved[peer["path"]] = peer["sha256"]
    spec = importlib.util.spec_from_file_location("gate_lean_source", "tools/lean_source.py")
    syntax = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(syntax)
    closure, todo = {}, sorted(module_name(p) for p in cfg["source_files"])
    while todo:
        module = todo.pop()
        if module in closure:
            continue
        path = module_path(module)
        current = Path(path).read_bytes()
        closure[module] = digest(current)
        for dependency in syntax.imports(current.decode()):
            dep_path = module_path(dependency)
            if Path(dep_path).is_file():
                todo.append(dependency)
            else:
                require(not dependency.startswith("P196."), "Missing local import: " + dependency)
    bound = {"schema": 2, "status": "source-bindings-checked-before-build", "source_commit": os.environ["GITHUB_SHA"],
             "main_base": cfg["fresh_main_base"], "source_stage_commit": cfg["source_stage_commit"],
             "modules": sorted(module_name(p) for p in cfg["source_files"]), "projects": cfg["projects"],
             "source_files": cfg["source_files"], "current_import_closure_sha256": closure,
             "historical21_module_keys": receipt["phases"]["kernel_replay"]["accepted_module_keys"],
             "historical21_provenance": old, "preserved_files_sha256": preserved,
             "changed_historical_selected_sources": changed_historical_sources,
             "historical_acceptance_transferred_to_changed_sources": False,
             "normal_main_workflow_unchanged": True, "unrelated_global_registry_equality_required": False}
    write_json(Path(os.environ["RUNNER_TEMP"], "w20-downstream-input-binding.json"), bound)
    print("Source gate: exact reviewed additions and endpoint union; historical evidence is not current acceptance.")


def cache_guard():
    cfg, root = settings()
    bound = read_json(Path(os.environ["RUNNER_TEMP"], "w20-downstream-input-binding.json"))
    intake = read_json(Path(os.environ["RUNNER_TEMP"], "w20-historical-intake.json"))
    old = cfg["accepted21"]
    identity = {**{k: old[k] for k in ("receipt_commit", "source_commit", "run_id", "run_attempt",
                                    "artifact_id", "archive_sha256")},
                "helper_sha256": sha(root / "gate/w20_accepted_cache.py")}
    require(intake["identity"] == identity and intake["current_source_commit"] == os.environ["GITHUB_SHA"],
            "Historical bootstrap belongs to different evidence or run source.")
    require(intake["status"] == "historical-artifact-bootstrap-verified"
            and intake["mode"] == "authenticated-historical-archive"
            and intake["canonical_reverification_required"] is True,
            "This retry must restore the immutable archive into a clean cache.")
    api = helper(root)
    ledger_path = Path("lean/.lake/kernel-replay-ok.json")
    require(ledger_path.is_file() and not ledger_path.is_symlink(), "Actual historical replay ledger is missing.")
    ledger = read_json(ledger_path)
    require(isinstance(ledger, dict), "Actual replay ledger has an invalid shape.")
    historical_keys = intake["verification"]["historical_accepted_keys"]
    require(len(historical_keys) == 21 and set(historical_keys) <= set(bound["modules"]),
            "Historical acceptance is not the exact original21 cohort.")
    toolchain = Path("lean/lean-toolchain").read_text().strip()
    inventory = {}
    for module in bound["modules"]:
        key = api["object_key"](module, toolchain)
        outputs = []
        for output_root in ("lean/.lake/build/lib/lean", "lean/.lake/build/ir"):
            stem = Path(output_root).joinpath(*module.split("."))
            outputs.extend(p.as_posix() for p in sorted(stem.parent.glob(stem.name + ".*")))
        if module in historical_keys:
            require(key == historical_keys[module] == ledger.get(module),
                    "Restored historical object/trace/actual-ledger differs: " + module)
            provenance = "authenticated-historical21-object"
        else:
            require(key is None and not outputs and module not in ledger,
                    "Unbound pending output or replay-ledger entry reached the clean retry: " + module)
            provenance = "no-prior-object-current-compilation-required"
        inventory[module] = {"actual_object_key": key, "actual_ledger_key": ledger.get(module),
                             "actual_object_and_ledger_match": key is not None and key == ledger.get(module),
                             "outputs": outputs, "provenance": provenance}
    bound["historical_bootstrap"] = intake
    bound["prebuild_actual_objects"] = inventory
    bound["prebuild_ledger_sha256"] = sha(ledger_path)
    bound["minimum_historical_reuse_required"] = 0
    bound["ledger_modified_by_guard"] = False
    bound["retry_resource_provenance"] = {
        "mode": cfg["retry_bootstrap"]["mode"],
        "mutable_cache_restored": False, "prior_failed_pending_objects_restored": False,
        "prior_failed_attempt": cfg["retry_bootstrap"]["prior_failed_attempt"],
        "current_object_cost_basis": "actual-current-object-compile-plus-replay",
        "historical_acceptance_transferred_to_changed_sources": False,
        "prior_lost_object_costs_preserved_separately": True,
    }
    write_json(Path(os.environ["RUNNER_TEMP"], "w20-downstream-input-binding.json"), bound)
    print("Clean immutable historical bootstrap recorded; every pending output requires current compilation.")


def report():
    cfg, root = settings()
    baseline_guard(cfg)
    bound = read_json(Path(os.environ["RUNNER_TEMP"], "w20-downstream-input-binding.json"))
    raw = Path(os.environ["RUNNER_TEMP"], "w20-downstream-verification.json")
    receipt = read_json(raw)
    require(receipt["status"] == "passed" and receipt["mode"] == "changed" and not receipt["errors"], "Canonical verification did not pass.")
    require(receipt["source_commit"] == os.environ["GITHUB_SHA"] and receipt["base"] == cfg["fresh_main_base"], "Canonical source/base differs.")
    require(set(receipt["requested_build_modules"]) == set(bound["modules"]) and set(receipt["requested_audit_projects"]) == set(cfg["projects"]), "Canonical selection differs.")
    require(set(receipt["allowed_axioms"]) == set(cfg["allowed_axioms"]), "Canonical axiom policy differs.")
    require(receipt["verification_script_sha256"] == sha("tools/verify.py") and receipt["verification_support_sha256"]["lean_source.py"] == sha("tools/lean_source.py"), "Canonical tool identity differs.")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(receipt["phases"][phase]["status"] == "passed" and not receipt["phases"][phase].get("errors", []), "Canonical phase did not pass: " + phase)
    build, replay, axioms = (receipt["phases"][p] for p in ("build", "kernel_replay", "axioms"))
    resources_path = Path(os.environ["RUNNER_TEMP"], "w20-resource-monitor.json")
    resources = read_json(resources_path)
    require(resources["status"] == "passed" and resources["canonical_returncode"] == 0
            and resources["violations"] == [], "Per-file resource supervision did not pass.")
    require(resources["source_commit"] == os.environ["GITHUB_SHA"]
            and resources["invocation_limit_seconds"] == 1200
            and resources["module_limit_seconds"] == 1200
            and resources["memory_limit_bytes"] == 6442450944, "Resource accounting identity or limits differ.")
    expected_command = ["python3", "tools/verify.py", "--changed", cfg["fresh_main_base"],
                        "--report-json", str(raw)]
    require(resources["command"] == expected_command, "Resource supervisor wrapped a different command.")
    require(all(isinstance(seconds, (int, float)) and 0 <= seconds <= 1200
                for seconds in resources["module_totals_seconds"].values()),
            "A module exceeded cumulative compilation plus replay wall time.")
    require(resources["monitor_sha256"] == sha(root / "gate/resource_monitor.py")
            and resources["canonical_verifier_sha256"] == sha("tools/verify.py"),
            "Resource receipt code binding differs.")
    require(resources["worker_environment"] == {
        "LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1",
        "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"},
        "Resource worker contract differs.")
    require(resources["replay_ledger_modified_by_monitor"] is False,
            "Resource monitor may not alter replay acceptance.")
    bound["resource_monitor_sha256"] = sha(root / "gate/resource_monitor.py")
    bound["resource_receipt_sha256"] = sha(resources_path)
    require(build["selected_module_count"] == cfg["counts"]["total"]["modules"] and build["returncode"] == 0, "Canonical build coverage differs.")
    require(replay["module_count"] == cfg["counts"]["total"]["modules"] and replay["incomplete_count"] == 0 and replay["accepted_unchanged_count"] + replay["requested_replay_count"] == cfg["counts"]["total"]["modules"], "Canonical replay coverage differs.")
    require(set(replay["accepted_module_keys"]) == set(bound["modules"]), "Canonical accepted-key coverage differs.")
    require(axioms["endpoint_entries_checked"] == cfg["counts"]["total"]["endpoints"] and set(receipt["endpoint_audits"]) == set(cfg["projects"]), "Canonical endpoint coverage differs.")
    api = helper(root)
    ledger = read_json("lean/.lake/kernel-replay-ok.json")
    for module, key in replay["accepted_module_keys"].items():
        require(ledger.get(module) == key == api["object_key"](module, receipt["toolchain"]), "Actual post-gate object/trace/ledger identity differs: " + module)
    provenance = bound["retry_resource_provenance"]
    require(provenance["mode"] == cfg["retry_bootstrap"]["mode"]
            and provenance["mutable_cache_restored"] is False
            and provenance["prior_failed_pending_objects_restored"] is False,
            "Current resource costs are not bound to the clean retry.")
    prior_keys = bound["historical_bootstrap"]["verification"]["historical_accepted_keys"]
    bound["current_object_resource_costs"] = {
        module: {
            "actual_accepted_key": key,
            "historical_accepted_key": prior_keys.get(module),
            "same_as_authenticated_historical_key": key == prior_keys.get(module),
            "recognized_current_compile_replay_seconds": resources["module_totals_seconds"].get(module, 0),
            "cost_basis": "actual-current-object-compile-plus-replay",
            "lost_prior_attempt_compile_seconds_added": False,
        } for module, key in replay["accepted_module_keys"].items()
    }
    for path, pin in cfg["source_files"].items():
        check_file(path, pin)
        require(receipt["source_modules_sha256"][module_name(path)] == pin["sha256"], "Receipt source differs: " + path)
    for name, project in cfg["projects"].items():
        check_file("lean/registry.d/" + name + ".json", cfg["registry_files"]["lean/registry.d/" + name + ".json"])
        audit = receipt["endpoint_audits"][name]
        require(set(audit["requested"]) == set(audit["observed_axioms"]) == set(project["endpoints"]), "Endpoint correspondence differs: " + name)
        require(all(set(xs) <= set(cfg["allowed_axioms"]) for xs in audit["observed_axioms"].values()), "Unexpected axiom: " + name)
    tree = {"modules": receipt["source_modules_sha256"], "registry": receipt["registry_sha256"], "toolchain": receipt["toolchain"]}
    require(digest(json.dumps(tree, sort_keys=True).encode()) == receipt["source_tree_sha256"], "Canonical current-tree fingerprint is inconsistent.")
    for path, value in bound["preserved_files_sha256"].items():
        require(sha(path) == value, "Accepted prior receipt/export changed: " + path)
    out = Path(cfg["output_report"])
    out.mkdir(parents=True, exist_ok=True)
    (out / "verification.json").write_bytes(raw.read_bytes())
    (out / "resource-monitor.json").write_bytes(resources_path.read_bytes())
    write_json(out / "source_manifest.json", {"source_commit": receipt["source_commit"], "base_commit": receipt["base"], "source_files": cfg["source_files"]})
    write_json(out / "cache-binding.json", bound)
    write_json(out / "cohorts.json", {"historical21": cfg["accepted21"], "revised_foundation_projects": cfg["foundation_projects"], "pending_projects": cfg["pending_projects"], "counts": cfg["counts"]})
    start, end = "<!-- w20-downstream-integration:start -->", "<!-- w20-downstream-integration:end -->"
    for name in cfg["projects"]:
        path = Path("reports", name + ".md")
        text = path.read_text()
        require(len(re.findall(r"^Status:", text, flags=re.M)) == 1, "Preserve exactly one report Status line: " + name)
        if name in cfg["pending_projects"]:
            text = re.sub(r"^Status:.*$", "Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.", text, count=1, flags=re.M)
        if start in text:
            require(end in text, "Incomplete prior integration report block.")
            before, rest = text.split(start, 1)
            _, after = rest.split(end, 1)
            text = before.rstrip() + "\n" + after.lstrip("\n")
        block = (start + "\n\n## Canonical downstream integration\n\nVerification: source `" + receipt["source_commit"]
                 + "` against main `" + receipt["base"] + "` passed the unchanged canonical gate for " + str(cfg["counts"]["total"]["modules"]) + " selected modules, "
                 + str(cfg["counts"]["total"]["projects"]) + " groups and " + str(cfg["counts"]["total"]["endpoints"]) + " endpoints. "
                 + str(replay["accepted_unchanged_count"]) + " modules reused exact actual saved keys; " + str(replay["requested_replay_count"])
                 + " received fresh official replay. Historical cache bootstrap did not transfer acceptance to changed split sources. Individual recognized compilation/replay invocations and their cumulative per-module wall time satisfied the1200-second resource guard, under one worker and6GiB virtual memory. The lower-level Terminal53 Profile statements retain their explicit premises; the separate Caps endpoints consume accepted OuterSecond53 to discharge the terminal premise. All registered hypotheses remain explicit. No cap witness or P196 resolution is asserted.\n\n"
                 + "[Canonical receipt](research/W20DownstreamIntegration/verification.json) · [Source manifest](research/W20DownstreamIntegration/source_manifest.json) · [Actual cache binding](research/W20DownstreamIntegration/cache-binding.json)\n\n" + end + "\n")
        path.write_text(text.rstrip() + "\n\n" + block)
    print("Exact canonical union accepted; historical evidence preserved and per-file resource guard passed.")


def artifact_record():
    cfg, _ = settings()
    out = Path(cfg["output_report"])
    source = read_json(out / "artifact-source.json")
    require(os.environ["ACCEPTED_ARTIFACT_ID"].isdigit(), "Immutable artifact upload did not return an ID.")
    record = {"schema": 1, "repository": cfg["repository"], "workflow": cfg["workflow"],
              "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
              "source_commit": os.environ["GITHUB_SHA"], "artifact_name": source["artifact_name"],
              "artifact_id": int(os.environ["ACCEPTED_ARTIFACT_ID"]), "artifact_url": os.environ["ACCEPTED_ARTIFACT_URL"],
              "artifact_digest": os.environ["ACCEPTED_ARTIFACT_DIGEST"], "archive_sha256": source["archive_sha256"]}
    write_json(out / "artifact.json", record)


if __name__ == "__main__":
    commands = {"bootstrap": bootstrap, "sources": source_guard, "cache": cache_guard, "report": report, "artifact-record": artifact_record}
    require(len(sys.argv) == 2 and sys.argv[1] in commands, "usage: gate.py bootstrap|sources|cache|report|artifact-record")
    commands[sys.argv[1]]()
