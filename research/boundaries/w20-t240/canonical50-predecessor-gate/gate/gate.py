"""Source-bound research gate. This script never writes a replay-ledger entry."""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import math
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
    require(re.fullmatch(r"[0-9a-f]{64}", os.environ["INPUTS_SHA256"])
            and digest(raw) == os.environ["INPUTS_SHA256"], "Reviewed gate-input bytes differ.")
    cfg = json.loads(raw)
    require(cfg["schema"] == "p196-w20-predecessor-gate-v1" and cfg["ready"] is True,
            "Bind original mathematical acceptance and separate successful maintenance recovery before activation.")
    require(cfg["repository"] == os.environ["GITHUB_REPOSITORY"]
            and cfg["branch"] == os.environ["GITHUB_REF_NAME"], "Repository or branch differs.")
    require(os.environ["GITHUB_WORKFLOW_REF"].split("@", 1)[0].endswith("/" + cfg["workflow"]),
            "Workflow identity differs.")
    require(cfg["gate_root"] == root.as_posix(), "Gate source location differs.")
    require(cfg["operating_limits"] == {
        "job_minutes": 120, "canonical_minutes": 100, "replay_budget_minutes": 80,
        "replay_batch_size": 1, "lean_threads": 1, "replay_jobs": 1,
        "virtual_memory_bytes": 6442450944, "per_invocation_wall_seconds": 1200,
        "per_module_compile_replay_wall_seconds": 1200}, "Reviewed operating bounds differ.")
    check_file(root / cfg["identity_file"]["path"], cfg["identity_file"])
    identity = read_json(root / cfg["identity_file"]["path"])
    require(re.fullmatch(r"w20-owned[0-9]+-source-identity-v1", identity["schema"]) is not None,
            "Unexpected source-identity schema.")
    for field in ("repository", "branch", "fresh_main_base", "source_files", "registry_files",
                  "projects", "required_baseline_files", "allowed_axioms", "counts",
                  "peer_receipts", "source_stage_commit", "current_import_closure_sha256",
                  "report_repair_files"):
        require(cfg[field] == identity[field], "Reviewed source identity differs: " + field)
    require(re.fullmatch(r"[0-9a-f]{40}", cfg["fresh_main_base"]), "Fresh-main pin is incomplete.")
    projects = cfg["projects"]
    require(set(cfg["foundation_projects"]).isdisjoint(cfg["pending_projects"])
            and set(projects) == set(cfg["foundation_projects"]) | set(cfg["pending_projects"]),
            "Project cohort coverage differs.")
    require(cfg["counts"]["total"] == {"modules": 50, "projects": 19, "endpoints": 133},
            "Reviewed total scope differs.")
    for names, counts in ((cfg["foundation_projects"], (13, 37, 105)),
                          (cfg["pending_projects"], (6, 13, 28))):
        modules = [m for name in names for m in projects[name]["modules"]]
        endpoints = [e for name in names for e in projects[name]["endpoints"]]
        require((len(names), len(modules), len(endpoints)) == counts
                and len(modules) == len(set(modules)) and len(endpoints) == len(set(endpoints)),
                "Source cohort or endpoint scope differs.")
    modules = [m for project in projects.values() for m in project["modules"]]
    endpoints = [e for project in projects.values() for e in project["endpoints"]]
    require(len(modules) == len(set(modules)) == 50
            and len(endpoints) == len(set(endpoints)) == 133, "Union scope differs.")
    require(set(cfg["source_files"]) == {module_path(m) for m in modules}
            and set(cfg["registry_files"]) == {"lean/registry.d/" + n + ".json" for n in projects},
            "Source or registry coverage differs.")
    require(set(cfg["allowed_axioms"]) == {"Classical.choice", "Quot.sound", "propext"},
            "Allowed axioms differ.")
    required_support = {"gate/gate.py", "gate/accepted37_cache.py", "gate/peer_objects.py",
                        "gate/resource_monitor.py", "gate/bundle.py",
                        "gate/dependency21_cache.py", "gate/historical21_cache.py",
                        "gate/paired37.py", "gate/generic_cache.py",
                        "gate/test_generic_cache.py", "gate/ports_cache.py",
                        "gate/test_ports_cache.py", "gate/partial_retry.py"}
    require(set(cfg["support_files"]) == required_support, "Reviewed support-file coverage differs.")
    for name, pin in cfg["support_files"].items():
        check_file(root / name, pin)
    require(cfg["support_files"]["gate/resource_monitor.py"]["sha256"]
            == "69cf9bc589657b925b7bc67b4f7c07aef7c128bf857cbda365f6f69638018f04",
            "Preserve the reviewed actual process monitor.")
    accepted = cfg["accepted37"]
    paired = cfg["accepted37_publication"]
    require(re.fullmatch(r"[0-9a-f]{40}", accepted.get("source_commit") or "")
            and re.fullmatch(r"[0-9a-f]{40}", paired.get("retained_commit") or ""),
            "Original mathematical source and permanent receipt pins are missing.")
    recovery = paired["recovery"]
    require(recovery["ready"] is True
            and re.fullmatch(r"[0-9a-f]{40}", recovery.get("source_commit") or "")
            and re.fullmatch(r"[0-9a-f]{40}", recovery.get("receipt_commit") or ""),
            "Separate successful maintenance recovery is not yet bound.")
    require(isinstance(accepted.get("artifact_id"), int) and accepted["artifact_id"] > 0
            and isinstance(accepted.get("run_id"), int) and accepted["run_id"] > 0,
            "Original mathematical run/artifact identity is missing.")
    require(re.fullmatch(r"(?:sha256:)?[0-9a-f]{64}", accepted.get("artifact_digest") or "")
            and re.fullmatch(r"[0-9a-f]{64}", accepted.get("archive_sha256") or ""),
            "Accepted37 artifact digests are missing.")
    require(set(accepted["modules"]) == foundation_modules(cfg)
            and set(accepted["projects"]) == set(cfg["foundation_projects"])
            and accepted["endpoint_count"] == 105, "Accepted37 scope differs.")
    require(set(accepted["files"]) == {
        "verification.json", "source_manifest.json", "cache-binding.json", "cohorts.json",
        "resource-monitor.json", "cache-files.json", "artifact-source.json", "artifact.json"},
        "Bind all eight actual accepted37 evidence files.")
    return cfg, root


def foundation_modules(cfg):
    return {m for n in cfg["foundation_projects"] for m in cfg["projects"][n]["modules"]}


def helper(root):
    return runpy.run_path(str(root / "gate/accepted37_cache.py"))


def paired_helper(root):
    return runpy.run_path(str(root / "gate/paired37.py"))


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
    recovery = cfg["accepted37_publication"]["recovery"]
    generic = cfg["generic"]
    commits = {cfg["fresh_main_base"], cfg["source_stage_commit"], cfg["accepted37"]["source_commit"],
               cfg["accepted37_publication"]["retained_commit"], recovery["source_commit"],
               recovery["receipt_commit"], cfg["dependency21"]["receipt_commit"],
               generic["source_commit"], generic["receipt_commit"], generic["retention_commit"],
               cfg["ports"]["source_commit"], cfg["ports"]["receipt_commit"],
               cfg["partial_retry"]["retention"]["commit"], cfg["partial_retry"]["source_commit"],
               "4d4dd7f7a6b7310187c28fd19a79ecd81b584b27",
               "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476"}
    # Match the current main workflow's pinned source_manifest discovery.
    # Embedded failed-run metadata may name commits retained only inside archives;
    # those fields are not remote source prerequisites for the checkpoint audit.
    for name in git("ls-files", "-z").stdout.decode().split("\0"):
        path = Path(name)
        if not name or path.name != "source_manifest.json":
            continue
        manifest = read_json(path)
        source = manifest.get("verified_source_commit") or manifest.get("source_commit")
        if source is None:
            continue
        require(isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source),
                "Invalid pinned source commit in " + name)
        commits.add(source)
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
    for path, pin in {**cfg["source_files"], **cfg["registry_files"],
                      **cfg["pending_reports"], **cfg["report_repair_files"]}.items():
        check_file(path, pin)
        require(git_file("HEAD", path) == Path(path).read_bytes(), "Staged source input differs from committed HEAD: " + path)
    for name, project in cfg["projects"].items():
        require(read_json("lean/registry.d/" + name + ".json") == {name: project}, "Selected registry differs: " + name)
    log_path = str(root / cfg["ports"]["job_log"]["path"])
    check_file(log_path, cfg["ports"]["job_log"])
    require(git_file("HEAD", log_path) == Path(log_path).read_bytes(),
            "Original Ports resource log differs from committed source evidence.")
    old = cfg["accepted37"]
    paired = paired_helper(root)
    # The unchanged old helper's whole-run-success plan is not called.
    paired["materialize_original"]()
    provenance = paired["provenance"]()
    require(provenance["status"] == "paired-mathematical-and-maintenance-provenance-authenticated"
            and provenance["original_run"]["conclusion"] == "failure"
            and provenance["original_run"]["mathematical_stages"] == "success",
            "Original mathematical acceptance and separate maintenance recovery differ.")
    preserved = {}
    for name, pin in old["files"].items():
        path = old["report"] + "/" + name
        check_file(path, pin)
        historical = cfg["accepted37_publication"]["retained_root"] + "/" + name
        require(git_file(cfg["accepted37_publication"]["retained_commit"], historical)
                == Path(path).read_bytes(),
                "Original mathematical evidence differs from its permanent retained bytes: " + path)
        preserved[path] = pin["sha256"]
    api = helper(root)
    receipt, manifest, binding, record, artifact = api["evidence"]()
    require(provenance["accepted_module_keys"]
            == receipt["phases"]["kernel_replay"]["accepted_module_keys"],
            "Paired provenance and original actual accepted keys differ.")
    require(Path("lean/lean-toolchain").read_text().strip() == receipt["toolchain"],
            "Accepted37 toolchain differs.")
    require(sha("tools/verify.py") == receipt["verification_script_sha256"]
            and sha("tools/lean_source.py") == receipt["verification_support_sha256"]["lean_source.py"],
            "Accepted37 canonical verifier/support differs.")
    for path in ("lean/lean-toolchain", "lean/lakefile.toml", "lean/lakefile.lean", "lean/lake-manifest.json"):
        current = Path(path).read_bytes() if Path(path).is_file() else None
        require(git_file(old["source_commit"], path) == current, "Accepted37 build configuration differs: " + path)
    require(binding["projects"] == {n: cfg["projects"][n] for n in cfg["foundation_projects"]},
            "Accepted37 selected registry identities differ.")
    require(set(manifest["source_files"]) == {module_path(m) for m in foundation_modules(cfg)},
            "Accepted37 source coverage differs.")
    for path, pin in manifest["source_files"].items():
        check_file(path, pin)
        require(pin["sha256"] == cfg["source_files"][path]["sha256"],
                "An accepted37 selected source changed: " + path)
    for module, fingerprint in binding["current_import_closure_sha256"].items():
        require(sha(module_path(module)) == fingerprint,
                "An accepted37 imported source changed: " + module)
    for path, fingerprint in binding["preserved_files_sha256"].items():
        require(sha(path) == fingerprint, "Original accepted receipt/export changed: " + path)
        preserved[path] = fingerprint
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
    require(closure == cfg["current_import_closure_sha256"],
            "Actual import closure differs from the reviewed complete source identity.")
    peer_report = "reports/research/W20ScalarT240OuterJoint53To61"
    peer_original = read_json(peer_report + "/verification.json")
    require(set(peer_original["requested_build_modules"]) == {
        "P196.W20ScalarT240.OuterJoint53To61", "P196.W20ScalarT240.OuterJoint53To61Finite"},
        "Peer joint scope differs.")
    for name in ("accepted-objects.tar.gz", "accepted-objects.hashes.json", "integration-verification.json"):
        path = peer_report + "/" + name
        require(git_file(cfg["fresh_main_base"], path) == Path(path).read_bytes(),
                "Permanent peer object evidence changed: " + path)
        preserved[path] = sha(path)
    bound = {"schema": 3, "status": "source-bindings-checked-before-build",
             "source_commit": os.environ["GITHUB_SHA"], "main_base": cfg["fresh_main_base"],
             "source_stage_commit": cfg["source_stage_commit"],
             "modules": sorted(module_name(p) for p in cfg["source_files"]),
             "projects": cfg["projects"], "source_files": cfg["source_files"],
             "current_import_closure_sha256": closure,
             "accepted37_module_keys": receipt["phases"]["kernel_replay"]["accepted_module_keys"],
             "accepted37_provenance": old, "accepted37_paired_provenance": provenance,
             "generic_provenance": cfg["generic"], "ports_provenance": cfg["ports"],
             "preserved_files_sha256": preserved,
             "unchanged_peer_module_keys": peer_original["phases"]["kernel_replay"]["accepted_module_keys"],
             "normal_main_workflow_unchanged": True, "unrelated_global_registry_equality_required": False,
             "no_acceptance_synthesized_from_receipts": True}
    write_json(Path(os.environ["RUNNER_TEMP"], "w20-downstream-input-binding.json"), bound)
    print("Source gate: exact accepted37 preservation plus thirteen additional selected modules and twenty-eight endpoints.")


def bind_ports_intake(cfg, root, bound, ledger, api, toolchain, generic):
    path = Path(os.environ["RUNNER_TEMP"], "w20-ports-cache-intake.json")
    intake = read_json(path)
    pins = cfg["ports"]
    modules = set(pins["modules"])
    require(intake["schema"] == "p196-selective-ports-intake-v1"
            and intake["status"] == "passed"
            and intake["source_commit"] == os.environ["GITHUB_SHA"]
            and intake["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and intake["helper_sha256"] == sha(root / "gate/ports_cache.py")
            and set(intake["modules"]) == modules,
            "Selective Ports intake identity differs.")
    require(intake["reuse_mode"] == "RECEIPT_AUTHENTICATED_REUSE"
            and intake["archived_ledger_available"] is False
            and intake["compiler_or_checker_executed"] is False
            and intake["combined_canonical_acceptance_claimed"] is False
            and intake["canonical_verifier_unchanged"] is True
            and intake["original_maintenance_failure_preserved"] is True
            and intake["archived_member_count_verified"] == 13
            and intake["archived_data_member_count_verified"] == 12
            and intake["archived_metadata_member_count_verified"] == 1
            and intake["installed_member_count"] == 6,
            "Ports receipt-origin reuse must remain distinct from an archived-ledger restoration.")
    require(intake["historical_source_commit"] == pins["source_commit"]
            and intake["receipt_commit"] == pins["receipt_commit"]
            and intake["original_receipt"] == pins["receipt"]
            and intake["original_archive"] == pins["archive"]
            and intake["accepted_module_keys"] == pins["accepted_module_keys"],
            "Ports original acceptance evidence differs.")
    original = intake["original_run"]
    require(original["run_id"] == pins["run_id"]
            and original["run_attempt"] == pins["run_attempt"]
            and original["job_id"] == pins["job_id"]
            and original["source_commit"] == pins["source_commit"]
            and original["conclusion"] == "failure"
            and original["mathematical_stages"] == "success"
            and original["later_maintenance"] == "failure",
            "Preserve the original Ports mathematical success and later maintenance failure.")
    source = intake["source_binding"]
    require(source["source_commit"] == os.environ["GITHUB_SHA"]
            and source["toolchain"] == toolchain
            and source["final_project"] == pins["final_project"]
            and source["final_endpoints"] == pins["final_endpoints"]
            and modules <= set(source["import_closure_sha256"])
            and all(cfg["current_import_closure_sha256"].get(m) == h
                    for m, h in source["import_closure_sha256"].items()),
            "Ports current source and import binding differs.")
    installation = intake["installation"]
    expected_outputs = {"lean/.lake/build/lib/lean/" + m.replace(".", "/") + suffix
                        for m in modules for suffix in (".olean", ".ilean", ".trace")}
    require(set(installation["outputs"]) == expected_outputs
            and installation["archived_ledger_available"] is False
            and installation["accepted_pairs_copied_from_original_canonical_receipt"]
                == pins["accepted_module_keys"]
            and generic["installation"]["ledger_before_sha256"]
                == installation["ledger_after_sha256"],
            "Ports must precede the last selective Generic ledger merge.")
    generic_added = (generic["installation"]["ledger_entries_after"]
                     - generic["installation"]["ledger_entries_before"])
    require(generic_added in (0, 1), "Generic changed more than its single entry.")
    after_ports = dict(ledger)
    if generic_added:
        after_ports.pop(cfg["generic"]["module"])
    unrelated = {m: k for m, k in after_ports.items() if m not in modules}
    require(installation["ledger_entries_after"] == len(after_ports)
            and installation["unrelated_entries_preserved"] == len(unrelated)
            and installation["unrelated_entries_sha256"]
                == digest((json.dumps(unrelated, indent=2, sort_keys=True) + "\n").encode()),
            "Ports selective merge did not preserve its observed unrelated entries.")
    require(set(intake["objects"]) == set(intake["prior_resource"]) == modules
            and modules.isdisjoint(bound["prior_object_resources"]),
            "Ports object or prior-resource coverage differs.")
    for index, module in enumerate(pins["modules"]):
        key = pins["accepted_module_keys"][module]
        obj = intake["objects"][module]
        stem = Path("lean/.lake/build/lib/lean", *module.split("."))
        require(key == obj["accepted_key"] == ledger.get(module)
                == api["object_key"](module, toolchain),
                "Previously accepted Ports object key changed: " + module)
        for suffix in (".olean", ".ilean", ".trace"):
            check_file(str(stem) + suffix, obj[suffix])
        prior = intake["prior_resource"][module]
        rp = prior["resource_receipt_pin"]
        expected_rp = {**pins["job_log"], "path": str(root / pins["job_log"]["path"]),
                       "source_commit": pins["source_commit"],
                       "receipt_commit": pins["receipt_commit"],
                       "run_id": pins["run_id"], "job_id": pins["job_id"]}
        require({k: v for k, v in rp.items() if k != "canonical_window_seconds"} == expected_rp
                and isinstance(rp["canonical_window_seconds"], (int, float))
                and 0 < rp["canonical_window_seconds"] < 15,
                "Ports conservative resource bound lost its original complete log binding.")
        check_file(root / pins["job_log"]["path"], pins["job_log"])
        require(prior["module"] == module and prior["accepted_key"] == key
                and prior["olean_sha256"] == obj[".olean"]["sha256"]
                and prior["trace_sha256"] == obj[".trace"]["sha256"]
                and prior["compile_replay_seconds"]
                    == pins["resource"]["compile_replay_upper_seconds"][module]
                and prior["cost_kind"] == "conservative_upper_bound_not_an_exact_per_module_measurement"
                and prior["build_elapsed_reported_seconds"] == pins["resource"]["build_elapsed_reported"][index]
                and prior["build_peak_rss_kib"] == pins["resource"]["build_peak_rss_kib"][index]
                and prior["per_module_replay_seconds"] is None
                and prior["per_module_replay_peak_rss_bytes"] is None
                and prior["original_virtual_memory_limit_bytes"] == 8589934592,
                "Ports prior resource must retain its conservative cost and original eight-GiB limit.")
        bound["prior_object_resources"][module] = prior
    fixture_path = Path(os.environ["RUNNER_TEMP"], "w20-ports-cache-fixtures.json")
    fixtures = read_json(fixture_path)
    require(fixtures["schema"] == "p196-ports-python-fixtures-v1"
            and fixtures["status"] == "passed" and fixtures["tests_run"] == 23
            and fixtures["source_commit"] == os.environ["GITHUB_SHA"]
            and fixtures["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and fixtures["helper_sha256"] == sha(root / "gate/ports_cache.py")
            and fixtures["test_source_sha256"] == sha(root / "gate/test_ports_cache.py")
            and fixtures["fixture_log_sha256"]
                == sha(Path(os.environ["RUNNER_TEMP"], "w20-ports-cache-fixtures.log"))
            and fixtures["compiler_or_checker_executed"] is False
            and fixtures["live_cache_or_ledger_modified"] is False,
            "All twenty-three bounded Python fixtures must pass before canonical compilation.")
    bound["ports_receipt_authenticated_intake"] = intake
    bound["ports_receipt_authenticated_intake_sha256"] = sha(path)
    bound["ports_accepted_module_keys"] = pins["accepted_module_keys"]
    bound["ports_python_fixtures"] = fixtures
    bound["ports_python_fixtures_sha256"] = sha(fixture_path)



def bind_partial_retry(cfg, root, bound, ledger, api, toolchain):
    """Bind actual unaccepted outputs without creating an accepted ledger entry."""
    pins = cfg["partial_retry"]
    temp = Path(os.environ["RUNNER_TEMP"])
    path = temp / pins["receipt_name"]
    observed = read_json(path)
    require(observed["schema"] == "p196-unaccepted-partial-retry-receipt-v1"
            and observed["status"] == "UNACCEPTED_PARTIAL_OUTPUTS_RESTORED"
            and observed["source_commit"] == os.environ["GITHUB_SHA"]
            and observed["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and observed["helper_sha256"] == sha(root / "gate/partial_retry.py"),
            "Partial-output intake identity differs.")
    require(observed["original_source_commit"] == pins["source_commit"]
            and observed["original_run_id"] == pins["run_id"]
            and observed["original_job_id"] == pins["job_id"]
            and observed["original_canonical_status"] == "failed"
            and observed["retention"] == pins["retention"]
            and observed["artifact_id"] == pins["artifact_id"]
            and observed["archive"] == pins["archive"]
            and observed["raw_evidence"] == pins["pins"],
            "Partial-output provenance differs from the retained failed attempt.")
    require(all(observed[field] is False for field in (
                "acceptance_inferred", "compiler_or_checker_executed",
                "archived_ledger_installed", "ledger_modified")),
            "Partial-output restoration may not create acceptance or write the ledger.")
    ledger_path = Path("lean/.lake/kernel-replay-ok.json")
    require(observed["ledger_before_sha256"] == observed["ledger_after_sha256"]
            == pins["ledger"]["sha256"] == sha(ledger_path)
            and observed["generic_receipt_sha256"] == bound["generic_selective_intake_sha256"]
            and observed["current_import_closure_sha256"] == cfg["current_import_closure_sha256"],
            "Partial restoration changed the actual ledger or current source binding.")
    prior_keys = dict(bound["accepted37_module_keys"])
    prior_keys.update(bound["ports_accepted_module_keys"])
    prior_keys[cfg["generic"]["module"]] = bound["generic_accepted_key"]
    require(observed["prior_selected_keys"] == prior_keys and len(prior_keys) == 40,
            "All forty prior accepted keys must remain exact.")
    available = set(cfg["current_import_closure_sha256"]) - set(pins["missing_modules"])
    require(observed["fresh_unreplayed"] == pins["fresh_unreplayed"]
            and observed["missing_modules"] == pins["missing_modules"]
            and len(pins["fresh_unreplayed"]) == 7 and len(pins["missing_modules"]) == 3
            and set(observed["objects"]) == set(observed["attempt_object_resources"]) == available
            and observed["restored_module_count"] == len(available) == 84
            and observed["restored_output_count"] == len(observed["outputs"]) == 588,
            "Exact restored, unreplayed and absent module coverage differs.")
    expected_outputs = set()
    for module in available:
        stem = module.replace(".", "/")
        expected_outputs.update(".lake/build/lib/lean/" + stem + suffix
                                for suffix in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"))
        expected_outputs.update(".lake/build/ir/" + stem + suffix
                                for suffix in (".c", ".c.hash"))
    require(set(observed["outputs"]) == expected_outputs
            and all(action in {"created", "replaced", "unchanged"}
                    for action in observed["outputs"].values()),
            "Partial installation touched an unexpected output.")
    resource_path = temp / "w20-partial-retry-resource.json"
    verification_path = temp / "w20-partial-retry-prior-verification.json"
    check_file(resource_path, pins["pins"]["evidence/w20-resource-monitor.json"])
    check_file(verification_path, pins["pins"]["evidence/w20-downstream-verification.json"])
    resource = read_json(resource_path)
    verification = read_json(verification_path)
    require(resource["source_commit"] == pins["source_commit"]
            and resource["status"] == "failed" and resource["violations"] == []
            and resource["canonical_returncode"] == 1
            and resource["memory_limit_bytes"] == 6442450944
            and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
            and verification["status"] == "failed"
            and verification["source_commit"] == pins["source_commit"]
            and verification["phases"]["build"]["status"] == "failed"
            and "kernel_replay" not in verification["phases"],
            "Keep the original failed pre-replay result and resources explicit.")
    for module in sorted(available):
        stem = Path("lean/.lake/build/lib/lean", *module.split("."))
        key = api["object_key"](module, toolchain)
        obj = observed["objects"][module]
        require(obj["actual_object_key"] == key
                and obj["actual_saved_ledger_key"] == ledger.get(module)
                and obj["accepted_by_failed_attempt"] is False
                and obj["olean_sha256"] == sha(str(stem) + ".olean")
                and obj["ilean_sha256"] == sha(str(stem) + ".ilean")
                and obj["trace_sha256"] == sha(str(stem) + ".trace"),
                "Restored actual object changed: " + module)
        seconds = resource["module_totals_seconds"].get(module, 0.0)
        require(type(seconds) in (int, float) and math.isfinite(seconds)
                and 0 <= seconds <= 1200, "Invalid observed attempt resource cost.")
        expected = {
            "actual_object_key": key, "olean_sha256": obj["olean_sha256"],
            "trace_sha256": obj["trace_sha256"], "same_object_attempt_seconds": seconds,
            "observed_in_failed_attempt": module in resource["module_totals_seconds"],
            "cost_kind": "observed_compile_replay_in_original_failed_attempt_only",
            "prior_acceptance_costs_replaced": False,
            "resource_source_sha256": pins["pins"]["evidence/w20-resource-monitor.json"]["sha256"],
            "provenance": {"source_commit": pins["source_commit"], "run_id": pins["run_id"],
                           "job_id": pins["job_id"], "artifact_id": pins["artifact_id"]}}
        require(observed["attempt_object_resources"][module] == expected,
                "An attempt resource record differs from its actual object or raw receipt: " + module)
        prior = bound["prior_object_resources"].get(module)
        previous = prior["compile_replay_seconds"] if prior else 0
        require(previous + seconds <= 1200,
                "Known prior plus restored-attempt time already exceeds the bound: " + module)
        require(not (prior and prior.get("earlier_historical_cost_unknown", False))
                or seconds == 0, "An unresolved historical object received an earlier new invocation.")
    for module in pins["fresh_unreplayed"]:
        require(module not in ledger and observed["objects"][module]["actual_object_key"] is not None,
                "A fresh compiled object still requires its first official replay: " + module)
    for module in pins["missing_modules"]:
        require(api["object_key"](module, toolchain) is None,
                "A missing failed-attempt module acquired an unbound output: " + module)
    require(observed["failed_attempt_costs_without_reusable_object"]
            == {m: resource["module_totals_seconds"].get(m, 0.0) for m in pins["missing_modules"]},
            "Failed costs without an emitted object must remain separate recorded history.")
    bound["partial_retry_intake"] = observed
    bound["partial_retry_intake_sha256"] = sha(path)
    bound["partial_retry_raw_resource_sha256"] = sha(resource_path)
    bound["partial_retry_raw_verification_sha256"] = sha(verification_path)
    bound["partial_attempt_object_resources"] = observed["attempt_object_resources"]
    bound["partial_failed_costs_without_reusable_object"] = observed["failed_attempt_costs_without_reusable_object"]
    bound["fresh_compiled_objects_require_first_official_replay"] = pins["fresh_unreplayed"]


def cache_guard():
    cfg, root = settings()
    bound = read_json(Path(os.environ["RUNNER_TEMP"], "w20-downstream-input-binding.json"))
    require(bound["source_commit"] == os.environ["GITHUB_SHA"], "Current source binding differs.")
    dependency_path = Path(os.environ["RUNNER_TEMP"], "w20-dependency21-intake.json")
    dependency = read_json(dependency_path)
    dependency_identity = {key: cfg["dependency21"][key] for key in (
        "receipt_commit", "source_commit", "run_id", "run_attempt",
        "artifact_id", "artifact_digest", "archive_sha256")}
    require(dependency["status"] == "immutable-historical21-dependencies-restored-no-current-acceptance"
            and dependency["current_source_commit"] == os.environ["GITHUB_SHA"]
            and dependency["identity"] == dependency_identity,
            "Immutable full-dependency bootstrap provenance differs.")
    require(dependency["mutable_cache_restored"] is False
            and dependency["actual_cache_moved_atomically"] is True
            and dependency["wrapper_changed_ledger_bytes"] is False
            and dependency["ledger_keys_synthesized_from_receipts"] is False
            and dependency["historical_verification"]["current_cohort_acceptance_claimed"] is False,
            "Dependency bootstrap may not synthesize current acceptance or ledger entries.")
    bound["immutable_dependency21_bootstrap"] = dependency
    bound["immutable_dependency21_bootstrap_sha256"] = sha(dependency_path)
    api = helper(root)
    receipt, _, _, _, _ = api["evidence"]()
    accepted = receipt["phases"]["kernel_replay"]["accepted_module_keys"]
    require(accepted == bound["accepted37_module_keys"], "Accepted37 binding changed.")
    paired_path = Path(os.environ["RUNNER_TEMP"], "w20-paired37-cache-intake.json")
    paired = read_json(paired_path)
    original = bound["accepted37_paired_provenance"]
    require(paired["status"] == "paired-accepted37-intake-complete",
            "Paired original-mathematics and maintenance intake did not complete.")
    require({k: v for k, v in paired.items() if k not in {"status", "actual_helper_intake"}}
            == {k: v for k, v in original.items() if k != "status"},
            "Paired intake provenance differs from the authenticated source binding.")
    actual_intake_path = Path(os.environ["RUNNER_TEMP"], "w20-accepted37-cache-intake.json")
    actual_intake = read_json(actual_intake_path)
    require(paired["actual_helper_intake"] == actual_intake
            and actual_intake["status"] == "accepted-artifact-intake-complete"
            and actual_intake["accepted_module_keys"] == accepted
            and actual_intake["source_commit"] == cfg["accepted37"]["source_commit"]
            and actual_intake["run_id"] == cfg["accepted37"]["run_id"]
            and actual_intake["artifact_id"] == cfg["accepted37"]["artifact_id"]
            and actual_intake["archive_sha256"] == cfg["accepted37"]["archive_sha256"]
            and actual_intake["canonical_verifier_unchanged"] is True,
            "Unchanged accepted37 helper intake evidence differs.")
    bound["accepted37_paired_intake"] = paired
    bound["accepted37_paired_intake_sha256"] = sha(paired_path)
    bound["prior_object_resources"] = paired["prior_resource"]
    require(set(bound["prior_object_resources"]) == foundation_modules(cfg),
            "Object-bound original37 resource coverage differs.")
    ledger_path = Path("lean/.lake/kernel-replay-ok.json")
    ledger = read_json(ledger_path) if ledger_path.is_file() else {}
    require(isinstance(ledger, dict), "Actual saved replay ledger has an invalid shape.")
    toolchain = Path("lean/lean-toolchain").read_text().strip()
    for module, key in accepted.items():
        require(key == ledger.get(module) == api["object_key"](module, toolchain),
                "Recover the exact accepted37 object and actual saved ledger before building: " + module)
    generic_path = Path(os.environ["RUNNER_TEMP"], "w20-generic-cache-intake.json")
    generic = read_json(generic_path)
    gp = cfg["generic"]
    gm = gp["module"]
    require(generic["schema"] == "p196-selective-generic-intake-v1"
            and generic["status"] == "passed" and generic["module"] == gm
            and generic["source_commit"] == os.environ["GITHUB_SHA"]
            and generic["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and generic["helper_sha256"] == sha(root / "gate/generic_cache.py"),
            "Selective Generic intake identity differs.")
    require(generic["compiler_or_checker_executed"] is False
            and generic["combined_canonical_acceptance_claimed"] is False
            and generic["temporary_registry_installed"] is False
            and generic["archived_member_count_verified"] == 50
            and generic["installed_member_count"] == 7,
            "Selective Generic intake scope differs.")
    require(generic["historical_source_commit"] == gp["source_commit"]
            and generic["receipt_commit"] == gp["receipt_commit"]
            and generic["retention_commit"] == gp["retention_commit"]
            and generic["historical_receipts"] == gp["receipts"],
            "Generic historical evidence differs.")
    source = generic["source_binding"]
    expected_sources = {module_path(m): cfg["current_import_closure_sha256"][m]
                        for m in [gm] + gp["dependency_modules"]}
    require(source["source_commit"] == os.environ["GITHUB_SHA"]
            and source["source_files"] == expected_sources
            and source["toolchain"] == toolchain
            and source["final_registry"] == {
                "path": "lean/registry.d/" + gp["final_project"] + ".json",
                "sha256": cfg["registry_files"]["lean/registry.d/" + gp["final_project"] + ".json"]["sha256"]},
            "Generic committed source or final registration binding differs.")
    require(set(generic["dependency_objects"]) == set(gp["dependency_modules"]),
            "Generic dependency object coverage differs.")
    for module, observed in generic["dependency_objects"].items():
        stem = Path("lean/.lake/build/lib/lean", *module.split("."))
        require(observed["actual_saved_ledger_key"] == ledger.get(module)
                == api["object_key"](module, toolchain)
                and observed["olean_sha256"] == sha(str(stem) + ".olean")
                and observed["ilean_sha256"] == sha(str(stem) + ".ilean")
                and observed["trace_sha256"] == sha(str(stem) + ".trace"),
                "Generic actual dependency object or ledger changed: " + module)
    installation = generic["installation"]
    require(installation["actual_archived_key"] == gp["accepted_key"]
            == ledger.get(gm) == api["object_key"](gm, toolchain)
            and installation["ledger_after_sha256"] == sha(ledger_path)
            and installation["ledger_entries_after"] == len(ledger),
            "Generic actual archived key or post-intake ledger differs.")
    other_entries = {m: key for m, key in ledger.items() if m != gm}
    require(installation["unrelated_entries_preserved"] == len(other_entries)
            and installation["unrelated_entries_sha256"]
            == digest((json.dumps(other_entries, indent=2, sort_keys=True) + "\n").encode()),
            "Generic selective merge did not preserve its observed unrelated entries.")
    resource_path = Path(os.environ["RUNNER_TEMP"]).resolve() / "w20-generic-cache-prior-resource.json"
    expected_pin = {"path": str(resource_path), **gp["receipts"]["resource.json"],
                    "source_commit": gp["source_commit"], "receipt_commit": gp["receipt_commit"],
                    "run_id": gp["run_id"], "job_id": gp["job_id"],
                    "monitor_sha256": gp["monitor_sha256"]}
    require(set(generic["prior_resource"]) == {gm}, "Generic prior-resource coverage differs.")
    prior = generic["prior_resource"][gm]
    require(set(prior) == {"module", "accepted_key", "olean_sha256", "trace_sha256",
                           "compile_replay_seconds", "resource_receipt_pin"}
            and prior["module"] == gm and prior["accepted_key"] == gp["accepted_key"]
            and prior["compile_replay_seconds"] == gp["compile_replay_seconds"]
            and prior["resource_receipt_pin"] == expected_pin,
            "Generic prior resource is not bound to the accepted object.")
    check_file(resource_path, expected_pin)
    require(gm not in bound["prior_object_resources"],
            "Generic resource was already counted in the original37 cohort.")
    bound["prior_object_resources"][gm] = prior
    bound["generic_selective_intake"] = generic
    bound["generic_selective_intake_sha256"] = sha(generic_path)
    bound["generic_accepted_key"] = gp["accepted_key"]
    bind_ports_intake(cfg, root, bound, ledger, api, toolchain, generic)
    peer = read_json(Path(os.environ["RUNNER_TEMP"], "w20-peer-joint-objects.json"))
    require(peer["status"] == "authenticated-peer-objects-restored-canonical-verification-required"
            and peer["current_source_commit"] == os.environ["GITHUB_SHA"]
            and peer["replay_ledger_modified"] is False and peer["no_key_synthesized_from_receipts"] is True,
            "Peer object restoration evidence differs.")
    require(set(peer["modules"]) == set(bound["unchanged_peer_module_keys"]), "Peer restored scope differs.")
    for module, key in bound["unchanged_peer_module_keys"].items():
        require(peer["modules"][module]["actual_object_key"] == key
                == api["object_key"](module, toolchain), "Authentic peer object differs: " + module)
        require(peer["modules"][module]["actual_saved_ledger_key"] == ledger.get(module),
                "Peer saved-ledger observation changed.")
    require(set(bound["prior_object_resources"]) == foundation_modules(cfg) | {gm} | set(cfg["ports"]["modules"]),
            "Accepted object-bound resource coverage differs.")
    for module, prior in bound["prior_object_resources"].items():
        stem = Path("lean/.lake/build/lib/lean", *module.split("."))
        require(prior["accepted_key"] == ledger.get(module)
                == api["object_key"](module, toolchain)
                and prior["olean_sha256"] == sha(str(stem) + ".olean")
                and prior["trace_sha256"] == sha(str(stem) + ".trace")
                and isinstance(prior["compile_replay_seconds"], (int, float))
                and 0 <= prior["compile_replay_seconds"] <= 1200,
                "Prior resource does not describe the installed actual object: " + module)
    bind_partial_retry(cfg, root, bound, ledger, api, toolchain)
    inventory = {}
    for module in bound["modules"]:
        key = api["object_key"](module, toolchain)
        inventory[module] = {"actual_object_key": key, "actual_ledger_key": ledger.get(module),
                             "actual_object_and_ledger_match": key is not None and key == ledger.get(module)}
    require(sum(item["actual_object_and_ledger_match"] for item in inventory.values()) == 40,
            "Exactly forty selected objects are accepted before this retry; ten still need replay.")
    bound["prebuild_actual_objects"] = inventory
    bound["prebuild_ledger_sha256"] = sha(ledger_path)
    bound["unchanged_peer_object_restoration"] = peer
    bound["minimum_unchanged_accepted37_keys"] = 37
    bound["minimum_unchanged_accepted_keys_including_generic_and_ports"] = 40
    bound["peer_modules_are_not_selected_replay_targets"] = True
    bound["ledger_modified_by_guard"] = False
    write_json(Path(os.environ["RUNNER_TEMP"], "w20-downstream-input-binding.json"), bound)
    print("All37 original keys, Generic and the two receipt-authenticated Ports keys match actual objects; distinct prior-resource provenance is preserved.")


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
    require(replay["accepted_unchanged_count"] == 40 and replay["requested_replay_count"] == 10,
            "Preserve forty prior accepted keys and perform the first official replay for all ten new modules.")
    require(replay["accepted_module_keys"].get(cfg["generic"]["module"])
            == bound["generic_accepted_key"] == cfg["generic"]["accepted_key"],
            "The independently accepted Generic object key changed.")
    for module, key in bound["ports_accepted_module_keys"].items():
        require(replay["accepted_module_keys"].get(module) == key
                == cfg["ports"]["accepted_module_keys"][module],
                "A previously accepted Ports object key changed: " + module)
    for module, key in bound["accepted37_module_keys"].items():
        require(replay["accepted_module_keys"].get(module) == key,
                "An accepted37 object key changed: " + module)
    for module, key in bound["unchanged_peer_module_keys"].items():
        require(api["object_key"](module, receipt["toolchain"]) == key,
                "An unselected peer object changed; explicitly verify that dependency before publication: " + module)
    require(sha(Path(os.environ["RUNNER_TEMP"], "w20-paired37-cache-intake.json"))
            == bound["accepted37_paired_intake_sha256"]
            and sha(Path(os.environ["RUNNER_TEMP"], "w20-generic-cache-intake.json"))
            == bound["generic_selective_intake_sha256"]
            and sha(Path(os.environ["RUNNER_TEMP"], "w20-ports-cache-intake.json"))
            == bound["ports_receipt_authenticated_intake_sha256"]
            and sha(Path(os.environ["RUNNER_TEMP"], "w20-ports-cache-fixtures.json"))
            == bound["ports_python_fixtures_sha256"],
            "Authenticated prior intake evidence changed during the gate.")
    partial_path = Path(os.environ["RUNNER_TEMP"], cfg["partial_retry"]["receipt_name"])
    require(sha(partial_path) == bound["partial_retry_intake_sha256"]
            and sha(Path(os.environ["RUNNER_TEMP"], "w20-partial-retry-resource.json"))
            == bound["partial_retry_raw_resource_sha256"]
            and sha(Path(os.environ["RUNNER_TEMP"], "w20-partial-retry-prior-verification.json"))
            == bound["partial_retry_raw_verification_sha256"],
            "Authenticated partial-attempt evidence changed during the canonical gate.")
    costs, dependency_costs = {}, {}
    resources_to_bind = set(replay["accepted_module_keys"]) | set(bound["partial_attempt_object_resources"])
    for module in sorted(resources_to_bind):
        key = api["object_key"](module, receipt["toolchain"])
        prior = bound["prior_object_resources"].get(module)
        attempt = bound["partial_attempt_object_resources"].get(module)
        seconds = resources["module_totals_seconds"].get(module, 0)
        previous = prior["compile_replay_seconds"] if prior else 0
        attempt_seconds = attempt["same_object_attempt_seconds"] if attempt else 0
        unknown = bool(prior and prior.get("earlier_historical_cost_unknown", False))
        stem = Path("lean/.lake/build/lib/lean", *module.split("."))
        if prior:
            require(prior["accepted_key"] == key
                    and prior["olean_sha256"] == sha(str(stem) + ".olean")
                    and prior["trace_sha256"] == sha(str(stem) + ".trace"),
                    "Historical resource was transferred to a different object: " + module)
        if attempt:
            require(attempt["actual_object_key"] == key
                    and attempt["olean_sha256"] == sha(str(stem) + ".olean")
                    and attempt["trace_sha256"] == sha(str(stem) + ".trace"),
                    "An unchanged restored object changed before official acceptance: " + module)
        require(previous + attempt_seconds + seconds <= 1200,
                "Known prior plus failed-attempt plus current compilation/replay time exceeds the bound: " + module)
        require(not unknown or (attempt_seconds == 0 and seconds == 0),
                "An object with unresolved earlier historical cost received a new invocation: " + module)
        observation = {
            "actual_object_key": key,
            "recognized_current_compile_replay_seconds": seconds,
            "authenticated_prior_compile_replay_seconds": previous,
            "authenticated_failed_attempt_same_object_seconds": attempt_seconds,
            "known_same_object_compile_replay_seconds": previous + attempt_seconds + seconds,
            "earlier_historical_cost_unknown": unknown,
            "prior_resource": prior, "partial_attempt_resource": attempt,
            "zero_lifetime_cost_inferred": False, "no_historical_cost_reset": True}
        if module in replay["accepted_module_keys"]:
            observation["actual_accepted_key"] = replay["accepted_module_keys"][module]
            costs[module] = observation
        else:
            observation["selected_for_current_replay"] = False
            dependency_costs[module] = observation
    bound["current_object_resource_costs"] = costs
    bound["unchanged_partial_dependency_resource_costs"] = dependency_costs
    bound["known_prior_plus_current_resource_bound_seconds"] = 1200
    bound["unknown_historical_cost_policy"] = "Exact object reuse only; no new invocation and no zero-lifetime-cost claim."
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
    write_json(out / "cohorts.json", {"accepted37": cfg["accepted37"],
               "accepted37_publication": cfg["accepted37_publication"], "generic": cfg["generic"],
               "ports": cfg["ports"], "partial_retry": cfg["partial_retry"],
               "preserved_projects": cfg["foundation_projects"],
               "new_projects": cfg["pending_projects"], "counts": cfg["counts"]})
    start, end = "<!-- w20-predecessor-integration:start -->", "<!-- w20-predecessor-integration:end -->"
    report_prefix = Path(cfg["output_report"]).relative_to("reports").as_posix()
    report_links = []
    for label, filename in (("Canonical receipt", "verification.json"),
                            ("Source manifest", "source_manifest.json"),
                            ("Actual cache binding", "cache-binding.json")):
        report_links.append("[" + label + "]" + "(" + report_prefix + "/" + filename + ")")
    for name in cfg["projects"]:
        path = Path("reports", name + ".md")
        text = path.read_text()
        if name in cfg["pending_projects"]:
            require(len(re.findall(r"^(?:Status:|UNCOMPILED:)", text, flags=re.M)) == 1,
                    "Pending report must have exactly one explicit status line: " + name)
            text = re.sub(r"^(?:Status:|UNCOMPILED:).*$", "Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.", text, count=1, flags=re.M)
            text = re.sub(r"^# Source-only:\s*", "# ", text, count=1, flags=re.I)
        require(len(re.findall(r"^Status:", text, flags=re.M)) == 1,
                "Preserve exactly one report Status line: " + name)
        if start in text:
            require(end in text, "Incomplete prior integration report block.")
            before, rest = text.split(start, 1)
            _, after = rest.split(end, 1)
            text = before.rstrip() + "\n" + after.lstrip("\n")
        block = (start + "\n\n## Canonical predecessor integration\n\nVerification: source `" + receipt["source_commit"]
                 + "` against main `" + receipt["base"] + "` passed the unchanged canonical gate for " + str(cfg["counts"]["total"]["modules"]) + " selected modules, "
                 + str(cfg["counts"]["total"]["projects"]) + " groups and " + str(cfg["counts"]["total"]["endpoints"]) + " endpoints. "
                 + str(replay["accepted_unchanged_count"]) + " modules reused exact previously accepted object keys; " + str(replay["requested_replay_count"])
                 + " received fresh official replay. The37 prior module keys remain byte-identical. Their original mathematical run remains a whole-run failure followed by a separately successful maintenance publication. Thirteen additional selected source modules supply the additional28 endpoints; the independently accepted MovingNineTail leaf is retained with its actual saved object, ledger and resource provenance. The two Ports modules retain the exact keys authenticated by their original passed canonical receipt and actual objects; their original serialized ledger was unavailable and is not claimed to have been archived. Their later maintenance failure remains explicit. Two unchanged peer dependencies retain their exact original accepted object keys; no replay-ledger entries were synthesized for them. Current recognized compilation/replay invocations ran under one worker and6GiB virtual memory. Known prior-plus-failed-attempt-plus-current per-module costs satisfied the1200-second resource bound. The exact failed run51629277338 remains failed; its seven compiled fresh objects were restored as unaccepted and received their first official replays here, while three missing objects were built after the two reviewed proof-body repairs. All84 matching restored object identities and their measured failed-attempt costs were retained. Costs from failed sources without reusable objects remain separate history. Ports prior costs are conservative32-second and17-second bounds from the original complete log; that historical run used an8GiB limit, and its exact per-module replay time and replay RSS remain unknown. Two historical exact-key reuses retain explicitly unresolved earlier cost and received no new invocation; no zero lifetime cost is claimed. The predecessor-five no16 endpoint retains its explicit fourth-coordinate lower-bound premise. The unconditional endpoints remain limited to their exact stated bounds. All registered hypotheses remain explicit. No cap witness or P196 resolution is asserted.\n\n"
                 + " · ".join(report_links) + "\n\n" + end + "\n")
        path.write_text(text.rstrip() + "\n\n" + block)
    print("Exact canonical predecessor union accepted; all40 prior selected keys and peer objects preserved; per-file resource guard passed.")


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
