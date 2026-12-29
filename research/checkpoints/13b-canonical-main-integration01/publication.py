"""Publish a source-pinned canonical integration to its temporary CI branch.

The sole mathematical execution is the unchanged run_verification.py step.
This file validates inputs, runs repository maintenance, preserves its actual
evidence, and commits only reviewed paths plus research_catalog.OUTPUTS.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ACTUAL = HERE / "actual"
OUT = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "13b-canonical-main-integration01"
FIXED_RECORDS = (
    "verification.json", "verification.log", "wrapper_receipt.json",
    "native_process_watchdog.json", "input_check.json",
    "ORIGINAL_OBJECTS.json", "CANONICAL_INTEGRATION_RESULT.json", "ACTUAL_MANIFEST.json",
)

def require(value, message):
    if not value:
        raise RuntimeError(message)

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()

def validate_context(event, env, branch):
    require(env.get("GITHUB_EVENT_NAME") == "push", "push event required")
    require(env.get("GITHUB_RUN_ATTEMPT") == "1", "run attempt must be 1")
    require(env.get("GITHUB_REF") == "refs/heads/" + branch, "wrong temporary branch")
    require(event.get("created") is True, "branch-creation push required")
    require(event.get("before") == "0" * 40, "creation before-SHA required")
    require(event.get("deleted") is False, "deleted ref forbidden")
    require(event.get("after") == env.get("GITHUB_SHA"), "event/head mismatch")
    require(re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")), "invalid head")

def validate_allowed_delta(paths, allowed):
    require(set(paths) <= set(allowed), "unreviewed changed paths: " +
            repr(sorted(set(paths) - set(allowed))))

def load_inputs():
    raw = (HERE / "inputs.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == os.environ["INPUTS_SHA256"],
            "effective job-level input digest mismatch")
    spec = json.loads(raw)
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    validate_context(event, os.environ, spec["branch"])
    require(git("rev-parse", "HEAD") == os.environ["GITHUB_SHA"],
            "checkout changed after activation")
    for rel, expected in {**spec["file_sha256"],
                          **spec["unchanged_policy_sha256"]}.items():
        require(digest(ROOT / rel) == expected, "input changed: " + rel)
    plan = json.loads((HERE / "SOURCE_PLAN.json").read_text())
    return spec, plan

def preflight():
    spec, plan = load_inputs()
    intent = json.loads((HERE / "ACTIVATION_INTENT.json").read_text())
    require(intent["inputs_sha256"] == os.environ["INPUTS_SHA256"],
            "activation/input mismatch")
    require(digest(ROOT / plan["workflow_path"]) == intent["workflow_sha256"],
            "activation/workflow mismatch")
    for rel, expected in intent["peer_files"].items():
        require(digest(ROOT / rel) == expected, "peer identity mismatch: " + rel)
    candidate = intent["candidate_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", candidate), "invalid candidate commit")
    delta = set(filter(None, git("diff", "--name-only", "--no-renames",
                                candidate, "HEAD", "--").splitlines()))
    require(delta == set(plan["activation_metadata_paths"]),
            "activation must add only the exact peer and intent metadata")
    subprocess.run(["git", "merge-base", "--is-ancestor", spec["base"], "HEAD"],
                   cwd=ROOT, check=True)
    remote = git("ls-remote", "--heads", "origin", "refs/heads/main")
    require(remote.split()[0] == spec["base"], "main advanced before first gate")
    rows = git("diff", "--name-status", "--no-renames", spec["base"], "HEAD", "--")
    names = []
    for row in rows.splitlines():
        status, name = row.split("\t", 1)
        require(status == "A", "existing canonical file changed: " + name)
        names.append(name)
    require(set(names) == set(plan["candidate_paths"]) |
            set(plan["activation_metadata_paths"]), "unexpected candidate path set")
    require(not git("status", "--porcelain"), "preflight checkout must be clean")
    from check_inputs import run_check
    run_check()
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "PREFLIGHT.json").write_bytes(json_bytes({
        "status": "PASS_INPUT_AND_ACTIVATION_ONLY", "head": os.environ["GITHUB_SHA"],
        "base": spec["base"], "added_paths": sorted(names),
        "new_lean_sources": len(spec["new_lean_sources"]),
        "precise_imports": len(spec["source_closure"]),
        "main_unchanged_before_gate": True, "compiler_invocations": 0,
    }))

def logged(command, label):
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / "MAINTENANCE.log").open("ab") as stream:
        stream.write(("\n[" + label + "] " + " ".join(command) + "\n").encode())
        stream.flush()
        subprocess.run(command, cwd=ROOT, check=True, stdout=stream,
                       stderr=subprocess.STDOUT)

def maintain():
    load_inputs()
    for name, args in (
        ("catalog-write", ["tools/research_catalog.py", "--write"]),
        ("catalog-check", ["tools/research_catalog.py", "--check"]),
        ("references", ["tools/check_references.py", "--check"]),
        ("checkpoints", ["tools/audit_checkpoints.py", "--check"]),
        ("preservation", ["tools/audit_preservation.py", "--check"]),
    ):
        logged([sys.executable, *args], name)

def validate_report(report, wrapper, spec, projects):
    require(wrapper.get("status") == "PASS" and wrapper.get("exit_code") == 0,
            "canonical wrapper did not pass")
    require(report.get("status") == "passed" and report.get("mode") == "changed",
            "only a completed changed-source gate may be published")
    require(report.get("base") == spec["base"], "wrong verification base")
    require(report.get("source_commit") == os.environ["GITHUB_SHA"], "wrong gate head")
    require(report.get("errors") == [], "original verifier errors")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report.get("phases", {}).get(phase, {}).get("status") == "passed",
                "incomplete official phase: " + phase)
    require(set(spec["target_modules"]) <= set(report["requested_build_modules"]),
            "new module omitted from the official gate")
    require(set(report["requested_build_modules"]) <= set(spec["source_closure"]),
            "unexpected official build closure")
    require(set(report["requested_audit_projects"]) == set(projects),
            "unexpected endpoint project selection")
    for module, pin in spec["source_closure"].items():
        require(report["source_modules_sha256"].get(module) == pin["sha256"],
                "reported source mismatch: " + module)
    require(set(wrapper["objects"]) == set(spec["target_modules"]),
            "exported target set mismatch")
    for module, obj in wrapper["objects"].items():
        require(obj["object_exists"] and obj["object_bytes"] > 0,
                "missing object: " + module)
        require(obj["source_sha256"] == spec["source_closure"][module]["sha256"],
                "object source mismatch: " + module)
    for name, endpoints in projects.items():
        audit = report["endpoint_audits"][name]
        require(audit["requested"] == endpoints, "endpoint contract mismatch: " + name)
        for endpoint in endpoints:
            require(endpoint in audit["observed_axioms"], "missing endpoint: " + endpoint)
            require(set(audit["observed_axioms"][endpoint]) <=
                    {"propext", "Classical.choice", "Quot.sound"}, "forbidden axiom")
    require(wrapper["cpu_affinity"] and len(wrapper["cpu_affinity"]) == 1,
            "CPU affinity changed")
    require(wrapper["virtual_memory_limit_bytes"] == 8589934592 and
            wrapper["per_process_cpu_limit_seconds"] == 1200 and
            wrapper["per_native_process_wall_limit_seconds"] == 1210 and
            wrapper["whole_gate_wall_limit_seconds"] == 19500, "protected limits changed")

def seal():
    spec, plan = load_inputs()
    report = json.loads((OUT / "verification.json").read_text())
    wrapper = json.loads((OUT / "wrapper_receipt.json").read_text())
    projects = {}
    for rel in plan["registry_paths"]:
        for name, entry in json.loads((ROOT / rel).read_text()).items():
            projects[name] = entry["endpoints"]
    validate_report(report, wrapper, spec, projects)
    require(digest(OUT / "verification.json") == wrapper["official_report_sha256"],
            "original report digest mismatch")
    require(digest(OUT / "verification.log") == wrapper["log_sha256"],
            "original log digest mismatch")
    watchdog = json.loads((OUT / "native_process_watchdog.json").read_text())
    require(watchdog["exceeded"] is None and watchdog["observation_error"] is None,
            "watchdog did not complete normally")
    ACTUAL.mkdir(parents=True, exist_ok=True)
    records = []
    for name in FIXED_RECORDS[:5]:
        source = OUT / name
        shutil.copyfile(source, ACTUAL / name)
        records.append({"path": str((ACTUAL / name).relative_to(ROOT)),
                        "sha256": digest(source), "bytes": source.stat().st_size})
    objects = {}
    for module, obj in sorted(wrapper["objects"].items()):
        source = OUT / "objects" / Path(*module.split(".")).with_suffix(".olean")
        require(digest(source) == obj["object_sha256"] and
                source.stat().st_size == obj["object_bytes"], "exported object bytes differ")
        dest = ACTUAL / "objects" / obj["object_sha256"]
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
        objects[module] = {**obj, "path": str(dest.relative_to(ROOT))}
    (ACTUAL / "ORIGINAL_OBJECTS.json").write_bytes(json_bytes(objects))
    (ACTUAL / "CANONICAL_INTEGRATION_RESULT.json").write_bytes(json_bytes({
        "schema": "p196-canonical-main-integration-actual-v1",
        "status": "PASS_CHANGED_ONLY_CANONICAL_INTEGRATION",
        "verification_source_commit": os.environ["GITHUB_SHA"], "base": spec["base"],
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": 1,
        "new_source_count": len(spec["new_lean_sources"]),
        "source_closure_count": len(spec["source_closure"]),
        "actual_requested_build_modules": report["requested_build_modules"],
        "actual_requested_projects": report["requested_audit_projects"],
        "actual_kernel_replay": report["phases"]["kernel_replay"],
        "actual_endpoint_audits": report["endpoint_audits"],
        "original_text_records": records, "object_records": objects,
        "wrapper_seconds": wrapper["seconds"],
        "prior_proofs": plan["prior_proofs"],
        "main_dependency_retained": plan["main_dependency_retained"],
        "source_changes_after_gate": 0, "raw_queries_repeated": 0,
        "RIGHT6_Data40_Closed_selected": False,
        "main_publication": "PENDING_SEPARATE_EXPECTED_SHA_REF_UPDATE",
        "P196_verdict": "UNRESOLVED",
    }))

    files = {}
    for name in FIXED_RECORDS:
        if name == "ACTUAL_MANIFEST.json":
            continue
        source = ACTUAL / name
        files[name] = {"sha256": digest(source), "bytes": source.stat().st_size}
    for obj in objects.values():
        source = ROOT / obj["path"]
        files[str(source.relative_to(ACTUAL))] = {
            "sha256": digest(source), "bytes": source.stat().st_size}
    (ACTUAL / "ACTUAL_MANIFEST.json").write_bytes(json_bytes({
        "schema": "p196-canonical-integration-evidence-file-map-v1",
        "files": files, "verification_source_commit": os.environ["GITHUB_SHA"],
        "scope": "Original text records and exact exported target objects from this integration."
    }))

def publish():
    spec, plan = load_inputs()
    result = json.loads((ACTUAL / "CANONICAL_INTEGRATION_RESULT.json").read_text())
    require(result["status"] == "PASS_CHANGED_ONLY_CANONICAL_INTEGRATION",
            "missing successful integration result")
    require(result["verification_source_commit"] == os.environ["GITHUB_SHA"],
            "stale integration result")
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    objects = json.loads((ACTUAL / "ORIGINAL_OBJECTS.json").read_text())
    actual_paths = [str((ACTUAL / name).relative_to(ROOT)) for name in FIXED_RECORDS]
    actual_paths += [obj["path"] for obj in objects.values()]
    allowed = set(OUTPUTS) | set(actual_paths)
    changed = set(filter(None, git("diff", "--name-only", "--no-renames", "-z", "HEAD").split("\0")))
    changed.update(filter(None, git("ls-files", "--others", "--exclude-standard", "-z").split("\0")))
    validate_allowed_delta(changed, allowed)
    for obj in objects.values():
        require(digest(ROOT / obj["path"]) == obj["object_sha256"], "object changed before commit")
    remote = git("ls-remote", "--heads", "origin", "refs/heads/" + spec["branch"])
    require(remote.split()[0] == os.environ["GITHUB_SHA"], "temporary branch advanced")
    subprocess.run(["git", "config", "user.name", "github-actions[bot]"], cwd=ROOT, check=True)
    subprocess.run(["git", "config", "user.email",
                    "41898282+github-actions[bot]@users.noreply.github.com"], cwd=ROOT, check=True)
    subprocess.run(["git", "add", "--", *sorted(allowed)], cwd=ROOT, check=True)
    staged = set(filter(None, git("diff", "--cached", "--name-only", "-z").split("\0")))
    validate_allowed_delta(staged, allowed)
    require(staged, "no actual publication payload")
    subprocess.run(["git", "commit", "-m",
                    "Preserve canonical integration verification and regenerate catalog"],
                   cwd=ROOT, check=True)
    head = git("rev-parse", "HEAD")
    subprocess.run(["git", "push", "origin", "HEAD:refs/heads/" + spec["branch"]],
                   cwd=ROOT, check=True)
    receipt = {"status": "PUBLISHED_CHECKED_TEMPORARY_BRANCH_ONLY",
               "branch": spec["branch"], "expected_parent": os.environ["GITHUB_SHA"],
               "published_commit": head, "staged_paths": sorted(staged),
               "force_push": False, "main_ref_updated": False}
    (OUT / "TEMPORARY_PUBLICATION.json").write_bytes(json_bytes(receipt))
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    {"preflight": preflight, "maintain": maintain,
     "seal": seal, "publish": publish}[sys.argv[1]]()
