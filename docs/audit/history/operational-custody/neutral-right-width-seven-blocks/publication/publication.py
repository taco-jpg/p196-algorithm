"""Data-only publication of already accepted RIGHT7 Block99 and Block98 source and original evidence.

No compiler, kernel replay, mathematical query, artifact download or archive
extraction is invoked. The complete original payload is already Git-pinned.
Only this temporary branch may be pushed; main requires a separate lease.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUT = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "13b-right7-blocks01-canonical-publication01"
BINDING = HERE / "DATA_BINDING.json"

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

def logged(command, label):
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / "MAINTENANCE.log").open("ab") as stream:
        stream.write(("\n[" + label + "] " + " ".join(command) + "\n").encode())
        stream.flush()
        subprocess.run(command, cwd=ROOT, check=True, stdout=stream,
                       stderr=subprocess.STDOUT)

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

def validate_original_gate(spec):
    gate = spec["original_gate"]
    report = json.loads((ROOT / gate["report_path"]).read_text())
    wrapper = json.loads((ROOT / gate["wrapper_path"]).read_text())
    require(wrapper.get("status") == "PASS" and wrapper.get("exit_code") == 0,
            "original wrapper did not pass")
    require(report.get("status") == "passed" and report.get("mode") == "changed",
            "original changed-source gate did not pass")
    require(report.get("base") == gate["base"], "wrong original verification base")
    require(report.get("source_commit") == gate["source_commit"], "wrong original gate head")
    require(report.get("errors") == [], "original verifier errors")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report.get("phases", {}).get(phase, {}).get("status") == "passed",
                "incomplete original phase: " + phase)
    require(set(spec["target_modules"]) <= set(report["requested_build_modules"]),
            "new module omitted from original gate")
    require(set(report["requested_build_modules"]) <= set(spec["source_closure"]),
            "unexpected original build closure")
    require(report["phases"]["kernel_replay"] == gate["kernel_replay"],
            "original replay record changed")
    registry = json.loads((ROOT / spec["registry_path"]).read_text())
    require(set(report["requested_audit_projects"]) == set(registry),
            "original project selection differs")
    for module, pin in spec["source_closure"].items():
        require(report["source_modules_sha256"].get(module) == pin["sha256"],
                "original source mismatch: " + module)
        require(digest(ROOT / pin["path"]) == pin["sha256"],
                "canonical source changed: " + module)
    require(len(wrapper["objects"]) == 4 and
            set(wrapper["objects"]) == set(spec["target_modules"]),
            "original exported target set mismatch")
    for module, obj in wrapper["objects"].items():
        expected = gate["objects"][module]
        require(obj["object_exists"] and obj["object_bytes"] > 0,
                "original object missing: " + module)
        require(obj["source_sha256"] == spec["source_closure"][module]["sha256"],
                "original object source differs")
        require(obj["object_sha256"] == expected["sha256"] and
                obj["object_bytes"] == expected["bytes"], "object record differs")
        require(digest(ROOT / expected["path"]) == obj["object_sha256"] and
                (ROOT / expected["path"]).stat().st_size == obj["object_bytes"],
                "preserved original object bytes differ")
    total = 0
    for name, entry in registry.items():
        endpoints = entry["endpoints"]
        audit = report["endpoint_audits"][name]
        require(audit["requested"] == endpoints, "original endpoint contract differs")
        for endpoint in endpoints:
            require(endpoint in audit["observed_axioms"], "missing original endpoint")
            require(set(audit["observed_axioms"][endpoint]) <=
                    {"propext", "Classical.choice", "Quot.sound"}, "forbidden axiom")
        total += len(endpoints)
    require(total == 16, "RIGHT7 Block99 and Block98 endpoint count differs")
    require(digest(ROOT / gate["report_path"]) == wrapper["official_report_sha256"],
            "original report digest differs")
    require(digest(ROOT / gate["log_path"]) == wrapper["log_sha256"],
            "original verifier log digest differs")
    require(wrapper["cpu_affinity"] and len(wrapper["cpu_affinity"]) == 1,
            "original CPU affinity differs")
    require(wrapper["virtual_memory_limit_bytes"] == 8589934592 and
            wrapper["per_process_cpu_limit_seconds"] == 1200 and
            wrapper["per_native_process_wall_limit_seconds"] == 1210 and
            wrapper["whole_gate_wall_limit_seconds"] == 19500,
            "original protected limits differ")
    watchdog = json.loads((ROOT / gate["watchdog_path"]).read_text())
    require(watchdog["exceeded"] is None and watchdog["observation_error"] is None,
            "original watchdog did not complete normally")
    proof = json.loads((ROOT / spec["final_proof_path"]).read_text())
    require(proof.get("status") == spec["final_proof_status"],
            "final original-byte proof status differs")
    archive = spec["original_archive"]
    require(digest(ROOT / archive["path"]) == archive["sha256"] and
            (ROOT / archive["path"]).stat().st_size == archive["bytes"],
            "original ZIP bytes differ")
    return report, wrapper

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
            "activation may add only reviewed peer and intent metadata")
    for ancestor in (spec["base"], spec["original_gate"]["source_commit"]):
        subprocess.run(["git", "merge-base", "--is-ancestor", ancestor, "HEAD"],
                       cwd=ROOT, check=True)
    remote = git("ls-remote", "--heads", "origin", "refs/heads/main")
    require(remote.split()[0] == spec["base"], "main advanced before publication")
    names = []
    for row in git("diff", "--name-status", "--no-renames",
                   spec["base"], "HEAD", "--").splitlines():
        status, name = row.split("\t", 1)
        require(status == "A", "existing canonical file changed: " + name)
        names.append(name)
    require(set(names) == set(plan["candidate_paths"]) |
            set(plan["activation_metadata_paths"]), "unexpected candidate path set")
    common = plan["original_common_base"]
    subprocess.run(["git", "merge-base", "--is-ancestor", common, spec["base"]],
                   cwd=ROOT, check=True)
    original_added = {}
    for row in git("diff", "--name-status", "--no-renames", common,
                   spec["original_gate"]["source_commit"], "--").splitlines():
        status, name = row.split("\t", 1)
        require(status == "A", "unqualified original source-tree delta: " + name)
        original_added[name] = git("rev-parse",
                                  spec["original_gate"]["source_commit"] + ":" + name)
    require(original_added == plan["original_successful_added_blobs"],
            "original successful source-tree identities differ")
    # Only these exact metadata representations may differ from the old gate tree.
    # Every old byte remains present under its pinned .record alias.
    expected_metadata_paths = {
        "research/checkpoints/13b-neutral-right-width7-blocks01-recovery/MANIFEST.json",
        "research/checkpoints/13b-neutral-right-width7-blocks01-recovery/source_packet/block98/COPY_MANIFEST.json",
        "research/checkpoints/13b-neutral-right-width7-blocks01-recovery/source_packet/block98/original/ACTUAL_MANIFEST.json",
        "research/checkpoints/13b-neutral-right-width7-blocks01-recovery/source_packet/block99/MANIFEST.json",
        "research/checkpoints/13b-neutral-right-width7-blocks01-recovery/source_packet/block99/original/ACTUAL_MANIFEST.json",
    }
    representations = plan["metadata_representation_exceptions"]
    require(set(representations) == expected_metadata_paths,
            "metadata representation exception set differs")
    for name, blob in original_added.items():
        if name not in representations:
            require(git("rev-parse", "HEAD:" + name) == blob,
                    "original successful addition changed: " + name)
            continue
        item = representations[name]
        require(item["original_git_blob_sha1"] == blob,
                "metadata original identity differs: " + name)
        preserved = item["preserved_original_path"]
        require(preserved in plan["data_publication_paths"] and
                git("rev-parse", "HEAD:" + preserved) == blob,
                "original metadata bytes not preserved: " + name)
        require(digest(ROOT / name) == item["replacement_sha256"] and
                (ROOT / name).stat().st_size == item["replacement_bytes"],
                "metadata replacement bytes differ: " + name)
    require(expected_metadata_paths <= set(original_added),
            "metadata exception outside the original source-tree additions")
    require(set(plan["candidate_paths"]) == set(original_added) |
            set(plan["data_publication_paths"]),
            "candidate must preserve the exact original additions and reviewed data")
    require(not git("status", "--porcelain"), "preflight checkout must be clean")
    report, wrapper = validate_original_gate(spec)
    OUT.mkdir(parents=True, exist_ok=True)
    BINDING.write_bytes(json_bytes({
        "schema": "p196-right7-blocks01-canonical-data-binding-v1",
        "status": "EXACT_ACCEPTED_SOURCE_AND_ORIGINAL_EVIDENCE_BOUND",
        "publication_source_commit": os.environ["GITHUB_SHA"],
        "original_gate_source_commit": spec["original_gate"]["source_commit"],
        "original_gate_run": spec["original_gate"]["run_id"],
        "base": spec["base"], "inputs_sha256": os.environ["INPUTS_SHA256"],
        "final_proof_sha256": digest(ROOT / spec["final_proof_path"]),
        "new_modules": spec["target_modules"], "source_closure": len(spec["source_closure"]),
        "original_wrapper_seconds": wrapper["seconds"],
        "original_member_count": spec["original_member_count"],
        "new_compiler_invocations": 0, "new_kernel_replays": 0,
        "new_queries": 0, "new_artifact_transfers": 0, "new_archive_member_passes": 0,
        "main_ref_updated": False, "P196_verdict": "UNRESOLVED",
    }))

def maintain():
    load_inputs()
    require(BINDING.is_file(), "source and original evidence binding required")
    for name, args in (
        ("catalog-write", ["tools/research_catalog.py", "--write"]),
        ("catalog-check", ["tools/research_catalog.py", "--check"]),
        ("references", ["tools/check_references.py", "--check"]),
        ("checkpoints", ["tools/audit_checkpoints.py", "--check"]),
        ("preservation", ["tools/audit_preservation.py", "--check"]),
    ):
        logged([sys.executable, *args], name)
    (OUT / "MAINTENANCE_PASS.json").write_bytes(json_bytes({
        "status": "PASS_ALL_FIVE_UNCHANGED_MAINTENANCE_COMMANDS",
        "head": os.environ["GITHUB_SHA"],
        "inputs_sha256": os.environ["INPUTS_SHA256"],
    }))

def publish():
    spec, plan = load_inputs()
    require(json.loads((OUT / "MAINTENANCE_PASS.json").read_text()) == {
        "status": "PASS_ALL_FIVE_UNCHANGED_MAINTENANCE_COMMANDS",
        "head": os.environ["GITHUB_SHA"],
        "inputs_sha256": os.environ["INPUTS_SHA256"]}, "maintenance not completed")
    binding = json.loads(BINDING.read_text())
    require(binding["publication_source_commit"] == os.environ["GITHUB_SHA"] and
            binding["inputs_sha256"] == os.environ["INPUTS_SHA256"],
            "stale original-evidence binding")
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    allowed = set(OUTPUTS) | {str(BINDING.relative_to(ROOT))}
    changed = set(filter(None, git("diff", "--name-only", "--no-renames", "-z", "HEAD").split("\0")))
    changed.update(filter(None, git("ls-files", "--others", "--exclude-standard", "-z").split("\0")))
    validate_allowed_delta(changed, allowed)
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
                    "Publish accepted RIGHT7 Block99 and Block98 evidence and canonical catalog"],
                   cwd=ROOT, check=True)
    head = git("rev-parse", "HEAD")
    subprocess.run(["git", "push", "origin", "HEAD:refs/heads/" + spec["branch"]],
                   cwd=ROOT, check=True)
    receipt = {"status": "PUBLISHED_CHECKED_TEMPORARY_BRANCH_ONLY",
               "branch": spec["branch"], "expected_parent": os.environ["GITHUB_SHA"],
               "published_commit": head, "staged_paths": sorted(staged),
               "force_push": False, "main_ref_updated": False,
               "new_mathematical_execution": 0, "new_original_transfer": 0}
    (OUT / "TEMPORARY_PUBLICATION.json").write_bytes(json_bytes(receipt))
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    {"preflight": preflight, "maintain": maintain, "publish": publish}[sys.argv[1]]()
