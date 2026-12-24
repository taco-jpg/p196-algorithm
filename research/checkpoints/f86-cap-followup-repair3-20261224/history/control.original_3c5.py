#!/usr/bin/env python3
"""Verify one frozen source tree; main publication is a separate reviewed action."""
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
import traceback
from pathlib import Path

BASE = "6af02bcebfdca15e2b510bf74dcbf7957a4ff44b"
PRIOR = "e8f66b8817cb99941d1005ccbab8f1ccf58ed2c5"
PRIOR_TREE = "fc741bfd098e445158e281f9647052451cb58ea3"
BRANCH = "research/f86-cap-finite-6cbda452-20261224"
ROOT = "research/checkpoints/f86-cap-followup-repair3-20261224"
BOOTSTRAP = {".github/workflows/research-f86-cap-followup-gate.yml", ROOT + "/control.py", ROOT + "/intake.json"}
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
import research_catalog
GENERATED = set(research_catalog.OUTPUTS)
OUT = Path(os.environ["RUNNER_TEMP"]) / "f86-cap-followup-gate"
OUT.mkdir(exist_ok=True)
ROUND = OUT / "round_0001"
REPOSITORY = "taco-jpg/p196-algorithm"
BASE_INPUT_PINS = {
    "tools/verify.py": {
        "sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
        "bytes": 26746
    },
    "tools/lean_source.py": {
        "sha256": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
        "bytes": 2359
    },
    "lean/lean-toolchain": {
        "sha256": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
        "bytes": 25
    },
    "lean/lakefile.toml": {
        "sha256": "e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647",
        "bytes": 105
    },
    "AGENTS.md": {
        "sha256": "3791cfaa15295d0f3c3e833bb7d5cb3a8ee147ef45a1f1760ef84fa773d0ed0b",
        "bytes": 4678
    },
    ".github/workflows/verify.yml": {
        "sha256": "7696c35e1ee240ad5785dcc4ce819c5775050cac64bf0eecc38789ba27c5e559",
        "bytes": 4503
    },
    "tools/audit_checkpoints.py": {
        "sha256": "7d6d6d31238a009aff2cba25e7e21f24f971d8b8aea93d418f29a4d4c343f104",
        "bytes": 117008
    },
    "tools/research_catalog.py": {
        "sha256": "9131ca55f91475c8f12ba96b7ed8c08e6082c18617d40abb50545a504566512b",
        "bytes": 90983
    },
    "tools/check_references.py": {
        "sha256": "db33e519f5f519ef681ed8743c32716ca03a9c76128bbd7e62c9197e611a6c3e",
        "bytes": 14312
    },
    "tools/audit_preservation.py": {
        "sha256": "93f7256e2bbbea09271bf9154836438dce3a6a7ace3b7718ec089b5f080971db",
        "bytes": 5533
    },
    "tools/reference_audit_support.py": {
        "sha256": "c1412f1bf3f090395b0e063c24f0ff152db88d33c02fc2d03d57b6f7d6340934",
        "bytes": 28060
    },
    "tools/check_lean_evidence.py": {
        "sha256": "2589efb2139855ea8a2b6347b33a2285090d15ea3feaf5b72e337ca8c953eb71",
        "bytes": 2060
    }
}

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def paths(*args):
    return set(filter(None, subprocess.check_output(["git", *args]).decode().split("\0")))

def tree(ref):
    result = {}
    for row in subprocess.check_output(["git", "ls-tree", "-rz", ref]).split(b"\0"):
        if row:
            meta, path = row.split(b"\t", 1)
            result[path.decode()] = meta.decode()
    return result

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def write(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

def clean():
    subprocess.run(["git", "diff", "--exit-code"], check=True)
    subprocess.run(["git", "diff", "--cached", "--exit-code"], check=True)
    assert not git("ls-files", "--others", "--exclude-standard"), "Untracked source files exist."

def same(expected, actual, names, label):
    bad = [p for p in sorted(names) if expected.get(p) != actual.get(p)]
    if bad:
        raise RuntimeError(label + ": " + repr(bad[:40]))

def pinned_tools(intake):
    assert intake["base_input_pins"] == BASE_INPUT_PINS
    for p, expected in BASE_INPUT_PINS.items():
        raw = Path(p).read_bytes()
        assert sha(raw) == expected["sha256"] and len(raw) == expected["bytes"], p

def check_payload(intake):
    seen = set()
    for item in intake["payload"]:
        p = item["path"]
        assert p not in seen and p not in BOOTSTRAP and p not in GENERATED, p
        assert not p.startswith("/") and ".." not in Path(p).parts, p
        seen.add(p)
        raw = Path(p).read_bytes()
        assert sha(raw) == item["sha256"] and len(raw) == item["bytes"], p
    for p, expected in intake["source_modules"].items():
        assert p in seen and p.startswith("lean/P196/") and p.endswith(".lean"), p
        assert sha(Path(p).read_bytes()) == expected, p
    return seen

def bundle(directory, head, label):
    ref = "refs/heads/f86-followup-source-" + label
    subprocess.run(["git", "update-ref", ref, head], check=True)
    p = directory / "checked_source.bundle"
    subprocess.run(["git", "bundle", "create", str(p), ref, "^" + BASE], check=True)
    write(directory / "bundle_receipt.json", {"sha256": sha(p.read_bytes()),
          "bytes": p.stat().st_size, "prerequisite": BASE, "head": head,
          "local_ref_only": True, "remote_ref_write": False})

def restore_exact_historical_inputs(intake):
    before = (git("rev-parse", "HEAD"), git("rev-parse", "HEAD^{tree}"))
    found = {}
    module = ast.parse(Path("tools/audit_checkpoints.py").read_text())
    for node in module.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id in (
                    "HISTORICAL_TRANSPORT_BINDINGS", "HISTORICAL_CHECKPOINT_DOCUMENTS"):
                    found[target.id] = ast.literal_eval(node.value)
    assert set(found) == {"HISTORICAL_TRANSPORT_BINDINGS", "HISTORICAL_CHECKPOINT_DOCUMENTS"}
    required = {binding[field]
                for name, field in (("HISTORICAL_TRANSPORT_BINDINGS", "output_commit"),
                                    ("HISTORICAL_CHECKPOINT_DOCUMENTS", "source_commit"))
                for binding in found[name].values()}
    declared = {row["commit"] for row in intake["required_historical_commits"]}
    assert required == declared, (sorted(required), sorted(declared))
    rows = []
    for expected in intake["required_historical_commits"]:
        commit = expected["commit"]
        assert re.fullmatch(r"[0-9a-f]{40}", commit)
        available = subprocess.run(["git", "cat-file", "-e", commit + "^{commit}"],
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        if not available:
            subprocess.run(["git", "fetch", "--no-tags", "origin", commit], check=True)
        assert git("rev-parse", commit + "^{tree}") == expected["tree"], commit
        rows.append({"commit": commit, "tree": expected["tree"], "already_present": available})
    assert before == (git("rev-parse", "HEAD"), git("rev-parse", "HEAD^{tree}"))
    clean()
    write(ROUND / "historical_inputs_receipt.json", {"status": "EXACT_HISTORY_INPUTS_PRESENT",
          "rows": rows, "working_tree_rewritten": False, "auditor_unchanged": True})

def prepare(intake):
    ROUND.mkdir(exist_ok=False)
    initial = git("rev-parse", "HEAD")
    clean()
    pinned_tools(intake)
    payload_paths = check_payload(intake)
    assert initial == os.environ["GITHUB_SHA"]
    assert git("show", "-s", "--format=%P", initial) == PRIOR
    assert git("rev-parse", PRIOR + "^{tree}") == PRIOR_TREE
    subprocess.run(["git", "merge-base", "--is-ancestor", BASE, PRIOR], check=True)
    assert intake["prior_bootstrap"] == PRIOR and intake["prior_tree"] == PRIOR_TREE
    assert paths("diff", "--name-only", "-z", BASE, initial) == payload_paths | BOOTSTRAP
    initial_tree, base_tree = tree(initial), tree(BASE)
    changed_existing = {p for p in base_tree if base_tree[p] != initial_tree.get(p)}
    assert changed_existing == set(intake["allowed_existing_payload_changes"]) == set()
    same(base_tree, initial_tree, set(base_tree), "Existing base bytes or modes changed")
    assert set(initial_tree) - set(base_tree) == payload_paths | BOOTSTRAP
    prior_tree = tree(PRIOR)
    prior_changes = intake["allowed_prior_source_changes"]
    prior_controls = intake["allowed_prior_control_changes"]
    assert set(prior_controls) == {".github/workflows/research-f86-cap-followup-gate.yml"}
    changed_prior = {p for p in prior_tree if prior_tree[p] != initial_tree.get(p)}
    assert changed_prior == set(prior_changes) | set(prior_controls), "Unexpected existing prior-source or workflow change."
    assert not (set(prior_tree) - set(initial_tree)), "Prior paths deleted."
    for p, expected in prior_changes.items():
        assert p.startswith("lean/P196/") and p.endswith(".lean")
        old = subprocess.check_output(["git", "show", PRIOR + ":" + p])
        new = Path(p).read_bytes()
        assert sha(old) == expected["before_sha256"] and len(old) == expected["before_bytes"], p
        assert sha(new) == expected["after_sha256"] and len(new) == expected["after_bytes"], p
        preserved = Path(expected["preserved_original_path"]).read_bytes()
        assert preserved == old, p
    for p, expected in prior_controls.items():
        old = subprocess.check_output(["git", "show", PRIOR + ":" + p])
        new = Path(p).read_bytes()
        assert sha(old) == expected["before_sha256"] and len(old) == expected["before_bytes"], p
        assert sha(new) == expected["after_sha256"] and len(new) == expected["after_bytes"], p
        assert Path(expected["preserved_original_path"]).read_bytes() == old, p
    same(prior_tree, initial_tree, set(prior_tree) - set(prior_changes) - set(prior_controls),
         "Unlisted prior source, controls, workflow or evidence changed")
    declared_delta = set(intake["prior_delta_paths"])
    assert paths("diff", "--name-only", "-z", PRIOR, initial) == declared_delta
    assert declared_delta == (set(initial_tree) - set(prior_tree)) | set(prior_changes) | set(prior_controls)
    prior_failure = json.loads(Path(intake["prior_failure_outcome_path"]).read_bytes())
    assert prior_failure["status"] == "ACTUAL_PREBUILD_FAILURE_NO_OFFICIAL_ACCEPTANCE"
    assert prior_failure["bootstrap"] == PRIOR and prior_failure["run_id"] == 51668454905
    assert prior_failure["job_id"] == 159714608067 and prior_failure["exit_code"] == 1
    assert prior_failure["official_verifier_started"] is False
    assert prior_failure["official_kernel_replay_started"] is False
    assert prior_failure["acceptance_receipt_present"] is False
    assert prior_failure["accepted_object_export"] == "SKIPPED"
    prior_build = json.loads(Path(intake["prior_build_receipt_path"]).read_bytes())
    prior_log = Path(intake["prior_full_build_log_path"]).read_bytes()
    assert prior_build["source_commit"] == "5539a11b4a1ca8c3531825bc004470eea653bc56"
    assert prior_build["exit_code"] == 1 and prior_build["official_replay_performed_by_this_helper"] is False
    assert sha(prior_log) == prior_build["log_sha256"] and len(prior_log) == prior_build["log_bytes"]
    assert sha(Path(ROOT + "/control.py").read_bytes()) == intake["control_sha256"]
    assert sha(Path(".github/workflows/research-f86-cap-followup-gate.yml").read_bytes()) == intake["workflow_sha256"]
    bootstrap_dir = OUT / "bootstrap"
    bootstrap_dir.mkdir(exist_ok=False)
    write(bootstrap_dir / "source_receipt.json", {"status": "FROZEN_BOOTSTRAP_NOT_YET_VERIFIED",
          "bootstrap": initial, "base": BASE, "tree": git("rev-parse", "HEAD^{tree}"),
          "payload_paths": len(payload_paths), "publication_attempted": False})
    bundle(bootstrap_dir, initial, "bootstrap")
    maintenance = json.loads(Path(intake["maintenance_actual_outcome_path"]).read_bytes())
    assert maintenance["status"] == "PASS_ACTUAL_EXACT_HISTORY_RESTORATION_AND_UNCHANGED_MAINTENANCE"
    assert maintenance["source_commit"] == BASE
    assert maintenance["source_tree"] == git("rev-parse", BASE + "^{tree}")
    assert len(maintenance["checks"]) == 5 and all(row["exit_code"] == 0 for row in maintenance["checks"])
    assert maintenance["scope_limits"]["canonical_lean_verifier_invoked"] is False
    restore_exact_historical_inputs(intake)
    subprocess.run(["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"], check=True)
    subprocess.run(["python3", "calculation/new_structures/U44/test_alert_check.py"], check=True)
    subprocess.run(["python3", "tools/research_catalog.py", "--write"], check=True)
    subprocess.run(["git", "add", "--", *sorted(GENERATED)], check=True)
    assert not paths("diff", "--name-only", "--diff-filter=U", "-z")
    subprocess.run(["git", "diff", "--check"], check=True)
    staged = tree(git("write-tree"))
    same(initial_tree, staged, (set(initial_tree) | set(staged)) - GENERATED,
         "Noncatalog source, evidence or control bytes changed")
    assert paths("diff", "--cached", "--name-only", "-z") <= GENERATED
    check_payload(intake)
    pinned_tools(intake)
    for command in ("tools/research_catalog.py", "tools/check_references.py",
                    "tools/audit_checkpoints.py", "tools/audit_preservation.py"):
        subprocess.run(["python3", command, "--check"], check=True)
    subprocess.run(["git", "config", "user.name", "github-actions[bot]"], check=True)
    subprocess.run(["git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"], check=True)
    subprocess.run(["git", "commit", "--allow-empty", "-m",
                    "Prepare exact Soundness getD proof repair for unchanged canonical verification"], check=True)
    head = git("rev-parse", "HEAD")
    assert git("show", "-s", "--format=%P", head) == initial
    clean()
    receipt = {"status": "FIXED_SOURCE_PREPARED_GATE_NOT_YET_RUN", "round": 1,
               "bootstrap": initial, "base": BASE, "commit": head,
               "tree": git("rev-parse", "HEAD^{tree}"), "parents": [initial],
               "payload_paths": len(payload_paths), "source_module_count": len(intake["source_modules"]),
               "base_source_preserved": True, "main_read_or_merged_before_compile": False,
               "publication_attempted": False, "P196_resolved": False}
    write(ROUND / "source_receipt.json", receipt)
    bundle(ROUND, head, "prepared")
    print(json.dumps(receipt, sort_keys=True), flush=True)

def accept(intake):
    clean()
    pinned_tools(intake)
    check_payload(intake)
    receipt = json.loads((ROUND / "source_receipt.json").read_bytes())
    head = git("rev-parse", "HEAD")
    assert receipt["commit"] == head and receipt["tree"] == git("rev-parse", "HEAD^{tree}")
    assert receipt["bootstrap"] == os.environ["GITHUB_SHA"] and receipt["base"] == BASE
    build = json.loads((ROUND / "full_build_receipt.json").read_bytes())
    assert build["exit_code"] == 0 and build["source_commit"] == head
    build_raw = (ROUND / "full_build.log").read_bytes()
    assert sha(build_raw) == build["log_sha256"] and len(build_raw) == build["log_bytes"]
    p = ROUND / "verification.json"
    report = json.loads(p.read_bytes())
    assert report["status"] == "passed" and report["errors"] == []
    assert report["mode"] == "changed" and report["base"] == BASE and report["source_commit"] == head
    assert report["toolchain"] == "leanprover/lean4:v4.19.0"
    assert report["verification_script_sha256"] == intake["base_input_pins"]["tools/verify.py"]["sha256"]
    assert report["verification_support_sha256"]["lean_source.py"] == intake["base_input_pins"]["tools/lean_source.py"]["sha256"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert set(report["allowed_axioms"]) == allowed
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        assert report["phases"][phase]["status"] == "passed", phase
    replay = report["phases"]["kernel_replay"]
    assert replay["incomplete_count"] == 0
    own = {p[5:-5].replace("/", "."): digest for p, digest in intake["source_modules"].items()}
    assert set(build["modules"]) == set(own)
    for module, digest in own.items():
        assert report["source_modules_sha256"][module] == digest
        assert module in replay["accepted_module_keys"], module
    projects = {}
    for path in intake["registry_paths"]:
        projects.update(json.loads(Path(path).read_bytes()))
    audits = {}
    for name, project in projects.items():
        observed = report["endpoint_audits"][name]
        assert set(observed["requested"]) == set(project["endpoints"]) == set(observed["observed_axioms"])
        assert all(set(value) <= allowed for value in observed["observed_axioms"].values())
        audits[name] = observed
    source_material = {"modules": report["source_modules_sha256"],
                       "registry": report["registry_sha256"], "toolchain": report["toolchain"]}
    assert sha(json.dumps(source_material, sort_keys=True).encode()) == report["source_tree_sha256"]
    outcome = {"status": "ACTUAL_FIXED_SOURCE_CANONICAL_PASS_PUBLICATION_PENDING",
               "commit": head, "tree": receipt["tree"], "base": BASE, "bootstrap": receipt["bootstrap"],
               "verification_report_sha256": sha(p.read_bytes()), "verification_report_bytes": p.stat().st_size,
               "source_tree_sha256": report["source_tree_sha256"], "own_source_modules": own,
               "endpoint_audits": audits, "phases": report["phases"],
               "main_read_merged_or_written": False, "publication_attempted": False,
               "main_acceptance_claimed": False, "cap_witness": False, "P196_resolved": False}
    write(OUT / "acceptance_receipt.json", outcome)
    print("P196_FIXED_SOURCE_ACCEPTANCE " + json.dumps(outcome, sort_keys=True), flush=True)

assert os.environ["GITHUB_REPOSITORY"] == REPOSITORY
assert os.environ["GITHUB_REF_NAME"] == BRANCH
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1", "Repeated workflow attempts require a new reviewed continuation."
operation = sys.argv[1]
assert operation in ("prepare", "accept")
intake = json.loads(Path(ROOT + "/intake.json").read_bytes())
assert intake["base"] == BASE and intake["P196_resolved"] is False
assert intake["scope"]["fixed_source_only"] is True and intake["scope"]["main_publication_in_this_workflow"] is False
try:
    if operation == "prepare":
        prepare(intake)
    else:
        accept(intake)
except BaseException as exc:
    failure = {"status": "ACTUAL_FIXED_SOURCE_OPERATION_FAILED", "operation": operation,
               "error_type": type(exc).__name__, "error": str(exc), "traceback": traceback.format_exc(),
               "main_publication_attempted": False, "P196_resolved": False}
    failure_path = OUT / (operation + "_failure.json")
    if not failure_path.exists():
        write(failure_path, failure)
    raise
