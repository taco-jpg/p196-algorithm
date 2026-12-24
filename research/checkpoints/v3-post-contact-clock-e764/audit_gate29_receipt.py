#!/usr/bin/env python3
"""Preserve/audit the completed Gate29 artifact. Never builds or replays Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

SOURCE = "48aaf16d3595e5cc262c6d53e906f4fd78814932"
BASE = "f0226331937874c910faa84d6bf48c4f426e94a3"
PREVIOUS = "e3f41d787a8c4aa1ff236c7262cb512a60bd0bfc"
RUN = 51547965956
JOB = 159312687505
STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_json(path):
    return json.loads(Path(path).read_text())

def canonical_sha(value):
    return sha(json.dumps(value, sort_keys=True).encode())

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ["zip", "metadata", "source-bindings", "tooling", "previous-report",
                 "previous-receipt", "log", "out"]:
        p.add_argument("--" + name, required=True)
    args = p.parse_args()
    meta = read_json(args.metadata)
    bindings = read_json(args.source_bindings)
    tooling = read_json(args.tooling)
    old = read_json(args.previous_report)
    old_receipt = read_json(args.previous_receipt)
    log = Path(args.log).read_text()
    run, job, artifact = (meta[k] for k in ["run", "job", "artifact"])
    assert run["id"] == RUN and run["head_sha"] == SOURCE
    assert run["status"] == "completed" and run["conclusion"] == "success"
    assert job["id"] == JOB and job["status"] == "completed" and job["conclusion"] == "success"
    assert artifact["workflow_run"]["id"] == RUN
    assert artifact["workflow_run"]["head_sha"] == SOURCE
    assert artifact["name"] == "v3-e764-verification-" + SOURCE
    raw_zip = Path(args.zip).read_bytes()
    assert len(raw_zip) == artifact["size_in_bytes"]
    assert artifact["digest"] == "sha256:" + sha(raw_zip)
    with zipfile.ZipFile(args.zip) as z:
        assert z.namelist() == ["v3-e764-verification.json"]
        info = z.getinfo("v3-e764-verification.json")
        assert info.file_size < 5_000_000
        raw_report = z.read(info)
    report = json.loads(raw_report)
    assert report["source_commit"] == SOURCE and report["base"] == BASE
    assert report["status"] == "passed" and report["errors"] == []
    assert old["source_commit"] == PREVIOUS
    assert old_receipt["source_commit"] == PREVIOUS
    assert sha(Path(args.previous_report).read_bytes()) == old_receipt["original_report"]["sha256"]
    assert bindings["source_commit"] == SOURCE
    selected = report["requested_build_modules"]
    assert len(selected) == len(set(selected)) == 80
    previous_selected = set(old["requested_build_modules"])
    fresh_bindings = bindings["checked_source_hashes"]
    assert len(previous_selected) == 66 and len(fresh_bindings) == 15
    assert set(selected) == previous_selected | set(fresh_bindings)
    assert previous_selected & set(fresh_bindings) == {"P196.V3ProtectedFront.PostContactOneCell"}
    unchanged_sources = previous_selected - set(fresh_bindings)
    for module in unchanged_sources:
        assert report["source_modules_sha256"][module] == old["source_modules_sha256"][module]
    for module, bound in fresh_bindings.items():
        assert report["source_modules_sha256"][module] == bound["sha256"]
    manifest_digest = canonical_sha({
        "modules": report["source_modules_sha256"],
        "registry": report["registry_sha256"],
        "toolchain": report["toolchain"],
    })
    assert manifest_digest == report["source_tree_sha256"]
    hashes = {}
    for key, data in tooling.items():
        content = data["content"].encode()
        blob = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        assert blob == data["sha"]
        hashes[key] = sha(content)
    assert hashes["verifier"] == report["verification_script_sha256"]
    assert {"lean_source.py": hashes["support"]} == report["verification_support_sha256"]
    assert tooling["toolchain"]["content"].strip() == report["toolchain"]
    assert hashes["workflow"] == old_receipt["tooling"]["workflow_sha256"]
    phases = report["phases"]
    for name in ["rules", "build", "kernel_replay", "axioms"]:
        assert phases[name]["status"] == "passed"
        assert not phases[name].get("errors", [])
    assert phases["build"]["returncode"] == 0
    assert phases["build"]["selected_module_count"] == len(selected)
    replay = phases["kernel_replay"]
    assert replay["module_count"] == len(selected) and replay["incomplete_count"] == 0
    assert replay["requested_replay_count"] + replay["accepted_unchanged_count"] == len(selected)
    keys = replay["accepted_module_keys"]
    old_keys = old["phases"]["kernel_replay"]["accepted_module_keys"]
    assert set(keys) == set(selected)
    assert all(re.fullmatch(r"[0-9a-f]{64}", key) for key in keys.values())
    assert set(old_keys) == previous_selected
    unchanged_old_keys = {module: key for module, key in old_keys.items() if keys[module] == key}
    changed_old_keys = {
        module: {"previous_key": key, "current_key": keys[module],
                 "source_sha256_unchanged": report["source_modules_sha256"][module] == old["source_modules_sha256"][module]}
        for module, key in old_keys.items() if keys[module] != key
    }
    assert len(unchanged_old_keys) == 65
    assert set(changed_old_keys) == {"P196.V3ProtectedFront.PostContactOneCell"}
    assert replay["requested_replay_count"] == 15 and replay["accepted_unchanged_count"] == 65
    assert set(report["allowed_axioms"]) == STANDARD_AXIOMS
    observed, counts = set(), {}
    for project, audit in report["endpoint_audits"].items():
        assert len(audit["requested"]) == len(set(audit["requested"]))
        assert set(audit["requested"]) == set(audit["observed_axioms"])
        counts[project] = len(audit["requested"])
        for values in audit["observed_axioms"].values():
            assert set(values) <= STANDARD_AXIOMS
            observed.update(values)
    assert sum(counts.values()) == phases["axioms"]["endpoint_entries_checked"] == 384
    cache_hash = sha(bytes.fromhex(hashes["toolchain"]))
    restored = re.findall(r"Cache restored from key:\s*(\S+)", log)
    saved = re.findall(r"Cache saved with key:\s*(\S+)", log)
    assert restored and saved
    restored, saved = restored[-1], saved[-1]
    assert restored.startswith("v3-e764-" + cache_hash + "-")
    expected_cache = "v3-e764-" + cache_hash + "-" + SOURCE + "-" + str(RUN) + "-" + str(run["run_attempt"])
    assert saved == expected_cache
    assert "ALL CHECKS PASSED" in log
    destination = "reports/verification/V3PostContact_48aaf16_full.zip"
    receipt = {
        "schema": "p196-preserved-verification-receipt-v2",
        "repository": "taco-jpg/p196-algorithm",
        "source_commit": SOURCE, "base_commit": BASE, "status": "passed",
        "verification_scope": "Changed-file research gate against the frozen baseline; not a repository-wide main gate.",
        "mathematical_scope": "The same eight explicitly selected constructed sources reach the stated prefixes and suffer an alternating length-clock mismatch in the proved finite windows. No earliest-event, all-parameter, ancestry-from-196, or P196 resolution claim.",
        "run": {k: run[k] for k in ["id", "head_sha", "head_branch", "status", "conclusion", "run_attempt", "event", "path", "created_at", "updated_at"]},
        "job": {k: job[k] for k in ["id", "status", "conclusion"]},
        "artifact": {
            "id": artifact["id"], "name": artifact["name"], "repository_path": destination,
            "bytes": len(raw_zip), "sha256": sha(raw_zip), "git_blob": meta["zip_blob"],
            "created_at": artifact["created_at"], "expires_at": artifact["expires_at"],
            "original_zip_bytes_unchanged": True, "github_digest_matches": True,
        },
        "original_report": {
            "zip_entry": "v3-e764-verification.json", "bytes": len(raw_report),
            "sha256": sha(raw_report), "schema": report["schema"],
            "started_at_utc": report["started_at_utc"], "updated_at_utc": report["updated_at_utc"],
            "source_manifest_entries": len(report["source_modules_sha256"]),
            "source_tree_sha256": manifest_digest, "registry_sha256": report["registry_sha256"],
        },
        "checks": {
            "rules": "passed", "build": "passed", "kernel_replay": "passed", "endpoint_axiom_audit": "passed",
            "selected_modules": len(selected), "fresh_replay_modules": replay["requested_replay_count"],
            "unchanged_previously_accepted_modules": replay["accepted_unchanged_count"],
            "incomplete_replay_modules": replay["incomplete_count"], "accepted_module_key_count": len(keys),
            "endpoint_entries_checked": sum(counts.values()), "endpoint_entries_by_project": counts,
            "observed_axioms": sorted(observed), "errors": [],
        },
        "tooling": {
            "toolchain": report["toolchain"], "compiler_version": report["compiler_version"],
            "verification_script_sha256": hashes["verifier"],
            "verification_support_sha256": report["verification_support_sha256"],
            "workflow_blob": tooling["workflow"]["sha"], "workflow_sha256": hashes["workflow"],
        },
        "independent_preservation_audit": {
            "artifact_run_source_binding_checked": True, "zip_digest_checked_against_github_metadata": True,
            "report_phase_counts_and_endpoint_sets_checked": True,
            "source_manifest_aggregate_digest_recomputed": True,
            "all_manifest_source_files_rehashed": False,
            "selected_sources_freshly_rehashed_and_bound_to_exact_commit_blobs": len(fresh_bindings),
            "selected_source_digests_matched_to_prior_independently_audited_report": len(unchanged_sources),
            "previous_report_sha256": sha(Path(args.previous_report).read_bytes()),
            "previous_report_source_commit": PREVIOUS,
            "fresh_source_bindings": fresh_bindings,
            "verifier_and_support_hashes_checked_at_exact_commit": True,
            "scope_note": "The complete source manifest and its aggregate digest are preserved. Fourteen new selected modules plus the modified PostContactOneCell source were independently rehashed and bound to exact-commit Git blobs. The other 65 selected source hashes were compared with the previously independently audited accepted report. The deleted local catalog was not reread.",
            "new_build_or_replay_launched": False, "git_refs_moved": False,
        },
        "replay_and_cache_audit": {
            "accepted_keys_exactly_cover_selected_modules": True, "accepted_keys_all_sha256_form": True,
            "accepted_keys_location": "Original report: phases.kernel_replay.accepted_module_keys",
            "accepted_keys_map_sha256": canonical_sha(keys),
            "previous_artifact_accepted_keys_compared": len(old_keys),
            "previous_artifact_accepted_keys_all_unchanged": False, "previous_source_commit": PREVIOUS,
            "previous_artifact_accepted_keys_unchanged": len(unchanged_old_keys),
            "previous_artifact_accepted_key_changes": changed_old_keys,
            "extra_replay_explanation": "PostContactOneCell changed from the previously accepted source to public-helper blob 6ad46e4a397b5abe90efc99e0b52af3cb2839222. It is freshly replayed alongside the fourteen new selected modules, accounting for 15 fresh plus 65 unchanged accepted modules. The artifact omits .olean/.trace bytes; no independent binary-key recomputation is claimed.",
            "restored_cache_key_from_job_log": restored, "saved_cache_key_from_job_log": saved,
            "actions_toolchain_hash_component": cache_hash, "actions_toolchain_hash_recomputed": True,
            "key_construction_reviewed_at_pinned_verifier": "SHA256(toolchain text || module .olean bytes || module .trace bytes if that file exists).",
            "dependency_binding": "The verifier uses the Lake trace when present; that trace records source/import build dependencies. The original artifact preserves resulting accepted keys, not the binary cache files.",
            "binary_replay_keys_recomputed_locally": False,
            "local_recomputation_limit": "The original Actions artifact contains only its JSON report, not .olean/.trace binaries or the prior replay ledger. No independent binary-key recomputation or new kernel replay is claimed by this preservation audit.",
        },
        "full_job_log": {"sha256": sha(Path(args.log).read_bytes()), "bytes": Path(args.log).stat().st_size, "git_blob": meta["log_blob"]},
    }
    Path(args.out).write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"receipt": args.out, "sha256": sha(Path(args.out).read_bytes()),
                      "bytes": Path(args.out).stat().st_size, "checks": receipt["checks"]}, indent=2))

if __name__ == "__main__":
    main()
