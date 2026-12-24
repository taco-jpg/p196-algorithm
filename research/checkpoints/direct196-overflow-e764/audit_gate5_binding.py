"""Bind the preserved Gate5 report to exact source and previous replay keys.

This reads existing reports and source snapshots. It performs no Lean build,
kernel replay, ref mutation, or binary-cache download.
"""
import argparse
import hashlib
import json
import re
import zipfile
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("root", type=Path)
p.add_argument("previous", type=Path)
a = p.parse_args()
sha = lambda b: hashlib.sha256(b).hexdigest()
git = lambda b: hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
m = json.loads((a.root / "audit_pass_input.json").read_text())
report_path = a.root / "direct196-e764-verification.json"
report = json.loads(report_path.read_text())
receipt_path = a.root / "Direct196Overflow_41a0613c_receipt.json"
r = json.loads(receipt_path.read_text())
old_path = a.previous / "direct196-e764-verification.json"
old = json.loads(old_path.read_text())
old_receipt = json.loads((a.previous / "Direct196Overflow_de08810b_receipt.json").read_text())
assert sha(old_path.read_bytes()) == old_receipt["files"][old_path.name]["sha256"]
assert old["source_commit"] == old_receipt["source_commit"] == "de08810b772a64bbcb624002c605e3832b0c9cc4"
assert report["source_commit"] == "41a0613cfaae125a3a2e93466161d7a3c6c52a33"

for module, text in m["sources"].items():
    assert git(text.encode()) == m["source_git_blobs"][module]
    r["matched_pinned_sources"][module]["git_blob"] = m["source_git_blobs"][module]
for path, text in m["files"].items():
    assert git(text.encode()) == m["files_git_blobs"][path]
    r["pinned_support_inputs"][path]["git_blob"] = m["files_git_blobs"][path]
for path in ["tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
             ".github/workflows/direct196-e764-research.yml"]:
    assert r["pinned_support_inputs"][path] == old_receipt["pinned_support_inputs"][path]

run, job, artifact = m["run"], m["job"], m["artifact"]
assert run["head_sha"] == artifact["workflow_run"]["head_sha"] == report["source_commit"]
assert run["id"] == artifact["workflow_run"]["id"] == job["run_id"] == m["run_id"]
assert run["status"] == job["status"] == "completed"
assert run["conclusion"] == job["conclusion"] == "success"
assert job["id"] == m["job_id"] and artifact["id"] == m["artifact_id"]
archive = a.root / m["archive_name"]
raw = archive.read_bytes()
assert len(raw) == artifact["size_in_bytes"]
assert artifact["digest"] == "sha256:" + sha(raw)
with zipfile.ZipFile(archive) as z:
    assert z.namelist() == [report_path.name]
    assert z.read(report_path.name) == report_path.read_bytes()

keys = report["phases"]["kernel_replay"]["accepted_module_keys"]
old_keys = old["phases"]["kernel_replay"]["accepted_module_keys"]
unchanged = {k for k, v in old_keys.items() if keys.get(k) == v}
changed = (set(old_keys) & set(keys)) - unchanged
added = set(keys) - set(old_keys)
assert len(keys) == 18 and len(unchanged) == 7
assert changed == {"P196.Direct196Overflow.DigitBoundary"}
expected_new = {
    "Prefix10101SixthData", "Prefix10101SixthRows0", "Prefix10101SixthRows1",
    "Prefix10101SixthRows2", "Prefix10101SixthRows3", "Prefix10101SixthShort",
    "Prefix10101Sixth", "Prefix1100Sixth", "SavedWalkForwardFilter", "SixthBoundary",
}
assert added == {"P196.Direct196Overflow." + x for x in expected_new}
for module in unchanged:
    assert report["source_modules_sha256"][module] == old["source_modules_sha256"][module]
assert (report["source_modules_sha256"]["P196.Direct196Overflow.DigitBoundary"]
        != old["source_modules_sha256"]["P196.Direct196Overflow.DigitBoundary"])
assert report["phases"]["kernel_replay"]["requested_replay_count"] == len(changed | added) == 11
assert report["phases"]["kernel_replay"]["accepted_unchanged_count"] == len(unchanged) == 7
assert r["requested_endpoint_count"] == 43

part = sha(bytes.fromhex(sha(m["files"]["lean/lean-toolchain"].encode())))
restore = re.findall(r"Cache restored from key:\s*(\S+)", m["log"])[-1]
save = re.findall(r"Cache saved with key:\s*(\S+)", m["log"])[-1]
assert restore == f"direct196-e764-{part}-{old['source_commit']}-{old_receipt['run_id']}-1"
assert save == f"direct196-e764-{part}-{report['source_commit']}-{m['run_id']}-1"
r["limitations"][2] = (
    "All eighteen requested source files and pinned verifier/support/toolchain/workflow bytes "
    "were matched to exact-commit Git blobs. The repository-wide module inventory and aggregate "
    "registry digest remain reported data; their composite source-tree digest was independently reconstructed."
)
r["verification_scope"] = (
    "Changed-file research gate against 48aaf16d3595e5cc262c6d53e906f4fd78814932; "
    "not a repository-wide main gate."
)
r["mathematical_scope"] = (
    "Necessary actual196 overflowing-palindrome source prefixes "
    "[11,0,11,0,0,0], [11,0,11,0,0,11], or [11,11,0,0,0,0], hence actual "
    "successor leading digits111100,111101,121000. Saved width4/5 inverse cycles and "
    "forward-filter membership remain projected method obstructions only. P196 unresolved."
)
r["source_manifest_entries"] = len(report["source_modules_sha256"])
r["run_metadata"] = {
    k: run[k] for k in ["id", "head_sha", "head_branch", "status", "conclusion",
                       "run_attempt", "created_at", "updated_at"]
}
r["artifact_metadata"] = {
    k: artifact[k] for k in ["id", "name", "size_in_bytes", "digest", "created_at", "expires_at"]
}
r["original_zip_unchanged"] = True
r["original_report_timestamps"] = {
    k: report[k] for k in ["started_at_utc", "updated_at_utc"]
}
r["replay_cache_audit"] = {
    "previous_source_commit": old["source_commit"],
    "previous_report_sha256": sha(old_path.read_bytes()),
    "unchanged_previous_source_and_replay_keys": sorted(unchanged),
    "fresh_replay_modules": sorted(changed | added),
    "previous_key_changes": {
        k: {"previous": old_keys[k], "current": keys[k]} for k in sorted(changed)
    },
    "accepted_key_map_sha256": sha(json.dumps(keys, sort_keys=True).encode()),
    "toolchain_cache_hash_component": part,
    "restored_cache_key": restore,
    "saved_cache_key": save,
    "key_construction": "SHA256(toolchain text || module .olean bytes || module .trace bytes if present).",
    "binary_key_recomputation": False,
    "scope": (
        "All seven cached keys and their source hashes match the previous accepted report. "
        "The original artifact preserves the official accepted-key map, not .olean/.trace "
        "binary bytes; those keys were not independently recomputed."
    ),
}
audit = report["endpoint_audits"]["Direct196Overflow"]
r.pop("requested_endpoints", None)
r["endpoint_axiom_audits"] = {
    "project": "Direct196Overflow",
    "requested_entries": len(audit["requested"]),
    "observed_entries": len(audit["observed_axioms"]),
    "observed_axioms_union": sorted({x for xs in audit["observed_axioms"].values() for x in xs}),
    "exact_audit_sha256": sha(json.dumps(audit, sort_keys=True).encode()),
    "all_names_and_axioms_location": "Unchanged original report: endpoint_audits.Direct196Overflow",
    "registry_endpoint_names_matched": True,
}
receipt_path.write_text(json.dumps(r, indent=2) + "\n")
print(json.dumps({
    "receipt": str(receipt_path), "bytes": receipt_path.stat().st_size,
    "sha256": sha(receipt_path.read_bytes()), "modules": len(keys),
    "endpoints": r["requested_endpoint_count"], "fresh": len(changed | added),
    "cached": len(unchanged), "source_manifest_entries": r["source_manifest_entries"],
    "source_bindings": {k: v["git_blob"] for k, v in r["matched_pinned_sources"].items()},
}, indent=2))
