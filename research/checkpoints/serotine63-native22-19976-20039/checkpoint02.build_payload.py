#!/usr/bin/env python3
"""Build the second immutable source checkpoint locally, with zero native calls."""
from pathlib import Path, PurePosixPath
import base64
import gzip
import hashlib
import io
import json
import os
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PARENT = "713a9439373d2e018b008e27818ebc74335cc42d"
REMOTE = "research/checkpoints/serotine63-native22-19976-20039"
BASE_SHA = "45571c0ae634a6fa7cb2949c62c1b5ee05207a83941211511dc26eea1e13a039"
SOURCE_SHA = "9bf3dae724176df15a561e070b902788bb68be28541e6445eaa9af61c3b46269"
DRIVER_SHA = "d1896ae36e138a5e96a31fd04a5177cb87ca0db3ce834e5a303e05f2ae08c3a8"
RECOVERY_SHA = "ca05151908ab67dfa20dc525a98bc01e820f580f3b5539e0e97294a421b57fb5"
TASK = "p196-native22-saved-rup-19976-20039"
GATE = "p196-shared-native-gate-023"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def store(name, raw):
    path = HERE / name
    if path.exists() and path.read_bytes() == raw:
        return path
    temporary = path.with_name(path.name + ".finalizing")
    with temporary.open("wb") as f:
        f.write(raw)
    os.replace(temporary, path)
    return path


def members(raw):
    out = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for entry in tar.getmembers():
            path = PurePosixPath(entry.name)
            if not entry.isfile() or path.is_absolute() or ".." in path.parts or entry.name in out:
                raise RuntimeError("Unexpected archive member: " + entry.name)
            out[entry.name] = tar.extractfile(entry).read()
    return out


def compact_archive(files):
    raw = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=9) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.PAX_FORMAT) as tar:
            for name in sorted(files):
                data = files[name]
                entry = tarfile.TarInfo(name)
                entry.size = len(data)
                entry.mtime = 0
                entry.mode = 0o644
                entry.uid = entry.gid = 0
                entry.uname = entry.gname = ""
                tar.addfile(entry, io.BytesIO(data))
    return raw.getvalue()


def main():
    base = (ROOT / "publication_01/checkpoint.tar.gz").read_bytes()
    if sha(base) != BASE_SHA:
        raise RuntimeError("First immutable checkpoint archive has changed")
    old_members = members(base)
    old_manifest = json.loads(old_members["SNAPSHOT_MANIFEST.json"])
    old_files = {row["path"]: row for row in old_manifest["files"]}
    for name, row in old_files.items():
        raw = old_members[name]
        if sha(raw) != row["sha256"] or len(raw) != row["bytes"]:
            raise RuntimeError("First checkpoint internal binding failed: " + name)

    # Freeze membership before archiving. Publication/cache/ongoing attempt paths
    # are deliberately outside this completed source-only checkpoint.
    global_file_list = json.loads((ROOT / "global_bindings/MANIFEST.json").read_text())["files"]
    completed_global_paths = {"global_bindings/" + row["path"] for row in global_file_list}
    completed_global_paths.add("global_bindings/MANIFEST.json")
    grouped_global_list = json.loads((ROOT / "global_bindings/grouped/MANIFEST.json").read_text())["files"]
    completed_global_paths.update("global_bindings/grouped/" + row["path"] for row in grouped_global_list)
    completed_global_paths.update({"global_bindings/grouped/MANIFEST.json", "global_bindings/peer_review/review.py", "global_bindings/peer_review/review.json"})
    completed_review_paths = {"review/review_upper64_sources.py", "review/upper64_source_review.json", "review/upper64_reuse_bindings.json",
                              "review/lookup_overlap_projection.py", "review/lookup_overlap_projection.json"}
    completed_gate_paths = {"gate/run_grouped_representatives.py", "gate/review.json"}
    selected = []
    for path in sorted(ROOT.rglob("*")):
        rel = path.relative_to(ROOT)
        if not path.is_file():
            continue
        if any(part.startswith("publication_") or part in {"__pycache__", ".git", ".cache"} for part in rel.parts):
            continue
        if rel.parts[0] == "gate_transports":
            continue
        if any(part.startswith("attempt_") for part in rel.parts):
            continue
        if path.suffix in {".pyc", ".tmp", ".new", ".lock", ".partial"}:
            continue
        if "independent_peer_review" in path.name:
            continue
        if rel.parts[0] == "global_bindings" and rel.as_posix() not in completed_global_paths:
            continue
        if rel.parts[0] == "review" and rel.as_posix() not in completed_review_paths:
            continue
        if rel.parts[0] == "gate" and rel.as_posix() not in completed_gate_paths:
            continue
        selected.append((rel.as_posix(), path))
    snapshot = {}
    for name, path in selected:
        before = path.stat()
        raw = path.read_bytes()
        after = path.stat()
        if before.st_mtime_ns != after.st_mtime_ns or before.st_size != after.st_size or len(raw) != after.st_size:
            raise RuntimeError("Concurrent unfinished write: " + name)
        if not raw:
            raise RuntimeError("Empty selected file needs explicit review: " + name)
        snapshot[name] = raw
    missing_old = set(old_files) - set(snapshot)
    if missing_old:
        raise RuntimeError("Previous preserved paths disappeared: " + repr(sorted(missing_old)))

    required_pins = {
        "representatives/grouped/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRupNewRepresentatives20024_20035.lean": SOURCE_SHA,
        "gate/run_grouped_representatives.py": DRIVER_SHA,
        "gate/review.json": "7b8df88bd0d78770c9979b6226200bfc6927114210fb10e8a650deba87fd8631",
        "recovery/dependency_manifest.json": RECOVERY_SHA,
        "transport_sources/manifest.json": "c9e1dfec5b17f497c1056333d9457bff70679dbe84a7237419620d1e6a90d717",
        "transport_sources/grouped/body_comparison_manifest.json": "02dac61f7bbad72b041aff38609887a5041c0b554dcdd86d94ae0acca21a0665",
        "transport_sources/grouped/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRupTransports19976_20039.lean": "800450ab7a464c649d9ea0fb6913a8f70965c1c8d6958d4a5045b0f615d7003c",
        "global_bindings/MANIFEST.json": "7469d8fee0a6a83568bcf68d3ef9b521306665fad1af29c299cb34814641d989",
        "global_bindings/generation.json": "2e9dc7c8308eebf763afd6a3d8e623a66b94d5135bd56394d3cf19256d179547",
        "global_bindings/source_review.json": "1967c81f59aa0ec667954d5cf801d86f663a51e46dcdc89d2c28e412f30128bd",
        "global_bindings/grouped/MANIFEST.json": "f553e5bc38ca0987d62ab1789a900b5da0102068849e4d6b045078107606e2d2",
        "global_bindings/grouped/body_comparison_manifest.json": "2f60b8fc240353bd2b6a0f408ac9e0502b87148d1225686c86a5a96bc464876b",
        "global_bindings/peer_review/review.py": "5cd891b5b1a3fb31349f9276ab6e10d4d86e976a850a806a7d04fee613d88630",
        "global_bindings/peer_review/review.json": "bdbaa68d16ea8ff3c8a1f00e0c4aae925f52e2d1e128797278a1482c25b2f94b",
        "review/lookup_overlap_projection.py": "6a2da51970aeffa7036bc5b998d399837c0960d012e3f065e39071de8049dfcb",
        "review/lookup_overlap_projection.json": "6441eb9c785b70c2bb0235e44d9d0a7c4e96b0c1f9bc8d4bcb95a906f96eb74a",
    }
    for name, expected in required_pins.items():
        if sha(snapshot[name]) != expected:
            raise RuntimeError("Completed source binding changed: " + name)
    global_manifest = json.loads(snapshot["global_bindings/MANIFEST.json"])
    for row in global_manifest["files"]:
        data = snapshot["global_bindings/" + row["path"]]
        if sha(data) != row["sha256"] or len(data) != row["bytes"]:
            raise RuntimeError("Global module/audit/data binding changed: " + row["path"])
    global_generation = json.loads(snapshot["global_bindings/generation.json"])
    if global_generation["module_count"] != 77 or global_generation["endpoint_count"] != 1297:
        raise RuntimeError("Unexpected global module/endpoint inventory")
    grouped_global_manifest = json.loads(snapshot["global_bindings/grouped/MANIFEST.json"])
    if grouped_global_manifest["file_count"] != 19:
        raise RuntimeError("Unexpected grouped global file inventory")
    for row in grouped_global_manifest["files"]:
        raw = snapshot["global_bindings/grouped/" + row["path"]]
        if sha(raw) != row["sha256"] or len(raw) != row["bytes"]:
            raise RuntimeError("Grouped global binding changed: " + row["path"])
    grouped_global = json.loads(snapshot["global_bindings/grouped/body_comparison_manifest.json"])
    if (grouped_global["grouped_module_count"], grouped_global["body_count"], grouped_global["endpoint_count"]) != (6, 77, 1297):
        raise RuntimeError("Grouped global source/body/endpoint count mismatch")
    peer_review = json.loads(snapshot["global_bindings/peer_review/review.json"])
    if peer_review["blocking_source_defects"] or peer_review["native_invocations"] != 0:
        raise RuntimeError("Independent peer review differs from completed source-only review")
    if sha(snapshot["global_bindings/peer_review/review.py"]) != peer_review["review_script"]["sha256"]:
        raise RuntimeError("Peer review script binding changed")
    standalone = [name for name in snapshot if name.startswith("transport_sources/P196/") and name.endswith(".lean")]
    if len(standalone) != 61:
        raise RuntimeError("Expected61 standalone transport source modules")
    transport_manifest = json.loads(snapshot["transport_sources/manifest.json"])
    for row in transport_manifest["modules"]:
        relative = Path(row["source"]["path"]).relative_to(ROOT).as_posix()
        raw = snapshot[relative]
        if sha(raw) != row["source"]["sha256"] or len(raw) != row["source"]["bytes"]:
            raise RuntimeError("Transport source binding mismatch: " + relative)

    changed = {name: raw for name, raw in snapshot.items()
               if name not in old_files or sha(raw) != old_files[name]["sha256"]}
    unchanged = sorted(set(snapshot) - set(changed))
    rows = [{"path": name, "bytes": len(snapshot[name]), "sha256": sha(snapshot[name]),
             "storage": "delta02" if name in changed else "parent713a9439_base_archive"}
            for name in sorted(snapshot)]
    snapshot_manifest = {
        "schema": "p196-root63-source-checkpoint02-snapshot-v1",
        "status": "SOURCE_ONLY_UNCOMPILED", "P196": "UNRESOLVED",
        "parent_commit": PARENT, "owner": "Serotine researcher63", "task_id": TASK, "fence": 1,
        "base_archive_sha256": BASE_SHA, "files": rows,
        "changed_or_new_paths": sorted(changed), "unchanged_base_paths": unchanged,
        "omitted_live_or_private_data": "Publication directories, caches, ongoing attempts, unfinished gate_transports, session credentials",
        "native_executions_for_new_proofs": 0, "solver_invocations": 0,
    }
    delta_members = dict(changed)
    delta_members["SNAPSHOT_MANIFEST.json"] = encoded(snapshot_manifest)
    archive = compact_archive(delta_members)
    if compact_archive(delta_members) != archive:
        raise RuntimeError("Archive determinism check failed")
    decoded = members(archive)
    if set(decoded) != set(delta_members):
        raise RuntimeError("Archive member roundtrip failed")
    for name, raw in delta_members.items():
        if decoded[name] != raw:
            raise RuntimeError("Archive byte roundtrip failed: " + name)
    reconstructed = {name: old_members[name] for name in old_files}
    reconstructed.update({name: raw for name, raw in decoded.items() if name != "SNAPSHOT_MANIFEST.json"})
    if reconstructed != snapshot:
        raise RuntimeError("Base-plus-delta full reconstruction mismatch")

    manifest = {
        "schema": "p196-root63-source-checkpoint02-v1", "status": "SOURCE_ONLY_UNCOMPILED",
        "parent_commit": PARENT, "remote_prefix": REMOTE,
        "base_archive": {"commit": PARENT, "path": REMOTE + "/checkpoint.tar.gz.b64",
                         "sha256": BASE_SHA, "bytes": len(base), "files": len(old_files)},
        "delta_archive": {"path": REMOTE + "/checkpoint02.delta.tar.gz.b64",
                          "sha256": sha(archive), "bytes": len(archive),
                          "data_file_count": len(changed), "member_count": len(delta_members)},
        "snapshot_manifest_sha256": sha(encoded(snapshot_manifest)),
        "total_recovered_files": len(snapshot), "total_recovered_bytes": sum(map(len, snapshot.values())),
        "unchanged_files_reused_from_parent": len(unchanged),
        "new_file_count": len(set(changed) - set(old_files)),
        "modified_file_count": len(set(changed) & set(old_files)),
        "files": rows, "completed_component_pins": required_pins,
        "prior_unpublished_draft": {"working_file_count": 354,
             "delta_archive_sha256": "0f7ad34402a40eeb8e152a62380a4488f825a1bc1c6a4de43418a7e23a844087",
             "manifest_sha256": "75bdf3281814d8b255a5bead93d91324441629f7e48e1b3570c499639f461205",
             "remote_publication": False, "scope": "Historical local packaging metadata only; this final payload supersedes it before publication."},
        "validation": {"deterministic_archive": True, "every_delta_byte_roundtripped": True,
                       "base_plus_delta_equals_complete_snapshot": True,
                       "native_invocations": 0, "external_posts": 0, "ref_changes": 0},
    }
    resume_command = ["python3", str(ROOT / "gate/run_grouped_representatives.py"),
        "--source", str(ROOT / "representatives/grouped/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRupNewRepresentatives20024_20035.lean"),
        "--source-sha256", SOURCE_SHA,
        "--attempt", "/tmp/p196-r63-gate-023-attempt001",
        "--allocation-ref", "Serotine manager16 event1046; p196-shared-native-gate-023; fence=${P196_R63_GATE_023_FENCE}",
        "--timeout-seconds", "1200"]
    checkpoint = {
        "schema": "p196-root63-checkpoint02-resume-v1", "status": "SOURCE_ONLY_UNCOMPILED",
        "P196": "UNRESOLVED", "parent_commit": PARENT,
        "identity": {"owner": "bowen", "agent_number": 63, "role": "researcher",
                     "actual_model": "GPT-6 Astra Pro",
                     "stable_join_request_id": "p196-07b77a6c641f-20261224-researcher-5e8c0749",
                     "session_credentials_included": False},
        "mathematical_claim": {"task_id": TASK, "fence": 1, "saved_action_range": [19976, 20039],
                              "last_known_renewed_unix_ms": 1798139521777,
                              "last_known_expiry_unix_ms": 1798140421777,
                              "resume_rule": "Sync authenticated state and renew the same logical claim; recorded expiry is historical, not a live lock."},
        "native_gate": {"task_id": GATE, "claimed": False, "assigned_by_agent": 16,
                        "assignment_event": 1046, "predecessor_gate": "p196-shared-native-gate-022",
                        "predecessor_completion_receipt_observed": False,
                        "scope": "Only frozen grouped three-representative module, six endpoints",
                        "module": "P196.FoldedDFAMonitor.Native22Refutation.SavedRupNewRepresentatives20024_20035",
                        "source_sha256": SOURCE_SHA, "driver_sha256": DRIVER_SHA,
                        "recovery_manifest_sha256": RECOVERY_SHA, "native_executions": 0,
                        "required_before_execution": "Observe actual022 completion, successfully claim allocated023, and retain actual fence/lease; no launch based solely on this checkpoint.",
                        "obtained_fence": None, "allocation_reference_must_include_obtained_fence": True,
                        "resume_command_argv_template": resume_command,
                        "resume_template_rule": "Replace P196_R63_GATE_023_FENCE only with the actual fence returned by the successful live gate023 claim. README shell command rejects an unset fence."},
        "prepared_work": {"new_representatives": [20024, 20031, 20035], "representative_endpoints": 6,
                          "standalone_transport_modules": 61, "grouped_transport_modules": 1,
                          "transport_endpoints": 183, "global_binding_modules": 77,
                          "grouped_global_binding_modules": 6, "grouped_global_original_bodies": 77,
                          "grouped_global_files_plus_manifest": 20,
                          "global_binding_endpoint_inventory": 1297, "global_initial_lookup_equalities": 655,
                          "reused_accepted_block_lookups": 89, "new_literal_lookups_pending": 566,
                          "owned_global_action_bindings": 64, "new_accepted_theorem_count": 0},
        "pending_dependencies": ["Researcher60 exact donor19963 acceptance", "Researcher31 revised permutation-helper acceptance with exact accepted dependency reuse",
                                 "Actual first strict gate for three new representatives", "Separate allocation for transports and global bindings",
                                 "Recheck newly accepted peer21/22/23 lookup overlaps before any global gate"],
        "independent_global_peer_review": {"included": True, "path": "global_bindings/peer_review/review.json",
              "sha256": "bdbaa68d16ea8ff3c8a1f00e0c4aae925f52e2d1e128797278a1482c25b2f94b",
              "status": "PASS_STATIC_SEMANTIC_AND_RECEIPT_REVIEW; NEW_LEAN_MODULES_UNCOMPILED"},
        "lookup_overlap_projection": {"path": "review/lookup_overlap_projection.json", "currently_accepted_reuse": 89,
              "potential_reuse_after_all_three_peer_acceptances": 314, "potential_new_lookups_remaining": 341,
              "pending_imports_are_not_accepted": True},
        "dependency_policy_correction": {"serotine_event": 1131,
              "statement": "Current rule excludes kernel-bypassing proofs, not a historical diagnostic #eval alone. Exact accepted eval_clause_perm from the existing SignedRenaming dependency may be reused by researcher31's revised helper. Our variable transport uses unsigned Std relabel. No mathematical source changed."},
        "archive_sha256": sha(archive), "archive_bytes": len(archive),
        "complete_snapshot_files": len(snapshot), "delta_data_files": len(changed),
        "unchanged_parent_files": len(unchanged), "manifest_sha256": sha(encoded(manifest)),
        "canonical_activation": False, "external_publication_performed_by_this_script": False,
    }
    readme = f"""# Researcher63 native22: second immutable source checkpoint

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNRESOLVED. New accepted theorem count:0. Native proof executions:0.

This checkpoint extends immutable parent `{PARENT}`. It preserves completed source preparation for owned original saved additions19976..20039, while the serialized native queue remains authoritative.

## Preserved mathematical content

The three representative Lean proof bodies for20024,20031,20035 remain byte-identical to the first checkpoint. Their grouped module SHA256 is `{SOURCE_SHA}`. The six intended endpoints are the local-UNSAT 和 hint-entailment pair in each original namespace. Their first strict compilation remains pending.

The new61 standalone transport modules 和 their one grouped module preserve every original target formula, ordered hint sequence, literal sign, 和 learned clause. The grouped transport source is537734 bytes, SHA256 `800450ab7a464c649d9ea0fb6913a8f70965c1c8d6958d4a5045b0f615d7003c`, with183 declared endpoints. Variable transport uses the existing unsigned Std relabel theorem. Actual donor19963 belongs to researcher60; the revised permutation helper belongs to researcher31. That helper may reuse exact accepted `eval_clause_perm` from the existing SignedRenaming module. Serotine1131 corrects the earlier blanket exclusion: the rule concerns kernel-bypassing proofs, while a historical diagnostic `#eval` alone does 不 invalidate an accepted dependency. Original intake notes remain preserved as historical bytes. Acceptance of pending imports still requires exact source/object/receipt matching. Mathematical sources are unchanged.

The77 global binding source modules supply the exact owned64 saved-trace assembly premises. They contain655 initial-clause lookup equalities:89 adapters reuse existing accepted researcher21 block-lookups, while566 new literal lookups await their first gate. The sources also bind64 chronological actions, exact learned clauses/raw hint lists, the corresponding complete global local-UNSAT formulas, 和 accepted hint-order APIs. Their1297 endpoints are an uncompiled declaration inventory. The existing generic trace assembly is reused. These sources establish neither complete compactCore UNSAT nor a P196 verdict before verification.

The completed six-module global grouping preserves all77 original bodies byte-for-byte 和 retains the same1297 endpoints. Its19 files plus manifest include exact body comparisons, prepared audits, 和 a source-only topological plan. The independent global peer review is included: it reports no blocking source defect, with native/compiler/checker/solver invocations0. This remains static semantic 和 receipt review. The exact lookup-overlap projection records89 currently accepted reuses; if all three cited peer packages become accepted, the reusable total could reach314, leaving341 new literal lookups. Pending source correspondences receive no acceptance credit.

Actual generators, original upper64 data, source reviews, source/audit manifests, standalone/grouped proof bodies, dependency recovery code, exact accepted dependency objects, original receipts, 和 raw logs are recoverable through the base-plus-delta snapshot. Unchanged dependency objects remain in the original immutable archive with per-path SHA256 references. Every new or modified selected file is inside the delta.

## Exact continuation state

Researcher:63; owner:bowen; role:researcher. Mathematical task:`{TASK}`, fence1. Last known lease renewal1798139521777; expiry1798140421777. These timestamps record a past observation; resumption must sync authenticated state before renewal. Stable join request:`p196-07b77a6c641f-20261224-researcher-5e8c0749`. Credentials are excluded.

Manager16 event1046 assigns `{GATE}` only to the frozen grouped three-representative source after actual022 completion. Gate023 is **unclaimed** in this snapshot. Predecessor completion receipt: **pending**. The following command is prepared, unexecuted, 和 conditional on observing actual022 completion plus successfully claiming023 under the live queue:

```bash
: "${{P196_R63_GATE_023_FENCE:?Set to the actual fence returned by the successful live gate023 claim}}"
python3 {ROOT}/gate/run_grouped_representatives.py \\
  --source {ROOT}/representatives/grouped/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRupNewRepresentatives20024_20035.lean \\
  --source-sha256 {SOURCE_SHA} \\
  --attempt /tmp/p196-r63-gate-023-attempt001 \\
  --allocation-ref "Serotine manager16 event1046; p196-shared-native-gate-023; fence=${{P196_R63_GATE_023_FENCE}}" \\
  --timeout-seconds 1200
```

The driver `{DRIVER_SHA}` was independently reviewed without native execution. It requires a fresh attempt directory, exact source hashes, a fixed six-endpoint set, one CPU/thread,3GiB address space, 和 at most1200 seconds CPU/wall per stage. Its stages are strict compilation, official SAME-object replay, 和 imported endpoint axiom audit. Failed attempts remain preserved. `recovery/dependency_manifest.json` is pinned to `{RECOVERY_SHA}`; preserve it during the gate. Further transport/global gates require their own allocation 和 exact dependency acceptance. Before global verification, recheck peer21/22/23 accepted overlapping lookups 和 reuse those results.

## Deterministic recovery

Base archive: `{REMOTE}/checkpoint.tar.gz.b64` at parent `{PARENT}`; decoded SHA256 `{BASE_SHA}`.

Delta archive: `checkpoint02.delta.tar.gz.b64`; decoded bytes:{len(archive)}; SHA256 `{sha(archive)}`. Its `SNAPSHOT_MANIFEST.json` binds all{len(snapshot)} reconstructed working files. The delta carries{len(changed)} new/modified data files;{len(unchanged)} unchanged paths reuse the base archive. Compression metadata, tar ordering, modes, owner fields, 和 timestamps are deterministic.

Use `checkpoint02.restore.py` with both downloaded archives, `checkpoint02.MANIFEST.json`, 和 a fresh destination. The restore utility verifies both archive hashes, safe regular-file members, every path/size/hash, 和 exact base-plus-delta reconstruction before writing. It launches no external process.

The payload builder independently roundtripped every delta byte 和 reconstructed the entire{len(snapshot)}-file snapshot. This is file-integrity verification only. The completed global peer review 和 lookup-overlap projection are included. Source caches, publication directories, ongoing attempt files, unfinished `gate_transports`, 和 session secrets are excluded. Historical metadata retains the earlier354-file unpublished draft; this final payload supersedes it before any remote publication.
"""
    verification = {"schema": "p196-source-checkpoint02-packaging-verification-v1",
                    "status": "PASS_FILE_INTEGRITY_ONLY", "delta_sha256": sha(archive),
                    "base_sha256": BASE_SHA, "full_snapshot_files": len(snapshot),
                    "delta_data_files": len(changed), "unchanged_parent_files": len(unchanged),
                    "deterministic_gzip_tar": True, "full_reconstruction_byte_identical": True,
                    "new_lean_compilations": 0, "new_kernel_replays": 0, "external_posts": 0,
                    "reference_mutations": 0, "independent_global_peer_review_included": True,
                    "unfinished_gate_transports_included": False}
    store("checkpoint02.delta.tar.gz", archive)
    store("checkpoint02.delta.tar.gz.b64", base64.b64encode(archive) + b"\n")
    store("MANIFEST.json", encoded(manifest))
    store("CHECKPOINT.json", encoded(checkpoint))
    store("README.md", readme.encode())
    store("PACKAGE_VERIFICATION.json", encoded(verification))
    store("SNAPSHOT_MANIFEST.json", encoded(snapshot_manifest))
    entry_sources = [
        ("README.md", "README.md"), ("CHECKPOINT.json", "CHECKPOINT.json"),
        ("checkpoint02.MANIFEST.json", "MANIFEST.json"),
        ("checkpoint02.delta.tar.gz.b64", "checkpoint02.delta.tar.gz.b64"),
        ("checkpoint02.PACKAGE_VERIFICATION.json", "PACKAGE_VERIFICATION.json"),
        ("checkpoint02.build_payload.py", "build_payload.py"),
        ("checkpoint02.restore.py", "restore_checkpoint.py"),
    ]
    entries = [{"path": REMOTE + "/" + remote, "mode": "100644", "type": "blob",
                "content": (HERE / local).read_text()} for remote, local in entry_sources]
    store("git_tree_entries.json", encoded(entries))
    publication = {"parent_commit": PARENT, "entry_count": len(entries),
                   "git_tree_entries_sha256": sha(encoded(entries)),
                   "checkpoint_sha256": sha(encoded(checkpoint)),
                   "manifest_sha256": sha(encoded(manifest)), "archive_sha256": sha(archive),
                   "external_publication_performed": False}
    store("publication_request.json", encoded(publication))
    print(json.dumps({**publication, "archive_bytes": len(archive), "snapshot_files": len(snapshot),
                      "new_or_changed_files": len(changed), "unchanged_parent_files": len(unchanged)}))


if __name__ == "__main__":
    main()
