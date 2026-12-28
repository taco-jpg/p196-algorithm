#!/usr/bin/env python3
"""Account the two canonical checkpoint outputs before the single catalog render.

This external helper reuses the reviewed worker, exact preservation primitives,
and unchanged canonical checkpoint programs. It never runs Lean or publishes.
"""
from pathlib import Path
import copy
import hashlib
import json
import re
import stat
import sys
import time

OUTPUTS = ("docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv")
MAX_OUTPUT = 64 * 1024 ** 2
HISTORY_TOTAL_SECONDS = 600
CHECKPOINT_SECONDS = 900
SOURCES = {
    "tools/audit_checkpoints.py": {"bytes": 240141, "sha256": "1b81abd77c3917a59e05461831b4d61dcfa80c56f2b5ab2e171c28b20fa3c834", "git_blob": "3804e8a7badab1ddc7e919a4a1cb559bf534bb67"},
    "tools/checkpoint_migration.py": {"bytes": 38616, "sha256": "b6d8a436994f7fe8458d3e075b6db4eb6770733149e77f71f40a67ea9943202d", "git_blob": "9e6a0c738c147a6ddb29b3eeb788200f633b0a96"},
    "tools/checkpoint_history.py": {"bytes": 13369, "sha256": "8d72aa59ffc3d48bdd1ecc688fe6de426acb18cfcd510d2e8db48ec04632ba9b", "git_blob": "260dcfbd331ba5693d1df60c74f3f1531bf6b39a"},
    "tools/physical_migration.py": {"bytes": 18001, "sha256": "a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece", "git_blob": "a4087535605e2566318d0efec5c68f14705d8e4e"},
    "tools/audit_a85_export.py": {"bytes": 7521, "sha256": "7fcdee7da501b1c4ecaff34451827ec4dd60b6ac8b176f127717de3255b123f6", "git_blob": "ef1544e1276d228c086192ecaa4dfd714341a777"},
}
GENERATED = {
    "verify.py": {"bytes": 3711, "sha256": "616458b39279c3183680dfcae848e6801b33c957e588dcde458d63a74cd206df", "git_blob": "6d145a8f7d2a0daa5fcd9f8482d4c346fdb7b25a"},
    "model.py": {"bytes": 2119, "sha256": "c40d639276789fd05b397398d0098bb0e8d4e26024f92df31b7e34a34999663c", "git_blob": "d364abfa30ab9d3803bec5a7236a5e21cf4f7f58"},
    "lat2.txt": {"bytes": 1952, "sha256": "25dceffbcb99ee08869d52e6391b06a54acd81177a1ed748b3dcd0d877274c7b", "git_blob": "15f9fb4714d94efb3aed9b2c4564ac42ab82b56a"},
    "counterexample.json": {"bytes": 186, "sha256": "e166520a12987bb4314515056c59acc7277fa0a3e956e6c7e2e4d2d736b258b3", "git_blob": "4c2191640630deeacfa41382076072ee8d2c257c"},
    "manifest.json": {"bytes": 281, "sha256": "57c68185f09aecccd56fb3a5e495b1cb1809563c88cb9cebbd95c6c313bafcf2", "git_blob": "642c33bf542f0cfb8471bb48bf69ffdc426a8fca"},
}
GENERATED_DIRECTORY = "calculation/digit-carry/physical-carry-invariants/three-cell-boolean-parity"
GENERATED_MANIFEST = GENERATED_DIRECTORY + "/manifest.json"
HISTORICAL_LEDGER = {"bytes": 27297, "sha256": "bfaf1cf430a049274d77f2dead3969ea491c801308c9f48cd3bef2a78e989705", "git_blob": "792d63f8e95372a2a103b207e3d4f4ac7ab43716"}


def verify_sources(W, label):
    result = {}
    selected = dict(SOURCES)
    selected.update({GENERATED_DIRECTORY + "/" + key: value for key, value in GENERATED.items()})
    for name, wanted in selected.items():
        raw, info = W.stable_read(W.REPO / name, 1024 * 1024)
        W.need(W.identity(raw) == wanted and W.mode_of(info.st_mode) == "100644",
               "Canonical checkpoint source or deterministic input differs: " + name)
        result[name] = {"identity": wanted, "mode": "100644",
                        "original": W.save("checkpoint-custody/" + label + "/" + name, raw)}
    return result


def selected_rows(W, raw, B):
    maps = W.scan_map(raw, B)
    moves, edits, additions, old_to_new = maps[:4]
    for name in OUTPUTS:
        W.need(name not in moves and name not in additions
               and old_to_new.get(name, name) == name,
               "Checkpoint output is not its unchanged baseline destination: " + name)
    return {name: edits.get(name) for name in OUTPUTS}


def control_file(W, gitdir, name, label):
    path = gitdir / name
    if not path.exists():
        W.need(not path.is_symlink(), "Redirected absent history control")
        return {"status": "ABSENT", "path": str(path)}
    raw, info = W.stable_read(path, 8 * 1024 ** 2)
    return {"status": "PRESENT", "path": str(path), "identity": W.identity(raw),
            "filesystem_mode": stat.S_IMODE(info.st_mode),
            "original": W.save("checkpoint-custody/history/" + label + "/" + name, raw)}


def same_control_value(record):
    return {key: value for key, value in record.items() if key != "original"}


def history_setup(W, expected, composed_map, candidate):
    """Observe the actual newly accounted map; permit only exact Git history setup."""
    deadline = time.monotonic() + HISTORY_TOTAL_SECONDS
    before = W.controls()
    gitdir = W.real_path(W.git("rev-parse", "--absolute-git-dir").decode().strip(), directory=True)
    before_files = {name: control_file(W, gitdir, name, "before")
                    for name in ("shallow", "FETCH_HEAD")}
    map_pin = W.identity(composed_map)
    actual_map, info = W.stable_read(W.REPO / W.MAP, W.MAX_MAP)
    W.need(actual_map == composed_map and W.mode_of(info.st_mode) == "100644",
           "History setup must see the actual newly installed union map")
    origins = verify_sources(W, "history-source-originals")
    current_expected = dict(expected)
    current_expected[W.MAP] = {**map_pin, "mode": "100644"}
    source_before = W.census(current_expected, "checkpoint-custody/history/source.before.json")
    origin = None
    selected = []
    raw_commits = []
    listing = materialized = after = after_files = None
    completed = False
    error = guard_error = None

    def command(name, argv, maximum):
        remaining = deadline - time.monotonic()
        W.need(remaining > 1, "Finite checkpoint history setup deadline reached")
        return W.run_gate(name, argv, min(float(maximum), remaining))

    try:
        origin_gate = command("checkpoint-history-origin",
            ["git", "-C", str(W.REPO), "remote", "get-url", "origin"], 30)
        origin_raw, _ = W.stable_read(origin_gate["stdout"]["path"], 4096)
        origin = origin_raw.decode("ascii").strip()
        W.need(origin == "https://github.com/taco-jpg/p196-algorithm.git",
               "History setup requires the exact credential-free public origin")
        list_path = W.OUT / "checkpoint-custody/history/list.json"
        material_path = W.OUT / "checkpoint-custody/history/materialized.json"
        command("checkpoint-history-list",
                [sys.executable, "-B", "tools/checkpoint_history.py",
                 "--receipt", str(list_path), "--list-only"], 120)
        list_raw, _ = W.stable_read(list_path, 1024 * 1024)
        listing = W.parse(list_raw)
        W.need(listing.get("schema_version") == 1 and listing.get("status") == "listed"
               and listing.get("native_verification") == "not-run"
               and listing.get("main_updated") is False and listing.get("fetched") == [],
               "Genuine complete list-only result required")
        selected = listing.get("commits")
        W.need(isinstance(selected, list) and 1 <= len(selected) <= 256
               and selected == sorted(set(selected))
               and all(isinstance(oid, str) and re.fullmatch("[0-9a-f]{40}", oid)
                       for oid in selected), "Finite exact canonical commit set required")
        W.document("checkpoint-custody/history/list-observation.json", {
            "map": map_pin, "original_receipt": {"path": str(list_path), **W.identity(list_raw)},
            "selected": selected, "network_fetch_count": None,
            "before_commit_presence": "NOT_SEPARATELY_OBSERVED",
            "no_inferred_required_set": True})
        command("checkpoint-history-materialize",
                [sys.executable, "-B", "tools/checkpoint_history.py",
                 "--receipt", str(material_path)], 480)
        material_raw, _ = W.stable_read(material_path, 1024 * 1024)
        materialized = W.parse(material_raw)
        W.need(materialized.get("schema_version") == 1
               and materialized.get("status") == "history-inputs-present"
               and materialized.get("native_verification") == "not-run"
               and materialized.get("main_updated") is False
               and materialized.get("commits") == selected
               and materialized.get("fetched") == selected,
               "Actual complete history result must match the original list")
        for number, oid in enumerate(selected):
            W.need(time.monotonic() < deadline, "History raw-object observation deadline")
            raw = W.git("cat-file", "commit", oid, limit=1024 * 1024)
            actual = hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            first = raw.split(b"\n", 1)[0].decode("ascii")
            W.need(actual == oid and re.fullmatch("tree [0-9a-f]{40}", first),
                   "Actual selected raw commit identity differs")
            saved = W.save("checkpoint-custody/history/commits/" + str(number).zfill(3) + ".commit", raw)
            raw_commits.append({"commit": oid, "tree": first[5:], "raw": saved})
        command("checkpoint-history-connectivity",
                ["git", "-c", "core.fsmonitor=false", "-c", "gc.auto=0",
                 "-c", "maintenance.auto=false", "-C", str(W.REPO), "fsck",
                 "--connectivity-only", "--no-dangling", "--no-reflogs", *selected], 120)
        completed = True
    except BaseException as caught:
        error = {"type": type(caught).__name__, "message": str(caught)}
    finally:
        try:
            actual_map, info = W.stable_read(W.REPO / W.MAP, W.MAX_MAP)
            W.need(actual_map == composed_map and W.mode_of(info.st_mode) == "100644",
                   "History setup changed the actual source-accounted map")
            verify_sources(W, "history-source-rechecked")
            after = W.controls()
            for key, old in before.items():
                if key != "shallow":
                    W.need(after[key] == old, "History setup changed a protected Git control: " + key)
            after_files = {name: control_file(W, gitdir, name, "after")
                           for name in ("shallow", "FETCH_HEAD")}
            current = W.census(current_expected, "checkpoint-custody/history/source.after.json")
            W.need(current == source_before, "History setup changed a checkout source body or mode")
        except BaseException as caught:
            guard_error = {"type": type(caught).__name__, "message": str(caught)}
        receipt = {
            "schema": "p196.complete-union-accounting.checkpoint-history-setup.v1",
            "status": "COMPLETE_CANONICAL_CONTEXTS_PRESENT" if completed and error is None
                      and guard_error is None else "FAILED_OR_INCOMPLETE",
            "candidate": candidate, "actual_map": map_pin, "sources": origins,
            "canonical_list": listing, "canonical_materialization": materialized,
            "selected_raw_commits": raw_commits, "git_before": before, "git_after": after,
            "explicit_history_controls_before": before_files,
            "explicit_history_controls_after": after_files,
            "allowed_metadata_changes": ["shallow", "FETCH_HEAD"],
            "protected_HEAD_index_refs_config_unchanged": guard_error is None,
            "failure": error, "after_guard_failure": guard_error,
            "network_fetch_count": None, "canonical_fetched_means_visited_not_network": True,
            "native_runs": 0, "original_endpoint_calls": 0,
            "checkout_writes_by_setup": 0, "canonical_helper_changed": False,
            "final11_pre_guard_setup_remains_separate": True}
        saved = W.document("checkpoint-custody/history/setup-receipt.json", receipt)
    W.need(receipt["status"] == "COMPLETE_CANONICAL_CONTEXTS_PRESENT",
           "Checkpoint history setup failed; preserve the exact partial originals")
    return after, saved


def capture(W, raw_map, baseline, B, L, migration):
    """Retain both original517 and actual pre-generation bodies before any writer."""
    pins = verify_sources(W, "generator-inputs")
    rows = selected_rows(W, raw_map, B)
    captured = {}
    for index, name in enumerate(OUTPUTS):
        W.need(name in baseline and baseline[name]["mode"] == "100644",
               "Checkpoint output is absent from the original517 baseline")
        original = W.blob(baseline[name]["git_blob"])
        prior, info = W.stable_read(W.REPO / name, MAX_OUTPUT)
        W.need(W.mode_of(info.st_mode) == "100644"
               and W.identity(original)["git_blob"] == baseline[name]["git_blob"],
               "Original/current checkpoint output identity or mode differs")
        meta = rows[name]
        before = W.complete_row(raw_map, meta) if meta else None
        raw_row = None
        if before is None:
            W.need(prior == original, "Unrecorded checkpoint output change before generation")
        else:
            W.need(not W.frozen(before), "An immutable checkpoint owner cannot be refreshed")
            W.validate_present_fields(before, original, prior, "100644", L)
            if original != prior:
                W.need("content_edits" in before
                       and migration.restore_edits(prior, before["content_edits"]) == original
                       and L.forward(original, before["content_edits"]) == prior,
                       "Existing checkpoint output lacks its exact baseline inverse")
            raw_row = W.save("checkpoint-custody/rows/" + str(index) + ".before.raw",
                             raw_map[meta["start"]:meta["end"]])
            W.need(raw_map[meta["start"]:meta["end"]] == L.render_row(before),
                   "Exact existing checkpoint row formatting differs")
        prefix = "checkpoint-custody/bodies/" + str(index)
        captured[name] = {"path": name, "mode": "100644", "baseline": baseline[name],
            "original": original, "prior": prior, "before": before, "meta": meta,
            "custody": {
                "original": W.save(prefix + ".original517", original),
                "prior": W.save(prefix + ".before-generation", prior),
                "before_owner": raw_row}}
    record = W.document("checkpoint-custody/capture.json", {
        "schema": "p196.complete-union-accounting.checkpoint-capture.v1",
        "actual_map": W.identity(raw_map), "baseline": W.BASE, "outputs": list(OUTPUTS),
        "sources": pins, "historical_algorithm_donor": HISTORICAL_LEDGER,
        "rows": [{"path": name, "mode": "100644", **item["custody"]}
                 for name, item in captured.items()],
        "checkpoint_invocations": 0, "old_execution_recreated": False})
    return {"map": raw_map, "outputs": captured, "record": record}


def generated_receipt(W, record):
    """Require this actual write's successful deterministic check, not an old cache."""
    result_raw, info = W.stable_read(W.REPO / OUTPUTS[0], MAX_OUTPUT)
    result = W.parse(result_raw)
    W.need(W.mode_of(info.st_mode) == "100644" and result.get("schema_version") == 2
           and type(result.get("failure_count")) is int and result["failure_count"] == 0
           and result.get("migration_validation") == "passed",
           "The actual complete canonical checkpoint result did not pass")
    rows = [row for row in result.get("generated_objects", [])
            if row.get("manifest") == GENERATED_MANIFEST
            and row.get("verification_scope") == "physical-current-tree"]
    expected_inputs = {GENERATED_DIRECTORY + "/" + name: item["sha256"]
                       for name, item in GENERATED.items()}
    W.need(len(rows) == 1 and rows[0].get("status") == "verified"
           and type(rows[0].get("exit_code")) is int and rows[0]["exit_code"] == 0
           and rows[0].get("input_sha256") == expected_inputs,
           "Actual generated-checker success and exact five canonical inputs required")
    W.need(record["returncode"] == 0 and not record["timed_out"]
           and record["owned_gate_cleanup_complete"] and record["stop_signal_observed"] is None,
           "Actual successful writer outer gate required")
    tsv, tsv_info = W.stable_read(W.REPO / OUTPUTS[1], MAX_OUTPUT)
    W.need(W.mode_of(tsv_info.st_mode) == "100644"
           and tsv.startswith(b"manifest\tdeclared_path\tresolved_path\tsha256\tstatus\n"),
           "Exact canonical TSV output header/mode differs")
    return {"actual_gate": record, "result": W.identity(result_raw),
            "frozen_source_map": W.identity(tsv),
            "generated_object": rows[0], "failure_count": 0}


def account(W, captured, baseline, expected, B, L, A, migration, C, adapter, execution):
    """Apply only exact baseline-relative edit rows, preserving all previous keys."""
    raw_map, info = W.stable_read(W.REPO / W.MAP, W.MAX_MAP)
    W.need(raw_map == captured["map"] and W.mode_of(info.st_mode) == "100644",
           "Map changed while the checkpoint writer ran")
    rows = selected_rows(W, raw_map, B)
    operations, final_identities, preserved = [], {}, []
    for index, name in enumerate(OUTPUTS):
        item = captured["outputs"][name]
        before, meta = item["before"], rows[name]
        W.need((W.complete_row(raw_map, meta) if meta else None) == before,
               "Checkpoint selected owner changed during writing")
        original, prior = item["original"], item["prior"]
        final, final_info = W.stable_read(W.REPO / name, MAX_OUTPUT)
        W.need(W.mode_of(final_info.st_mode) == "100644", "Generated output mode changed")
        final_identities[name] = {**W.identity(final), "mode": "100644"}
        after_body = W.save("checkpoint-custody/bodies/" + str(index) + ".after-generation", final)
        if final == prior:
            preserved.append({"path": name, "changed": False, "after": after_body})
            continue
        W.need(final != original, "Checkpoint baseline reversion requires explicit row removal")
        incremental = A.exact_text_hunks(prior, final)
        hunks = A.exact_text_hunks(original, final)
        W.need(hunks and L.forward(original, hunks) == final
               and migration.restore_edits(final, hunks) == original,
               "Checkpoint full baseline forward/inverse differs")
        W.need(incremental and L.forward(prior, incremental) == final
               and migration.restore_edits(final, incremental) == prior,
               "Checkpoint exact prior/final inverse differs")
        patch = W.document("checkpoint-custody/patches/" + str(index) + ".json", {
            "path": name, "original": W.identity(original), "prior": W.identity(prior),
            "after": W.identity(final), "baseline_to_final": hunks,
            "prior_to_final": incremental, "forward_exact": True, "inverse_exact": True})
        after = copy.deepcopy(before) if before is not None else {
            "path": name, "old_blob": W.identity(original)["git_blob"],
            "old_sha256": W.identity(original)["sha256"], "old_bytes": len(original),
            "old_mode": "100644", "new_mode": "100644", "reference_policy": "live",
            "reason": "Preserve the exact original517 checkpoint output and record the actual canonical generated successor with its complete inverse."}
        after.update(new_blob=W.identity(final)["git_blob"], new_sha256=W.identity(final)["sha256"],
                     new_bytes=len(final), content_edits=hunks)
        followups = after.setdefault("generated_output_followups", [])
        W.need(isinstance(followups, list), "Existing checkpoint followups are malformed")
        followups.append({
            "kind": "actual-canonical-checkpoint-generation", "capture": captured["record"]["identity"],
            "actual_execution": execution, "generator": SOURCES["tools/audit_checkpoints.py"],
            "prior": W.identity(prior), "after": W.identity(final),
            "preservation_baseline": W.BASE, "patch": patch["identity"],
            "generated_manifest": GENERATED_MANIFEST, "native_acceptance_claimed": False})
        after_pin = W.save("checkpoint-custody/rows/" + str(index) + ".after.json", W.encoded(after))
        operation = {"operation": "replace" if before is not None else "append",
                     "collection": "edits", "selector": {"path": name},
                     "after": {"file": after_pin["file"], "identity": after_pin["identity"],
                               "mode": "100644"}}
        if before is not None:
            before_pin = W.save("checkpoint-custody/rows/" + str(index) + ".before.json", W.encoded(before))
            operation["before"] = {"file": before_pin["file"], "identity": before_pin["identity"],
                                   "mode": "100644"}
        operations.append(operation)
        preserved.append({"path": name, "changed": True, "after": after_body,
                          "patch": patch, "operation_index": len(operations) - 1})
    overlay = {"schema": "p196.union-accounting.exact-owner-operations.v1",
               "base_commit": W.BASE, "operations": operations}
    W.document("checkpoint-custody/operations.json", overlay)
    successor, inverse = adapter.update(raw_map, overlay, W.OUT, L)
    W.need(len(successor) <= W.MAX_MAP
           and inverse["applied_operations"] == len(operations)
           and inverse["already_identical_operations"] == 0,
           "Checkpoint map operation count or freshness differs")
    W.document("checkpoint-custody/map-full-inverse.json", inverse)
    updated = dict(expected)
    updated.update(final_identities)
    updated[W.MAP] = {**W.identity(successor), "mode": "100644"}
    actual_for_validation = dict(updated)
    validation = W.validate_map(successor, actual_for_validation, baseline, L, B,
                                migration, C, A.OUTPUTS)
    W.document("checkpoint-custody/full-preservation-validation.json", validation)
    W.replace_map(raw_map, successor)
    for name, wanted in final_identities.items():
        W.need(W.stream_identity(W.REPO / name) == wanted,
               "Generated output changed during ledger application")
    actual = W.census(updated, "checkpoint-custody/source.after-accounting.json")
    W.need(actual == updated, "Checkpoint accounting changed an unrelated source")
    record = W.document("checkpoint-custody/accounting-receipt.json", {
        "schema": "p196.complete-union-accounting.checkpoint-accounting.v1",
        "status": "ACTUAL_CHECKPOINT2_GENERATED_AND_PRESERVED",
        "outputs": preserved, "map_before": W.identity(raw_map), "map_after": W.identity(successor),
        "operations": len(operations), "preservation": validation,
        "actual_execution": execution, "only_two_baseline_outputs_selected": True,
        "unknown_existing_owner_fields_preserved": True, "native_runs": 0,
        "catalog_write_invocations": 0, "publication_performed": False})
    return successor, updated, record
