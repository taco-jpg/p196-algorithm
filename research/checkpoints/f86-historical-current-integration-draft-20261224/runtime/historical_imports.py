"""Inactive additive import-carrier validator. No native proof execution or writes.

The current report/ledger stay authoritative and unchanged. A separately
reviewed historical carrier can supply only source-equivalent missing imports.
"""
import hashlib
import json
import stat
from pathlib import Path

FULL55 = "55bc77544ec2d0e22f327e8c07747779175149b5"
REPORT = ("ec62f8e10642286aa63cb118c1d886b3f408488149d6b85bba559d0a5099a89a", 3717071)
INPUTS = ("de9ca55e8aa7aefc231f7455c735ef9472462127773cd10cb72a27128835c544", 1422182)
MAIN_KEY = "lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-e89197caefb9cf582d85de68a9eca6712e29a28f-51542504112-1"
ACTION = "0057852bfaa89a56745cba8c7296529d2fc39830"
ROOTS = {"P196.PaperAffineDynamics.Finite", "P196.PaperInterfaceDictionary.Enumeration"}
LIB = (".olean", ".ilean", ".trace", ".hash", ".olean.hash", ".ilean.hash", ".olean.trace", ".ilean.trace")
IR = (".c", ".c.hash", ".c.trace", ".trace")


def augment(repo, export, upstream, profile, report, ledger, files, modules,
            toolchain, source_imports, api):
    """Return virtual inventories for the unchanged ac20 traversal/copy guards.

    api supplies the byte-identical ac20 need/member/checked/file_sha/replay_key
    helpers. This function never modifies its maps, input files, or the ledger.
    """
    need, member, checked, file_sha, replay_key = (
        api[k] for k in ("need", "member", "checked", "file_sha", "replay_key"))
    cfg = upstream["historical_imports"]
    need(cfg["ready"] is True and cfg["schema"] == "p196-reviewed-full55-current-import-binding-v1",
         "Historical integration is inactive.")
    need(cfg["current_manifest_sha256"] == upstream["manifest"]["sha256"] and
         cfg["current_source_commit"] == upstream["source_commit"], "Wrong current export binding.")
    root = Path(cfg["carrier_directory"]).absolute()
    need(root.is_dir(), "Missing actual historical carrier.")
    for p in (root, *root.parents):
        need(not p.is_symlink(), "Historical carrier has a symlink ancestor.")
    root = root.resolve()
    need(not root.is_relative_to(repo.resolve()) and not root.is_relative_to(export.resolve()),
         "Historical carrier must be a separate input.")
    ip = checked(root, cfg["inventory"])
    need(ip == root / "CARRIER_INVENTORY.json", "Wrong historical inventory path.")
    inv = json.loads(ip.read_bytes())
    need(inv["schema"] == "p196-original-full55-provenance-carrier-v1" and
         inv["status"] == "EXACT_ORIGINAL_FULL55_IMPORT_CARRIER_COPIED_NOT_CURRENT_EXPORT" and
         inv["original_source_commit"] == FULL55 and inv["original_full_report_sha256"] == REPORT[0] and
         inv["original_toolchain"] == toolchain == "leanprover/lean4:v4.19.0", "Wrong historical authority.")
    need(inv["official_ledger_copied_unchanged"] is True and
         inv["original_job_postprocessor_status"] == "FAILED_PRESERVED_SEPARATELY_FROM_OFFICIAL_PASS",
         "Historical ledger/outcome provenance was lost.")
    for flag in ("ledger_entries_created_or_modified", "current_source_equivalence_established",
                 "current_incremental_acceptance_established", "merged_export_authorized",
                 "frozen_ac20_compatible_export", "new_build", "new_replay", "new_axiom_audit", "new_native_query"):
        need(inv[flag] is False, "Historical scope was relabelled: " + flag)
    need(set(inv["requested_roots"]) == ROOTS and len(inv["requested_roots"]) == len(ROOTS),
         "Historical root scope changed.")
    review = json.loads(checked(root.parent, cfg["actual_carrier_review"]).read_bytes())
    need(review["status"] == "PASS_ACTUAL_ORIGINAL_FULL55_CARRIER_REVIEW" and
         review["carrier_inventory_sha256"] == cfg["inventory"]["sha256"] and
         review["original_report_sha256"] == REPORT[0] and
         review["collector_sha256"] == cfg["collector_sha256"] and len(cfg["collector_sha256"]) == 64 and
         review["all_original_closure_sources_objects_traces_and_keys_verified"] is True,
         "Missing actual-byte independent review; a source review is insufficient.")
    pins = {r["path"]: r for r in inv["files"]}
    need(len(pins) == len(inv["files"]) == inv["file_count"] and
         sum(r["bytes"] for r in pins.values()) == inv["total_bytes"], "Historical inventory mismatch.")
    observed = set()
    for p in root.rglob("*"):
        need(not p.is_symlink(), "Historical carrier contains a symlink.")
        if p.is_file(): observed.add(p.relative_to(root).as_posix())
    need(observed == set(pins) | {"CARRIER_INVENTORY.json"}, "Historical files missing or unexpected.")
    for rel, pin in pins.items():
        p = checked(root, pin)
        need(type(pin["mode"]) is int and 0 <= pin["mode"] <= 0o777 and
             stat.S_IMODE(p.stat().st_mode) == pin["mode"], "Historical mode differs: " + rel)

    def authority_file(rel, digest, size):
        need(rel in pins and (pins[rel]["sha256"], pins[rel]["bytes"]) == (digest, size),
             "Historical authority file differs: " + rel)
        return member(root, rel)

    rp = cfg["restore_receipt"]
    restore = json.loads(checked(root, rp).read_bytes())
    authority_file(rp["path"], rp["sha256"], rp["bytes"])
    need(restore == inv["original_cache_restore"] and review["restore_receipt_sha256"] == rp["sha256"],
         "Actual restore observation differs.")
    need(restore["schema"] == "p196-exact-cache-restore-observation-v1" and
         restore["repository"] == "taco-jpg/p196-algorithm" and restore["action_commit"] == ACTION and
         restore["path"] == "lean/.lake" and restore["primary_key"] == restore["matched_key"] == MAIN_KEY and
         restore["cache_hit"] is True and restore["action_outcome"] == "success" and
         restore["restore_keys"] == [] and restore["lookup_only"] is False and
         restore["enable_cross_os_archive"] is False and restore["cache_save_performed"] is False and
         restore["ref_recreated"] is False, "Unreviewed actual cache restore.")
    for k in ("actual_run_id", "actual_job_id", "actual_attempt", "bootstrap_sha", "legitimate_ref"):
        need(restore[k] and restore[k] == review[k], "Actual restore/review identity differs: " + k)
    need(restore["actual_attempt"] == 1 and len(restore["bootstrap_sha"]) == 40, "Wrong attempt/source.")
    for k in ("raw_job_log", "action_step_record"):
        pin = restore[k]
        authority_file("restore_observation/" + pin["path"], pin["sha256"], pin["bytes"])
    # These exact immutable report bytes already have an independent four-phase
    # audit. Their full original mode and fingerprint are never relabelled.
    old = json.loads(authority_file("evidence/p196-current-full.json", *REPORT).read_bytes())
    inputs = json.loads(authority_file("evidence/p196-current-full-inputs.json", *INPUTS).read_bytes())
    need(old["status"] == "passed" and old["mode"] == "full" and old["base"] is None and
         old["source_commit"] == inputs["checked_out_commit"] == FULL55 and
         old["compiler_version"] == report["compiler_version"] and
         inv["original_source_fingerprint"] == old["source_tree_sha256"] == inputs["source_tree_sha256"],
         "Historical/current compiler or original report identity differs.")
    original = root / "original"
    for rel in ("tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
                "lean/lakefile.toml", "lean/lake-manifest.json"):
        raw = member(original, rel).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        need(raw == member(repo, rel).read_bytes(), "Original/current tool or parser input differs: " + rel)
        if rel.startswith("tools/"):
            name = Path(rel).name
            expected = (old["verification_script_sha256"] if name == "verify.py" else
                        old["verification_support_sha256"][name])
            need(hashlib.sha256(raw).hexdigest() == inputs["verification_tools_sha256"][name] == expected,
                 "Original verifier/parser SHA256 binding differs: " + rel)
        else:
            need(blob == inputs["input_git_blob_sha1"][rel], "Original Lake input Git binding differs: " + rel)
    old_ledger_path = member(original, "lean/.lake/kernel-replay-ok.json")
    need(file_sha(old_ledger_path) == inv["original_ledger_sha256"], "Historical ledger differs.")
    old_ledger = json.loads(old_ledger_path.read_bytes())
    old_keys = old["phases"]["kernel_replay"]["accepted_module_keys"]
    current_keys = report["phases"]["kernel_replay"]["accepted_module_keys"]
    hist = {r["module"]: r for r in inv["P196_import_closure"]}
    need(len(hist) == len(inv["P196_import_closure"]) and ROOTS <= set(hist) and
         not (set(hist) & set(profile["source_modules"])), "Historical module scope differs.")
    visited, pending = set(), list(ROOTS)
    while pending:
        m = pending.pop()
        if m in visited: continue
        need(m in hist and (m == "P196" or m.startswith("P196.")) and all(p.isidentifier() for p in m.split(".")),
             "Historical closure incomplete or unsafe: " + m)
        visited.add(m); row = hist[m]; stem = m.replace(".", "/")
        src, lib, ir = "lean/" + stem + ".lean", "lean/.lake/build/lib/lean/" + stem, "lean/.lake/build/ir/" + stem
        need(row["source"] == src and row["olean"] == lib + ".olean" and row["trace"] == lib + ".trace" and
             row["replay_scope"] == "EXACT_ORIGINAL_FULL55_REPORT_AND_UNCHANGED_LEDGER_MATCH",
             "Historical path or replay scope differs: " + m)
        raw = member(original, src).read_bytes(); digest = hashlib.sha256(raw).hexdigest()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        need(digest == row["source_sha256"] == old["source_modules_sha256"][m] ==
             report["source_modules_sha256"].get(m) and raw == member(repo, src).read_bytes() and
             blob == inputs["input_git_blob_sha1"][src] and source_imports(raw.decode()) == row["imports"],
             "Historical closure is not exactly current-source-equivalent: " + m)
        associated = row["associated_files"]; allowed = {lib + s for s in LIB} | {ir + s for s in IR}
        need(len(associated) == len(set(associated)) and
             {row["olean"], row["trace"]} <= set(associated) <= allowed, "Historical object scope differs.")
        for rel in {src} | set(associated):
            need("original/" + rel in pins, "Unmanifested historical module file.")
        member(original, row["trace"])
        key = replay_key(original, m, toolchain)
        need(key == row["official_replay_key"] == old_keys[m] == old_ledger.get(m),
             "Historical object/trace/accepted key differs: " + m)
        if m in modules: need(modules[m]["official_replay_key"] == key, "Current/historical object overlap differs.")
        if m in current_keys: need(current_keys[m] == ledger.get(m) == key, "Current selected acceptance conflicts.")
        pending.extend(d for d in row["imports"] if d == "P196" or d.startswith("P196."))
    need(visited == set(hist), "Historical carrier contains unrelated modules.")
    all_files, all_modules = dict(files), dict(modules)
    file_origins, module_origins = {p: export for p in files}, {m: export for m in modules}
    added = []
    for m, row in sorted(hist.items()):
        if m in all_modules: continue
        key = row["official_replay_key"]
        if m in current_keys: scope = "EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH"
        elif ledger.get(m) == key: scope = "EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT"
        else: scope = "IMPORT_DEPENDENCY_OBJECT_NO_SELECTED_REPLAY_CLAIM"
        all_modules[m] = dict(row, replay_scope=scope); module_origins[m] = original
        added.append({"module": m, "current_replay_scope": scope, "original_full55_replay_key": key})
        for rel in {row["source"]} | set(row["associated_files"]):
            pin = dict(pins["original/" + rel], path=rel)
            if rel in all_files:
                need(all(all_files[rel][k] == pin[k] for k in ("sha256", "bytes", "mode")),
                     "Historical/current file overlap differs: " + rel)
            else: all_files[rel] = pin; file_origins[rel] = original
    need(file_origins["lean/.lake/kernel-replay-ok.json"] == export, "Current ledger origin changed.")
    detail = {"status": "HISTORICAL_IMPORTS_VALIDATED_WITH_CURRENT_SOURCE_EQUIVALENCE",
        "carrier_inventory_sha256": cfg["inventory"]["sha256"],
        "actual_carrier_review_sha256": cfg["actual_carrier_review"]["sha256"],
        "restore_receipt_sha256": rp["sha256"], "original_report_sha256": REPORT[0],
        "original_source_commit": FULL55, "original_report_mode": "full", "current_report_mode": "changed",
        "current_source_commit": upstream["source_commit"], "current_manifest_sha256": upstream["manifest"]["sha256"],
        "current_ledger_sha256": file_sha(member(export, "lean/.lake/kernel-replay-ok.json")),
        "ledger_entries_created_or_modified": False, "current_selected_set_changed": False,
        "historical_closure_modules": sorted(hist), "added_imports": added,
        "new_build": False, "new_replay": False, "new_axiom_audit": False, "new_native_query": False}
    return all_files, all_modules, file_origins, module_origins, detail
