#!/usr/bin/env python3
"""Authenticate one independently verified FRESH11 carrier as import provenance.
No build, replay, network, cache restoration, ledger write, or file copy occurs here.
The caller first authenticates its current schema-1/2 export with every old guard.
"""
import json
import stat
from pathlib import Path

AUTHORITY = {
    "run_id": "51698084399", "run_attempt": 1, "job_id": 159812599839,
    "bootstrap": "8ae51798d37a8c2b3261a51d70632739a2b610d5",
    "source_commit": "ea462ed9b51509ed2e1766256e1b5996fe1654ec",
    "source_tree": "5910447e1cc75dafec450f333b5e6fd9837f9ada",
    "base": "55bc77544ec2d0e22f327e8c07747779175149b5",
    "artifact_id": 17813352859,
    "artifact_sha256": "7b0aec7d4ec87336c08595f40355912fdadff764091111600338036552d42435",
    "artifact_bytes": 7230923,
    "carrier_manifest_sha256": "3c45b1f1b4d9427ba00730def48ec2c826a28e6ed11aab5aa7a6adcc2d433bb6",
    "carrier_manifest_bytes": 29154,
    "acceptance_sha256": "5a23157c89a512545048e31ce2f46808bc3465fc19c596f0dc626d886539f26e",
    "report_sha256": "1e6f171e36d5b0ace4dde818193e986a0f4c0a3e3c98270fc3e9908ff1d99558",
    "source_receipt_sha256": "18b37af3cc2ac055bcf2a2d239e7826fc3118f79dc1bdb16bc677e7722d18759",
}
CORE_PINS = {
    "verification_authority/PROFILE.json":
        ("2fe59f8b2aa9778fe7b21804fb32c75ff57302c2b46f3a9bab8343069c76e343", 4443),
    "verification_authority/provenance/ORIGINAL_SOURCE_CLOSURE.json":
        ("4938c5d949322c90ada8e4c2f9bcbc5ebe55899e4d61d9b299ff96e1e28cfa83", 7600),
    "verification_authority/control.py":
        ("4eca89827b17e3c113adee66b58dc57bbfa73a5c7e93f40892c3564a401c1917", 27600),
    "verification_authority/process_capture.py":
        ("5839f8a03b0a06a72b3b5a059b1d50168754c783f007867be230582a70f235db", 5887),
    "verification_authority/cache_import.py":
        ("41c0311d498c552d638398791eb6079d6298c6a666b2db1ae2ea8749f66ff7b6", 16570),
    "verification_authority/source_manifest.json":
        ("85a15f2a01ccc3ae79f5801950974254dca58147095b18151096ddea964f065a", 8366),
    "verification_authority/READINESS.json":
        ("aa7cb1ca835d9b8621c7ca9948a7934cbe77d2059def05ba1979595f8a246125", 1370),
    "evidence/evidence/TypeContracts.lean":
        ("7739d28ba70ccea5bd801ea160263e7c232afe80108b00e39f421101c911686b", 1332),
}
LIB_SUFFIXES = (".olean", ".ilean", ".trace", ".hash", ".olean.hash",
                ".ilean.hash", ".olean.trace", ".ilean.trace")
IR_SUFFIXES = (".c", ".c.hash", ".c.trace", ".trace")

def authenticate(repo, current_export, upstream, cfg, current_report, current_files,
                 current_modules, current_ledger, policy, source_imports):
    from cache_import import need, sha, file_sha, member, checked, replay_key
    need(cfg["schema"] == "p196-reviewed-new-fresh11-import-binding/v1" and
         cfg["ready"] is True, "FRESH11 integration is not activated.")
    need(cfg["authority"] == AUTHORITY, "The specific actual FRESH11 authority changed.")
    need(cfg["current_export"]["manifest_sha256"] == upstream["manifest"]["sha256"] and
         cfg["current_export"]["acceptance_sha256"] == upstream["acceptance"]["sha256"] and
         cfg["current_export"]["verification_sha256"] == upstream["verification"]["sha256"] and
         cfg["current_export"]["source_commit"] == upstream["source_commit"] and
         cfg["current_export"]["source_tree"] == upstream["source_tree"],
         "FRESH11 integration is not bound to this genuine current export.")
    current_ledger_path = member(current_export, "lean/.lake/kernel-replay-ok.json")
    current_ledger_sha = file_sha(current_ledger_path)
    need(current_ledger_sha == cfg["current_export"]["ledger_sha256"] and
         json.loads(current_ledger_path.read_bytes()) == current_ledger,
         "The original current replay ledger changed.")
    for relative, expected in cfg["runtime_sha256"].items():
        need(relative in ("cache_import.py", "fresh11_imports.py") and
             file_sha(member(Path(__file__).parent, relative)) == expected,
             "Unreviewed integration runtime.")
    need(set(cfg["runtime_sha256"]) == {"cache_import.py", "fresh11_imports.py"},
         "Incomplete integration runtime binding.")
    reviews = {}
    for key, status in (
        ("actual_carrier_review", "PASS_ACTUAL_NEW_FRESH11_CARRIER_REVIEW"),
        ("integration_source_review", "PASS_NEW_FRESH11_IMPORT_INTEGRATION_SOURCE_REVIEW"),
    ):
        review_path = checked(repo, cfg[key])
        review = json.loads(review_path.read_bytes())
        need(review["status"] == status, "Independent review is absent: " + key)
        reviews[key] = dict(cfg[key])
    source_review = json.loads(checked(repo, cfg["integration_source_review"]).read_bytes())
    need(source_review["approved_runtime_sha256"] == cfg["runtime_sha256"],
         "Independent integration review does not bind this runtime.")

    carrier = Path(cfg["carrier_directory"])
    need(carrier.is_absolute() and carrier.is_dir() and not carrier.is_symlink(),
         "Fresh carrier must be a separately materialized absolute directory.")
    need(carrier.resolve() != current_export.resolve() and
         not carrier.resolve().is_relative_to(current_export.resolve()) and
         not current_export.resolve().is_relative_to(carrier.resolve()),
         "Current and new authorities must remain separate.")
    mp = member(carrier, "FILE_MANIFEST.json")
    need(mp.stat().st_size == AUTHORITY["carrier_manifest_bytes"] and
         file_sha(mp) == AUTHORITY["carrier_manifest_sha256"], "Wrong actual carrier.")
    manifest = json.loads(mp.read_bytes())
    need(manifest["schema"] == "p196-fresh11-acceptance-carrier/v1" and
         manifest["status"] == "NEW_FRESH11_ACCEPTED_OBJECTS_PRESERVED_NOT_CURRENT_EXPORT",
         "No actual new carrier acceptance.")
    for key in ("source_commit", "base", "bootstrap", "run_id", "run_attempt"):
        need(manifest[key] == AUTHORITY[key], "Fresh manifest identity mismatch: " + key)
    need(manifest["official_ledger_copied_unchanged_after_fresh_replay"] is True,
         "Fresh ledger preservation is not authenticated.")
    for flag in ("old_ledger_restored_or_synthesized", "historical_object_recovery_claim",
                 "schema1_or_schema2_current_export", "downstream_merge_authorized",
                 "new_theorem_credit", "preserver_build_or_replay_performed"):
        need(manifest[flag] is False, "Fresh provenance changed: " + flag)
    inventory = {row["path"]: row for row in manifest["files"]}
    need(len(inventory) == len(manifest["files"]) == manifest["file_count"] == 126,
         "Incomplete or duplicate fresh carrier inventory.")
    need(sum(row["bytes"] for row in inventory.values()) == manifest["total_bytes"],
         "Fresh carrier byte count mismatch.")
    observed = set()
    for p in carrier.rglob("*"):
        need(not p.is_symlink(), "Symlink inside fresh carrier.")
        if p.is_file():
            observed.add(p.relative_to(carrier).as_posix())
    need(observed == set(inventory) | {"FILE_MANIFEST.json"},
         "Unexpected or missing fresh carrier members.")
    for relative, row in inventory.items():
        p = checked(carrier, row)
        need(type(row["mode"]) is int and 0 <= row["mode"] <= 0o777 and
             stat.S_IMODE(p.stat().st_mode) == row["mode"],
             "Fresh carrier mode mismatch: " + relative)
    def original(relative):
        need(relative in inventory, "Unmanifested original evidence: " + relative)
        return member(carrier, relative)
    def data(relative):
        return json.loads(original(relative).read_bytes())
    def bound(relative, pin):
        row = inventory[relative]
        need(all(row[k] == pin[k] for k in ("sha256", "bytes", "mode")),
             "Original evidence binding mismatch: " + relative)
    for relative, (digest, size) in CORE_PINS.items():
        need(file_sha(original(relative)) == digest and original(relative).stat().st_size == size,
             "Reviewed original verification source changed: " + relative)

    profile = data("verification_authority/PROFILE.json")
    closure = data("verification_authority/provenance/ORIGINAL_SOURCE_CLOSURE.json")
    modules = profile["modules"]
    endpoints = profile["endpoints"]
    need(len(modules) == len(set(modules)) == 11 and len(endpoints) == len(set(endpoints)) == 9,
         "Original eleven-module/nine-endpoint scope changed.")
    need(manifest["selected_modules"] == modules and manifest["endpoints"] == endpoints and
         manifest["source_module_count"] == 11, "Carrier selection mismatch.")
    need(profile["original_source_commit"] == AUTHORITY["base"] and
         profile["toolchain"] == current_report["toolchain"] == "leanprover/lean4:v4.19.0" and
         profile["compiler_version"] == current_report["compiler_version"],
         "Fresh/current compiler identity mismatch.")
    need(profile["allowed_axioms"] == current_report["allowed_axioms"] ==
         ["Classical.choice", "Quot.sound", "propext"], "Canonical axiom policy changed.")
    for relative, expected in profile["policy"].items():
        if relative == "lean/lake-manifest.json":
            need(relative in current_files and
                 current_files[relative]["sha256"] == expected["sha256"] and
                 current_files[relative]["bytes"] == expected["bytes"],
                 "Fresh/current authenticated Lake lock mismatch.")
            if (repo / relative).exists():
                checked(repo, dict(path=relative, sha256=expected["sha256"], bytes=expected["bytes"]))
        else:
            need(policy[relative]["sha256"] == expected["sha256"] and
                 policy[relative]["bytes"] == expected["bytes"],
                 "Fresh/current canonical policy mismatch: " + relative)
            checked(repo, dict(path=relative, sha256=expected["sha256"], bytes=expected["bytes"]))
        p = original("payload/" + relative)
        need(file_sha(p) == expected["sha256"] and p.stat().st_size == expected["bytes"],
             "Preserved original policy bytes changed: " + relative)

    acceptance = data("evidence/ACCEPTANCE.json")
    report = data("evidence/official_verify/verification.json")
    source = data("evidence/SOURCE_RECEIPT.json")
    bootstrap = data("evidence/BOOTSTRAP_BINDINGS.json")
    need(file_sha(original("evidence/ACCEPTANCE.json")) == AUTHORITY["acceptance_sha256"] and
         file_sha(original("evidence/official_verify/verification.json")) == AUTHORITY["report_sha256"] and
         file_sha(original("evidence/SOURCE_RECEIPT.json")) == AUTHORITY["source_receipt_sha256"],
         "Actual new report, source, or acceptance mismatch.")
    need(acceptance["schema"] == "p196-fresh11-acceptance/v1" and
         acceptance["status"] == "ACTUAL_NEW_FRESH11_CANONICAL_AND_TYPE_PASS_NOT_CURRENT_EXPORT",
         "The new verification did not pass.")
    for key in ("source_commit", "source_tree", "base", "bootstrap", "run_id", "run_attempt"):
        need(acceptance[key] == source[key] == AUTHORITY[key],
             "New source/acceptance identity mismatch: " + key)
    need(acceptance["selected_modules"] == modules and acceptance["audited_endpoints"] == endpoints and
         acceptance["actual_fresh_replay_count"] == 11 and
         acceptance["actual_accepted_unchanged_count"] == 0,
         "New selected acceptance is incomplete.")
    need(acceptance["new_acceptance_separate_from_original_full55"] is True,
         "New acceptance has been relabelled as historical recovery.")
    for flag in ("old_ledger_restored_or_synthesized", "new_theorem_credit",
                 "temporary_selector_is_publication_contribution",
                 "current_source_equivalent_export", "downstream_integration_approved"):
        need(acceptance[flag] is False, "Original new-carrier scope changed: " + flag)
    need(source["new_mathematical_sources"] == 0 and source["temporary_selector_only"] is True and
         source["selector_path"] == profile["temporary_selector_path"] and
         source["selector_sha256"] == file_sha(original("payload/" + profile["temporary_selector_path"])),
         "Temporary selector provenance changed.")
    need(bootstrap["bootstrap"] == AUTHORITY["bootstrap"] and
         bootstrap["run_id"] == AUTHORITY["run_id"] and bootstrap["run_attempt"] == 1 and
         bootstrap["event"] == "push" and bootstrap["repository"] == "taco-jpg/p196-algorithm" and
         bootstrap["ref"] == "refs/heads/research/f86-original-eleven-fresh-repair1-20261225",
         "Actual bootstrap/run binding mismatch.")
    for relative, pin in (
        ("verification_authority/READINESS.json", bootstrap["readiness"]),
        ("verification_authority/source_manifest.json", bootstrap["source_manifest"]),
        ("evidence/bootstrap_evidence/workflow.yml.txt", bootstrap["workflow"]),
        ("evidence/bootstrap_evidence/root_activation_review.json",
            bootstrap["reviews"]["root_activation_review"]),
        ("evidence/bootstrap_evidence/independent_source_review.json",
            bootstrap["reviews"]["independent_source_review"]),
    ):
        bound(relative, pin)
    need(data("verification_authority/READINESS.json")["ready"] is True,
         "Original fresh verification was never activated.")
    bound("evidence/ACCEPTANCE.json", manifest["new_acceptance_receipt"])
    bound("evidence/official_verify/verification.json", acceptance["official_report"])
    bound("evidence/official_verify/exit_receipt.json", acceptance["official_exit"])
    bound("evidence/type_audit/exit_receipt.json", acceptance["type_audit_exit"])
    bound("evidence/COLD_START.json", acceptance["cold_start"])
    cold = data("evidence/COLD_START.json")
    need(cold == {"status": "ACTUAL_COLD_START_OBSERVED", "lean_dot_lake_absent": True,
                 "original_ledger_absent": True, "project_objects_absent": True,
                 "cache_restore_performed": False, "old_ledger_synthesized": False},
         "New acceptance did not start from the recorded cold state.")

    need(report["status"] == "passed" and report["errors"] == [] and report["mode"] == "changed" and
         report["base"] == AUTHORITY["base"] and report["source_commit"] == AUTHORITY["source_commit"],
         "No actual stock-verifier success.")
    need(report["requested_build_modules"] == modules and
         report["requested_audit_projects"] == [profile["temporary_project"]],
         "Stock verifier selected a different scope.")
    need(report["source_modules_sha256"] == source["source_modules_sha256"] and
         report["registry_sha256"] == source["registry_sha256"],
         "Fresh full source/registry receipt mismatch.")
    material = {"modules": report["source_modules_sha256"], "registry": report["registry_sha256"],
                "toolchain": report["toolchain"]}
    need(sha(json.dumps(material, sort_keys=True).encode()) == report["source_tree_sha256"] ==
         source["source_tree_sha256"], "Fresh complete source fingerprint mismatch.")
    need(report["toolchain"] == profile["toolchain"] and
         report["compiler_version"] == profile["compiler_version"] and
         report["allowed_axioms"] == profile["allowed_axioms"] and
         report["kernel_replay_batch_size"] == 1,
         "Actual new verifier policy mismatch.")
    need(report["verification_script_sha256"] == policy["tools/verify.py"]["sha256"] and
         report["verification_support_sha256"] ==
            {"lean_source.py": policy["tools/lean_source.py"]["sha256"]},
         "Actual new verifier identity mismatch.")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        need(report["phases"][phase]["status"] == "passed", "Fresh phase failed: " + phase)
    build = report["phases"]["build"]
    kernel = report["phases"]["kernel_replay"]
    axioms = report["phases"]["axioms"]
    need(build["returncode"] == 0 and build["selected_module_count"] == 11,
         "Fresh build scope mismatch.")
    need(kernel["module_count"] == kernel["requested_replay_count"] == 11 and
         kernel["accepted_unchanged_count"] == kernel["incomplete_count"] == 0 and
         kernel["batch_size"] == 1 and kernel["errors"] == [],
         "Eleven new official replays were not observed.")
    need(axioms["endpoint_entries_checked"] == 9 and axioms["errors"] == [] and
         set(report["endpoint_audits"]) == {profile["temporary_project"]},
         "Nine original endpoint audits were not observed.")
    audit = report["endpoint_audits"][profile["temporary_project"]]
    need(audit["requested"] == endpoints and set(audit["observed_axioms"]) == set(endpoints),
         "Original endpoint identities changed.")
    for endpoint, allowed in audit["observed_axioms"].items():
        need(set(allowed) <= set(profile["allowed_axioms"]), "Disallowed original axiom: " + endpoint)
    for directory, operation, limit in (
        ("official_verify", "fresh11_official_verify", 19800),
        ("type_audit", "fresh11_existing_nine_type_contracts", 1200),
    ):
        intent = data("evidence/" + directory + "/intent.json")
        finish = data("evidence/" + directory + "/exit_receipt.json")
        need(finish["status"] == "ACTUAL_PROCESS_EXIT" and finish["exit_code"] == 0 and
             finish["timed_out"] is False and finish["termination_reason"] is None and
             finish["error"] is None, "Actual fresh process failed: " + directory)
        for field in ("operation", "command", "cwd", "source_commit", "retry_permitted",
                      "timeout_seconds", "lean_limits"):
            need(intent[field] == finish[field], "Actual intent/exit mismatch: " + field)
        need(finish["operation"] == operation and finish["source_commit"] == AUTHORITY["source_commit"]
             and finish["retry_permitted"] is False and finish["timeout_seconds"] == limit and
             finish["lean_limits"] == {"rss_bytes": 8589934592, "wall_seconds": 1200},
             "Fresh resource or operation contract changed.")
        cmd = finish["command"]
        if directory == "official_verify":
            need(len(cmd) == 6 and cmd[:5] ==
                 ["python3", "tools/verify.py", "--changed", AUTHORITY["base"], "--report-json"] and
                 Path(cmd[5]).name == "verification.json", "Wrong original official command.")
        else:
            need(len(cmd) == 4 and cmd[:3] == ["lake", "env", "lean"] and
                 Path(cmd[3]).name == "TypeContracts.lean", "Wrong original type-audit command.")
        log = original("evidence/" + directory + "/output.log")
        need(finish["log_sha256"] == file_sha(log) and finish["log_bytes"] == log.stat().st_size,
             "Fresh actual process log mismatch.")
        if directory == "type_audit":
            need("sorryAx" not in log.read_text() and "declaration uses 'sorry'" not in log.read_text(),
                 "The exact original type audit reported an invalid axiom.")

    before = data("evidence/OBJECTS_AFTER_OFFICIAL.json")
    after = data("evidence/OBJECTS_AFTER_TYPE_AUDIT.json")
    need(before == after and
         original("evidence/OBJECTS_AFTER_OFFICIAL.json").read_bytes() ==
         original("evidence/OBJECTS_AFTER_TYPE_AUDIT.json").read_bytes(),
         "Original type audit changed the new accepted objects.")
    payload = carrier / "payload"
    new_ledger_path = original("payload/lean/.lake/kernel-replay-ok.json")
    new_ledger = json.loads(new_ledger_path.read_bytes())
    need(set(new_ledger) == set(modules) == set(before["module_objects"]),
         "The genuine fresh ledger has a different scope.")
    bound("payload/lean/.lake/kernel-replay-ok.json", before["ledger"])
    need(new_ledger == kernel["accepted_module_keys"] == acceptance["new_module_keys"],
         "Fresh actual report, receipt and new ledger keys differ.")
    closure_rows = {row["module"]: row for row in closure["modules"]}
    need(len(closure_rows) == len(closure["modules"]) == 11 and set(closure_rows) == set(modules) and
         closure["external_imports"] == ["Std"] and closure["unresolved_P196_imports"] == [],
         "Original dependency closure is incomplete.")
    need(closure["roots"] == ["P196.PaperAffineDynamics.Finite",
                             "P196.PaperInterfaceDictionary.Enumeration"],
         "Original import roots changed.")
    fresh_rows = {}
    permitted_cache = set()
    for module in modules:
        old = closure_rows[module]
        source_rel = "lean/" + module.replace(".", "/") + ".lean"
        stem = module.replace(".", "/")
        lib = "lean/.lake/build/lib/lean/" + stem
        ir = "lean/.lake/build/ir/" + stem
        source_path = original("payload/" + source_rel)
        raw = source_path.read_bytes()
        need(old["path"] == source_rel and old["bytes"] == len(raw) and
             old["sha256"] == sha(raw) == report["source_modules_sha256"][module] ==
             current_report["source_modules_sha256"][module] and
             member(repo, source_rel).read_bytes() == raw,
             "Original/fresh/current import source mismatch: " + module)
        need(source_imports(raw.decode()) == old["imports"],
             "Exact original import parser disagrees: " + module)
        need(all(not (dep == "P196" or dep.startswith("P196.")) or dep in closure_rows
                 for dep in old["imports"]), "Original closure is missing an import: " + module)
        obj = before["module_objects"][module]
        need(obj["olean"]["path"] == lib + ".olean" and obj["trace"]["path"] == lib + ".trace",
             "Fresh module object/trace paths changed.")
        bound("payload/" + lib + ".olean", obj["olean"])
        bound("payload/" + lib + ".trace", obj["trace"])
        key = replay_key(payload, module, profile["toolchain"])
        need(obj["accepted_module_key"] == new_ledger[module] == key,
             "Genuine new object/mandatory-trace key mismatch: " + module)
        candidates = {lib + suffix for suffix in LIB_SUFFIXES}
        candidates.update(ir + suffix for suffix in IR_SUFFIXES)
        permitted_cache.update(candidates)
        associated = sorted(relative for relative in candidates
                            if "payload/" + relative in inventory and relative != lib + ".olean")
        need(lib + ".trace" in associated, "Missing mandatory actual fresh trace.")
        if module in kernel["accepted_module_keys"]:
            need(key == kernel["accepted_module_keys"][module], "New selected key mismatch.")
        current_selected = current_report["phases"]["kernel_replay"]["accepted_module_keys"]
        if module in current_selected:
            need(current_selected[module] == current_ledger.get(module) == key,
                 "Fresh object conflicts with genuine current selected acceptance.")
            scope = "EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH"
        elif current_ledger.get(module) == key:
            scope = "EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT"
        else:
            scope = "IMPORT_DEPENDENCY_OBJECT_NO_SELECTED_REPLAY_CLAIM"
        fresh_rows[module] = {
            "module": module, "source": source_rel, "olean": lib + ".olean",
            "source_sha256": old["sha256"], "imports": old["imports"],
            "associated_files": associated, "official_replay_key": key, "replay_scope": scope,
        }
    actual_cache = {p[len("payload/"):] for p in inventory
                    if p.startswith(("payload/lean/.lake/build/lib/lean/",
                                     "payload/lean/.lake/build/ir/"))}
    need(actual_cache <= permitted_cache, "Unrelated build products in fresh carrier.")
    visited = set()
    pending = list(closure["roots"])
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        pending.extend(dep for dep in closure_rows[module]["imports"] if dep in closure_rows)
    need(visited == set(modules), "The original two-root closure is not exactly eleven modules.")

    added = {}
    files = {}
    overlap = []
    for module, row in fresh_rows.items():
        if module in current_modules:
            current = current_modules[module]
            need(current["source_sha256"] == row["source_sha256"] and
                 current["official_replay_key"] == row["official_replay_key"],
                 "Current import overlaps a different fresh object: " + module)
            for relative in (row["olean"], row["olean"][:-6] + ".trace"):
                need(relative in current_files, "Current overlap has no required trace/object.")
                old = current_files[relative]
                fresh = inventory["payload/" + relative]
                need(all(old[k] == fresh[k] for k in ("sha256", "bytes", "mode")),
                     "Current overlap bytes or modes differ: " + relative)
            overlap.append(module)
            continue
        added[module] = row
        for relative in [row["source"], row["olean"], *row["associated_files"]]:
            pin = dict(inventory["payload/" + relative], path=relative)
            if relative in current_files:
                need(all(current_files[relative][k] == pin[k] for k in ("sha256", "bytes", "mode")),
                     "Fresh import would replace an existing current file.")
            else:
                files[relative] = pin
    need("lean/.lake/kernel-replay-ok.json" not in files and
         all(p.startswith(("lean/P196/", "lean/.lake/build/lib/lean/P196/",
                           "lean/.lake/build/ir/P196/")) for p in files),
         "Fresh addition attempted a ledger, policy, registry or unrelated write.")
    need(file_sha(current_ledger_path) == current_ledger_sha and
         json.loads(current_ledger_path.read_bytes()) == current_ledger,
         "Current ledger changed during read-only authentication.")
    need(file_sha(mp) == AUTHORITY["carrier_manifest_sha256"],
         "Original fresh carrier manifest changed during authentication.")
    receipt = {
        "schema": "p196-new-fresh11-import-provenance/v1",
        "status": "AUTHENTICATED_NEW_ACCEPTANCE_FOR_EXACT_IMPORT_OBJECTS_ONLY",
        "authority": AUTHORITY, "independent_reviews": reviews,
        "integration_runtime_sha256": cfg["runtime_sha256"],
        "current_export_binding": cfg["current_export"],
        "new_manifest_sha256": AUTHORITY["carrier_manifest_sha256"],
        "new_acceptance_sha256": AUTHORITY["acceptance_sha256"],
        "new_report_sha256": AUTHORITY["report_sha256"],
        "genuine_new_ledger_sha256": file_sha(new_ledger_path),
        "genuine_new_module_keys": new_ledger,
        "missing_import_modules_added": sorted(added),
        "already_current_modules_reused_unchanged": sorted(overlap),
        "current_scope_is_derived_only_from_current_report_and_current_ledger": True,
        "current_original_ledger_sha256": current_ledger_sha,
        "current_ledger_entries_created_or_modified": False,
        "fresh_ledger_installed_or_merged": False,
        "historical_raw_ledger_recovery_claim": False,
        "selected_upstream_acceptance_relabelled": False,
        "new_build_or_replay": False,
        "separate_complete_carrier_required_for_authority": True,
        "durable_carrier": cfg["durable_carrier"],
    }
    need(cfg["durable_carrier"] == {
        "library_file_id": "libfile_f491254b9dd88191a1893365210d85d3",
        "backing_file_id": "file_00000000221091f891ab7e5ff8a9cdd0",
        "sha256": "4963de359b6be40e1e8711ac89987bb63b772943365f7c1e4e6692dfe40c59db",
        "bytes": 7888012,
        "git_metadata_commit": "4f2d41763c4dd8bdf95e5449166681932c18df4b",
    }, "The independently preserved new carrier reference changed.")
    return {"payload": payload, "files": files, "modules": added, "receipt": receipt}
