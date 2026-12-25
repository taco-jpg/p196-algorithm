#!/usr/bin/env python3
"""INACTIVE original-two import custody adapter.
The caller supplies the exact reviewed 242-input authority packet, all 240
already-restored inputs, and materialized original Git objects. This module
performs no transport, native proof execution, or ledger write.
"""
import hashlib
import stat
from pathlib import Path

import restore_imports as original

EXPECTED_NAMES = (
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
)
EXPECTED_OBJECTS = (
    ("0a81d226be9f53beb9fab5f0abc713b1b224ec098478ab2bee6f47fea3a8e8b0", 1658856),
    ("c9931260f37ca559f2ac431206b6a63520273bf74161f57988682d25f5a575ec", 1105024),
)
ORIGINAL_COMMIT = "def6acb40ca3de3e40f3f9aeb41711b3be0b617a"
REVIEW_HASH = "fcc82b4130f8a1aa831ea18461f71a52394cb5e37df66d562405b9bae8bd2776"
MANIFEST_HASH = "52bf8580c8d8817243d824048fcd09eaacce478393e8304a9121f419b9493088"
BOUNDARY_FIELDS = {
    "source_path", "source_sha256", "object_path", "object_sha256",
    "trace_path", "trace_sha256", "accepted_key",
}


def need(condition, message):
    if not condition:
        raise RuntimeError("Incoming2: " + message)


def checked_file(path, sha256, size=None):
    path = original.clean_root(path)
    original.regular(path)
    need(path.is_absolute() and path.resolve(strict=True) == path,
         "Noncanonical physical input")
    need(original.digest(path) == sha256, "Physical input hash differs")
    if size is not None:
        need(path.stat().st_size == size, "Physical input size differs")
    return path


def git_identity(path, expected):
    h = hashlib.sha1(b"blob " + str(path.stat().st_size).encode("ascii") + b"\0")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    need(h.hexdigest() == expected, "Original Git object identity differs")


def reviewed_authorities(authority_root, pins):
    authority_root = original.clean_root(authority_root)
    manifest_raw = original.pinned_file(authority_root, "SOURCE_MANIFEST.json", pins)
    need(hashlib.sha256(manifest_raw).hexdigest() == MANIFEST_HASH,
         "Exact reviewed 242-input manifest differs")
    manifest = original.parse_json(manifest_raw)
    need(manifest.get("self_excluded") is True and len(manifest["files"]) == 62,
         "Original source manifest shape differs")
    frozen = {str(authority_root / "SOURCE_MANIFEST.json"): MANIFEST_HASH}
    rows = {}
    for spec in manifest["files"]:
        name = original.relative(spec["path"])
        need(name not in rows and spec["mode"] == "100644", "Duplicate or nonregular authority")
        raw = original.pinned_file(authority_root, name, pins)
        need(len(raw) == spec["bytes"]
             and hashlib.sha256(raw).hexdigest() == spec["sha256"],
             "Original authority body differs: " + name)
        git_identity(authority_root / name, spec["git_blob"])
        rows[name] = spec
        frozen[str(authority_root / name)] = spec["sha256"]
    review_raw = original.pinned_file(
        authority_root, "INDEPENDENT_INPUT_CONTEXT_REVIEW.json", pins)
    need(hashlib.sha256(review_raw).hexdigest() == REVIEW_HASH,
         "Independent input-context review differs")
    review = original.parse_json(review_raw)
    need(review["status"] == "PASS_PROSPECTIVE_242_INPUT_UNION_SOURCE_REVIEW_INACTIVE"
         and review["candidate"]["source_manifest"]["sha256"] == MANIFEST_HASH
         and review["scope"]["prospective_old_inputs"] == 242
         and review["scope"]["genuine_existing_identity_records"] == 239
         and review["scope"]["pending_genuine_prerequisites"] == 3,
         "Review has the wrong authority or scope")
    frozen[str(authority_root / "INDEPENDENT_INPUT_CONTEXT_REVIEW.json")] = REVIEW_HASH
    added = original.parse_json(original.pinned_file(
        authority_root, "ADDED_ORIGINAL_INPUTS.json", pins))
    context = original.parse_json(original.pinned_file(
        authority_root, "RUNTIME_AND_CONTEXT_BINDINGS.json", pins))
    need(pins["runtime"] == context["current_runtime"],
         "Caller runtime contract differs from both original acceptances")
    imports = added["imports"]
    need(tuple(row["module"] for row in imports) == EXPECTED_NAMES,
         "Exact added import order differs")
    for row, object_identity in zip(imports, EXPECTED_OBJECTS):
        need((row["object"]["sha256"], row["object"]["bytes"]) == object_identity,
             "Original accepted object differs")
        need(row["trace"] is None and row["replay_key"] is None
             and row["object"]["original_filesystem_mode"] is None,
             "Original bare fields or unknown mode were replaced")
        need(row["source"]["commit"] == row["object"]["commit"] == ORIGINAL_COMMIT
             and row["source"]["repository"] == row["object"]["repository"]
             == "taco-jpg/p196-algorithm",
             "Original provider identity differs")
        need(len(row["acceptance"]["stages"]) == 3
             and [x["stage"] for x in row["acceptance"]["stages"]]
             == ["compile", "replay", "audit"]
             and all(x["exit_code"] == 0 for x in row["acceptance"]["stages"]),
             "Original three-stage acceptance differs")
    return authority_root, imports, frozen


def check_boundary(name, row, expected, frozen):
    need(isinstance(row, dict) and set(row) == BOUNDARY_FIELDS,
         "Dependency boundary needs the complete normalized physical record: " + name)
    for kind in ("source", "object"):
        sha = expected[kind + "_sha256"]
        need(row[kind + "_sha256"] == sha, "Dependency identity differs: " + name)
        path = checked_file(row[kind + "_path"], sha)
        need(path.stat().st_mode & 0o222 == 0,
             "Dependency source/object is writable: " + name)
        frozen[str(path)] = sha
    trace_sha = expected.get("trace_sha256")
    key = expected.get("accepted_key")
    need(row["trace_sha256"] == trace_sha and row["accepted_key"] == key,
         "Original trace/key semantics differ: " + name)
    if trace_sha is None:
        need(row["trace_path"] is None, "Synthetic trace for bare original")
    else:
        path = checked_file(row["trace_path"], trace_sha)
        need(path.stat().st_mode & 0o222 == 0, "Original trace is writable")
        frozen[str(path)] = trace_sha


def restore_incoming_imports(authority_root, pins, payload_root,
                             import_root, evidence_root, existing):
    authority_root, imports, frozen = reviewed_authorities(authority_root, pins)
    payload_root, import_root, evidence_root = map(
        original.clean_root, (payload_root, import_root, evidence_root))
    need(isinstance(existing, dict) and len(existing) == 240
         and not any(name in existing for name in EXPECTED_NAMES),
         "Exactly the already-restored 240 inputs are required")
    need(not import_root.exists() and not evidence_root.exists(),
         "New import/evidence roots already exist")
    roots = (authority_root, payload_root, import_root, evidence_root)
    need(not any(a == b or a in b.parents or b in a.parents
                 for i, a in enumerate(roots) for b in roots[i + 1:]),
         "Authority, payload, import, and evidence roots overlap")
    for row in existing.values():
        need(isinstance(row, dict) and set(row) == BOUNDARY_FIELDS,
             "Existing physical boundary shape differs")
        for key in ("source_path", "object_path", "trace_path"):
            if row[key] is not None:
                path = original.clean_root(row[key])
                need(not any(root == path or root in path.parents
                             or path in root.parents
                             for root in (import_root, evidence_root)),
                     "New output root overlaps an existing input")
    original.mkdir(import_root)
    original.mkdir(evidence_root)
    receipt = {
        "schema": "p196-original-two-import-intake-v1", "status": "restoring",
        "old_native_processes": 0, "new_ledger_keys": 0, "ledger_merged": False,
        "native_commands_run": 0, "provider_transfers_by_adapter": 0,
        "modules": [], "baseline_input_count": 240, "resulting_input_count": 242,
        "review_sha256": REVIEW_HASH, "manifest_sha256": MANIFEST_HASH,
        "original_modes": "UNKNOWN_NOT_IN_PUBLICATION_RECORD",
        "installed_mode_policy": "CURRENT_READONLY_NORMALIZATION_NOT_ORIGINAL_EVIDENCE",
    }
    try:
        boundaries = dict(existing)
        snapshot = {}
        for row in imports:
            name = row["module"]
            contract = row["full_original_dependency_contract"]
            need(len(contract) == (5 if name == EXPECTED_NAMES[0] else 10),
                 "Original full dependency count differs")
            for dependency, expected in contract.items():
                need(dependency in boundaries, "Missing actual dependency: " + dependency)
                check_boundary(dependency, boundaries[dependency], expected, frozen)
            source_spec, object_spec = row["source"], row["object"]
            source = checked_file(
                authority_root / original.relative(source_spec["complete_body"]),
                source_spec["sha256"], source_spec["bytes"])
            obj = checked_file(
                payload_root / original.relative(object_spec["path"]),
                object_spec["sha256"], object_spec["bytes"])
            git_identity(source, source_spec["git_blob"])
            git_identity(obj, object_spec["git_blob"])
            need(original.lean_imports(source.read_bytes()) == row["imports"],
                 "Original source import boundary differs")
            dest_source = evidence_root / original.module_path(name, ".lean")
            dest_object = import_root / original.module_path(name, ".olean")
            original.copy_exact(source, dest_source, source_spec["sha256"], source_spec["bytes"])
            original.copy_exact(obj, dest_object, object_spec["sha256"], object_spec["bytes"])
            frozen[str(dest_source)] = source_spec["sha256"]
            snapshot[original.module_path(name, ".olean")] = object_spec["sha256"]
            boundaries[name] = {
                "source_path": str(dest_source), "source_sha256": source_spec["sha256"],
                "object_path": str(dest_object), "object_sha256": object_spec["sha256"],
                "trace_path": None, "trace_sha256": None, "accepted_key": None,
            }
            receipt["modules"].append({
                "module": name, "imports": row["imports"], **boundaries[name],
                "source_bytes": source_spec["bytes"], "object_bytes": object_spec["bytes"],
                "original_filesystem_mode": None, "installed_object_mode": 0o444,
                "acceptance": row["acceptance"],
                "provider": object_spec, "full_original_dependency_contract": contract,
            })
        need(len(boundaries) == 242 and len(snapshot) == 2,
             "Resulting exact import union differs")
        copies = []
        for index, (name, sha) in enumerate(sorted(frozen.items())):
            source = checked_file(name, sha)
            dest = evidence_root / "original-authorities" / ("%04d.bin" % index)
            original.copy_exact(source, dest, sha, source.stat().st_size)
            copies.append({
                "original_path": str(source), "path": str(dest),
                "sha256": sha, "bytes": source.stat().st_size,
            })
        for row in copies:
            frozen[row["path"]] = row["sha256"]
        original.freeze_imports(import_root)
        original.verify_unchanged(import_root, snapshot)
        receipt.update(status="passed", snapshot=snapshot, frozen_files=frozen,
                       separate_original_authority_copies=copies)
        original.write_json(evidence_root / "intake.json", receipt)
        return {
            "root": str(import_root), "evidence": str(evidence_root),
            "snapshot": snapshot, "manifest_sha256": MANIFEST_HASH,
            "review_sha256": REVIEW_HASH,
        }
    except Exception as error:
        receipt.update(status="failed", error_type=type(error).__name__, error=str(error))
        original.write_json(evidence_root / "intake.json", receipt)
        raise


def bind_incoming_imports(authority_root, pins, incoming, frozen):
    _, imports, authorities = reviewed_authorities(authority_root, pins)
    root = original.clean_root(incoming["root"])
    evidence = original.clean_root(incoming["evidence"])
    receipt_path = evidence / "intake.json"
    original.regular(receipt_path)
    receipt = original.parse_json(receipt_path.read_bytes())
    need(receipt.get("status") == "passed"
         and receipt.get("old_native_processes") == 0
         and receipt.get("native_commands_run") == 0
         and receipt.get("provider_transfers_by_adapter") == 0
         and receipt.get("new_ledger_keys") == 0
         and receipt.get("ledger_merged") is False
         and receipt.get("baseline_input_count") == 240
         and receipt.get("resulting_input_count") == 242
         and receipt.get("review_sha256") == incoming["review_sha256"] == REVIEW_HASH
         and receipt.get("manifest_sha256") == incoming["manifest_sha256"] == MANIFEST_HASH
         and receipt.get("snapshot") == incoming["snapshot"]
         and len(receipt["modules"]) == 2,
         "Original-two intake receipt changed")
    original.verify_unchanged(root, incoming["snapshot"])
    frozen.update(authorities)
    frozen.update(receipt["frozen_files"])
    frozen[str(receipt_path)] = original.digest(receipt_path)
    plan, graph = {}, {}
    for expected, actual in zip(imports, receipt["modules"]):
        name = expected["module"]
        relative = original.module_path(name, ".olean")
        source = evidence / original.module_path(name, ".lean")
        obj = root / relative
        need(actual["module"] == name
             and actual["source_path"] == str(source)
             and actual["object_path"] == str(obj)
             and actual["source_sha256"] == expected["source"]["sha256"]
             and actual["object_sha256"] == expected["object"]["sha256"]
             == incoming["snapshot"][relative]
             and actual["trace_path"] is None and actual["trace_sha256"] is None
             and actual["accepted_key"] is None
             and actual["original_filesystem_mode"] is None
             and actual["installed_object_mode"] == 0o444
             and actual["acceptance"] == expected["acceptance"]
             and actual["provider"] == expected["object"]
             and actual["full_original_dependency_contract"]
             == expected["full_original_dependency_contract"],
             "Original-two identity or provenance changed")
        checked_file(source, expected["source"]["sha256"], expected["source"]["bytes"])
        checked_file(obj, expected["object"]["sha256"], expected["object"]["bytes"])
        need(stat.S_IMODE(obj.stat().st_mode) == 0o444,
             "Installed readonly normalization changed")
        dependencies = original.lean_imports(source.read_bytes())
        need(dependencies == actual["imports"] == expected["imports"],
             "Original-two source graph changed")
        plan[relative] = {"target": str(obj), "object_sha256": expected["object"]["sha256"]}
        graph[name] = [n for n in dependencies if n.startswith(("P196.", "P196Research13."))]
    for name, sha in frozen.items():
        checked_file(name, sha)
    return plan, graph
