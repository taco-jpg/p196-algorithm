#!/usr/bin/env python3
"""Render isolated D4-cohort workflow sources from actual frozen inputs only.

This tool never runs a workflow, helper, intake, compiler, checker, predicate,
Git command, archive extractor, network request or proof. All inputs are
read-only. Only a fresh output directory is written. Original wrapper394b
remains responsible for actual hosted source/runtime/intake validation.
"""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import textwrap
import traceback

REPOSITORY = "taco-jpg/p196-algorithm"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_PLAN = {
    "path": "research/ci/e8_prefix_certificate_recovery/native10_source_pins.json",
    "sha256": "bc9288f6ef2522e5672ebb4e11ad4350bde30eb3befd80664254080687169f4d",
    "bytes": 422261,
}
WRAPPER = "394b6768add96b4b6ddd3f6820d2432b18306830b36fadfcc0e2a219ec0126a4"
STAGER = "a19a753e3ef46e01f5564e876ffca43795267f590528d48ce80a4711f4ff463f"
B9 = "b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5"
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
PARAMETER = "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
D3_NS = "NeutralNineCap.RangeAssemblies.DepthThreeSource"
D3_MODULE = "P196." + D3_NS
D3_GROUPS = [D3_MODULE + ".Grouped.L000G" + str(i).zfill(6) for i in range(5)]
D4_INVENTORY = "62660ad9f48c10f7798314532e68098725a9495ebbf1a5e13e2f36388f360590"
ASSEMBLER = "87ff37c8fd347728da9c5e016d2a528da7051775412d57c6e14351e577db1be0"
NEW = "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"
INTAKE_STATUS = "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
PIN_KEYS = {"path", "sha256", "bytes"}
PARENT_KEYS = {"pairs", "source_plan_sha256", "intake_receipt_sha256", "modules_sha256"}
SHARED_NAMES = (
    "target_universe", "target_universe_review", "d4_source_inventory",
    "d3_input_manifest", "d3_source_manifest",
)
REFERENCES = {
    "history/research-e8-hosted-native10.yml": (
        "d02e148b6c68c06d226bdcd03086bd0d0d6b27b6181be7b60f9cc92f4b3e42f2", 9753),
    "history/wrapper_plan.native10.json": (
        "c58ba19e8fa693e63c293a9034f9e419cd02e3f2098573a733aac6691907181d", 16076),
    "references/hosted_native_d4_cohort_wrapper.py": (
        WRAPPER, 20255),
    "references/wrapper_source_review.frontier_audit.json": (
        "351731a538c5093218c26d4468351eefc5ff209d7e0994f4d9bab463fee76c48", 6227),
    "references/SHARED_UNIVERSE_CONTRACT.json": (
        "96b3717cf838e23e140acf24cbe380a5c45dfe983992bb8fd11bfef72f3da41a", 6221),
    "template/hosted_cohort.yml.in": (
        "740b3a99d7724ff03243ce4853b8d374f35f2eb7d0f25bea3b946871f268c0ac", 9501),
    "EXACT_TEMPLATE_REPLACEMENTS.json": (
        "a9fecf91540e07f516076bcb88a58439233e388250c3f8f1dc391f4b9df451a4", 3097),
}
READS = {}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def positive_int(value, maximum=None):
    require(type(value) is int and value > 0, "Expected positive integer")
    require(maximum is None or value <= maximum, "Integer exceeds source bound")
    return value


def hex_value(value, length=64):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + r"}", value),
            "Invalid lower-case hash")
    return value


def relative(value):
    require(isinstance(value, str) and len(value) <= 512, "Invalid path")
    require(re.fullmatch(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*", value), "Unsafe path")
    path = PurePosixPath(value)
    require(not path.is_absolute() and str(path) == value, "Noncanonical path")
    require(all(part not in (".", "..") for part in path.parts), "Traversal path")
    return value


def directory(value):
    path = Path(value).absolute()
    require(path == path.resolve() and path.is_dir() and not path.is_symlink(),
            "Input root must be an existing canonical directory")
    return path


def at(root, value, must_exist=True):
    rel = relative(value)
    path = root
    for part in PurePosixPath(rel).parts:
        path = path / part
        require(not path.is_symlink(), "Symlink input/output component")
    require(path.resolve().is_relative_to(root), "Path escapes root")
    if must_exist:
        require(path.is_file() and stat.S_ISREG(path.stat().st_mode), "Missing regular file")
    return path


def file_hash(path):
    digest = hashlib.sha256()
    length = 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
            length += len(block)
    return digest.hexdigest(), length


def pin_shape(binding):
    require(isinstance(binding, dict) and set(binding) == PIN_KEYS, "Wrong descriptor fields")
    relative(binding["path"])
    hex_value(binding["sha256"])
    require(type(binding["bytes"]) is int and 0 <= binding["bytes"] <= 2 * 1024**3,
            "Invalid file byte count")
    return binding


def checked(root, binding, read=False):
    pin_shape(binding)
    path = at(root, binding["path"])
    before = path.stat()
    require(before.st_size == binding["bytes"], "File length mismatch: " + str(path))
    digest, length = file_hash(path)
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns)
            == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
            "Input changed while hashing")
    require((digest, length) == (binding["sha256"], binding["bytes"]), "File hash mismatch")
    previous = READS.get(str(path))
    require(previous is None or previous == (digest, length), "Conflicting path bindings")
    READS[str(path)] = (digest, length)
    if read:
        require(length <= 64 * 1024**2, "Metadata/source file too large")
        data = path.read_bytes()
        require((hashlib.sha256(data).hexdigest(), len(data)) == (digest, length),
                "Input changed before read")
        return data
    return path


def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def json_bytes(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique_object)


def checked_json(root, binding):
    return json_bytes(checked(root, binding, read=True))


def bytes_pin(path, data):
    return {"path": relative(path), "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}


def all_reads_unchanged():
    for name, expected in READS.items():
        path = Path(name)
        require(path.is_file() and not path.is_symlink(), "Input disappeared or became symlink")
        require(file_hash(path) == expected, "Immutable input changed")


def write_new(path, data):
    require(not os.path.lexists(path), "Output already exists")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    require(file_hash(path) == (hashlib.sha256(data).hexdigest(), len(data)), "Output readback")


def save_json_new(path, value):
    write_new(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8"))


def references(package):
    texts = {}
    for name, (digest, length) in REFERENCES.items():
        texts[name] = checked(package, {"path": name, "sha256": digest, "bytes": length},
                              read=True).decode("utf-8")
    original = texts["history/research-e8-hosted-native10.yml"]
    template = texts["template/hosted_cohort.yml.in"]
    changes = json_bytes(texts["EXACT_TEMPLATE_REPLACEMENTS.json"].encode())
    work = original
    for change in changes["replacements"]:
        require(work.count(change["old"]) == change["count"], "Baseline replacement count")
        work = work.replace(change["old"], change["new"])
    require(work == template, "Template differs from declared derivative")
    for change in reversed(changes["replacements"]):
        require(work.count(change["new"]) == change["count"], "Template inverse count")
        work = work.replace(change["new"], change["old"])
    require(work == original and changes["inverse_exact"] is True, "Template inverse failed")
    review = json_bytes(texts["references/wrapper_source_review.frontier_audit.json"].encode())
    require(review["status"] == "PASS_SOURCE_CONTROL_REVIEW_ONLY_NOT_IMPORTED_OR_INVOKED"
            and review["source"]["sha256"] == WRAPPER and review["source"]["bytes"] == 20255
            and review["blockers"] == [], "Wrapper source review missing")
    return (template, changes, json_bytes(texts["history/wrapper_plan.native10.json"].encode()),
            json_bytes(texts["references/SHARED_UNIVERSE_CONTRACT.json"].encode()))


def bundle_header(path, common):
    with path.open("rb") as stream:
        header = []
        total = 0
        while True:
            line = stream.readline(8193)
            total += len(line)
            require(line and len(line) <= 8192 and total <= 65536, "Invalid bundle header")
            if line == b"\n":
                break
            header.append(line.decode("ascii").rstrip("\n"))
    require(header[0] == "# v2 git bundle", "Original Git v2 bundle required")
    prerequisites = [line for line in header[1:] if line.startswith("-")]
    heads = [line for line in header[1:] if not line.startswith("-")]
    require(len(prerequisites) == len(heads) == 1, "Bundle must have sole base and sole head")
    require(prerequisites[0].split(" ", 1)[0] == "-" + BASE, "Wrong public prerequisite")
    fields = heads[0].split(" ")
    require(len(fields) == 2 and fields[0] == common["source_commit"], "Wrong bundle head")
    require(re.fullmatch(r"refs/heads/[A-Za-z0-9][A-Za-z0-9_/-]{0,127}", fields[1])
            and ".." not in fields[1] and "//" not in fields[1], "Unsafe bundle ref")
    return {"prerequisite": BASE, "head": fields[0], "ref": fields[1],
            "tree_verification": "MANDATORY_UNCHANGED_WRAPPER_NATIVE_BUNDLE_AT_EXECUTION"}


def opaque_parts(controls, descriptor, archive, expected_schema=None):
    """Hash original opaque parts in order without writing or interpreting a ZIP."""
    pin_shape(archive)
    manifest = checked_json(controls, descriptor)
    require(set(manifest) == {"schema", "archive_bytes", "archive_sha256", "chunk_bytes", "parts"},
            "Wrong original parts ABI")
    require(isinstance(manifest["schema"], str)
            and re.fullmatch(r"e8-[a-z0-9-]+-opaque-parts-v1", manifest["schema"]), "Parts schema")
    if expected_schema is not None:
        require(manifest["schema"] == expected_schema, "Changed original base parts schema")
    require(manifest["archive_bytes"] == archive["bytes"]
            and manifest["archive_sha256"] == archive["sha256"], "Archive/parts mismatch")
    positive_int(archive["bytes"], 2 * 1024**3)
    require(manifest["chunk_bytes"] == 4194304, "Original 4MiB opaque parts required")
    parts = manifest["parts"]
    expected_count = (archive["bytes"] + 4194303) // 4194304
    require(isinstance(parts, list) and len(parts) == expected_count, "Parts count")
    digest, length = hashlib.sha256(), 0
    parent = PurePosixPath(descriptor["path"]).parent
    for index, item in enumerate(parts):
        require(set(item) == {"path", "sha256", "bytes", "index"} and type(item["index"]) is int
                and item["index"] == index, "Wrong ordered part")
        require(item["path"] == "part-" + str(index).zfill(3) + ".bin", "Wrong part name")
        wanted = min(4194304, archive["bytes"] - length)
        require(item["bytes"] == wanted, "Wrong part length")
        pin = {"path": str(parent / item["path"]), "sha256": item["sha256"], "bytes": wanted}
        path = checked(controls, pin)
        part_digest, part_length = hashlib.sha256(), 0
        with path.open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                part_digest.update(block)
                digest.update(block)
                part_length += len(block)
                length += len(block)
        require((part_digest.hexdigest(), part_length) == (item["sha256"], wanted),
                "Part changed during ordered hash")
    require((digest.hexdigest(), length) == (archive["sha256"], archive["bytes"]),
            "Original complete archive hash mismatch")
    return {"manifest": descriptor, "archive": archive, "parts": len(parts),
            "archive_interpreted": False, "archive_written": False}


def actual_parent(inputs, spec, base_plan):
    parent = spec["common_parent"]
    require(set(parent) == PARENT_KEYS, "Wrong actual parent tuple")
    positive_int(parent["pairs"])
    for key in PARENT_KEYS - {"pairs"}:
        hex_value(parent[key])
    descriptors = spec["parent_metadata"]
    require(set(descriptors) == {"source_plan", "intake_receipt", "modules"}, "Parent metadata")
    for name, key in (("source_plan", "source_plan_sha256"),
                      ("intake_receipt", "intake_receipt_sha256"), ("modules", "modules_sha256")):
        require(descriptors[name]["sha256"] == parent[key], "Parent metadata hash")
    plan = checked_json(inputs, descriptors["source_plan"])
    receipt = checked_json(inputs, descriptors["intake_receipt"])
    modules = checked_json(inputs, descriptors["modules"])
    require(isinstance(modules, dict) and len(modules) == parent["pairs"], "Actual map count")
    require(receipt["status"] == INTAKE_STATUS and receipt["pairs"] == parent["pairs"]
            and receipt["source_plan_sha256"] == parent["source_plan_sha256"]
            and receipt["modules_sha256"] == parent["modules_sha256"], "Actual parent receipt")
    require(all(type(receipt[k]) is int and receipt[k] == 0 for k in
                ("compilers_invoked", "checkers_invoked", "graph_queries_invoked")),
            "Parent must be original metadata-only intake")
    for key in ("intake_path", "intake_sha256", "utility_path", "utility_sha256", "runtime", "limits"):
        require(plan[key] == base_plan[key], "Actual parent control mismatch: " + key)
    # Hash-bound original map only; do not read inherited source/object files here.
    for name, item in base_plan["modules"].items():
        require(name in modules and modules[name]["source_sha256"] == item["sha256"],
                "Actual native10 prerequisite missing or different")
    return parent, modules


def shared_universe(frozen, spec, interface, staging):
    shared = spec["shared_evidence"]
    require(set(shared) >= set(SHARED_NAMES), "Missing shared descriptors")
    require(set(shared) <= set(SHARED_NAMES) | {"d3_manifest_build_receipt"},
            "Unexpected shared descriptor")
    require(shared == staging["shared_evidence"], "Staging/shared evidence differs")
    values = {name: checked_json(frozen, descriptor) for name, descriptor in shared.items()}
    universe = values["target_universe"]
    rules = interface["universe"]
    require(set(universe) == set(rules["exact_keys"]), "Universe fields differ from96b")
    require(universe["schema"] == rules["schema"] and universe["status"] == rules["status"],
            "Universe source-only status")
    require(universe["common_parent"] == spec["common_parent"], "Universe parent mismatch")
    require(universe["parameter"] == PARAMETER and universe["d3_namespace"] == D3_NS,
            "Changed explicit higher-depth parameter")
    require(universe["d4_inventory_sha256"] == D4_INVENTORY
            and universe["assembly_generator_sha256"] == ASSEMBLER, "Universe source identities")
    require(shared["d4_source_inventory"]["sha256"] == D4_INVENTORY, "D4 inventory identity")
    for field, descriptor in (("d3_input_manifest_sha256", "d3_input_manifest"),
                              ("d3_assembly_manifest_sha256", "d3_source_manifest")):
        require(universe[field] == shared[descriptor]["sha256"], "Actual D3 manifest mismatch")
    review = values["target_universe_review"]
    require(review["schema"] == interface["review"]["schema"]
            and review["status"] == interface["review"]["status"], "Universe review status")
    require(review["universe_sha256"] == shared["target_universe"]["sha256"]
            and review["universe_bytes"] == shared["target_universe"]["bytes"],
            "Universe review byte binding")
    for key in ("d4_inventory_sha256", "assembly_generator_sha256", "parameter",
                "d3_input_manifest_sha256", "d3_assembly_manifest_sha256"):
        require(review[key] == universe[key], "Universe review field: " + key)
    require(review["approved_role_counts"] == {"d3_group": 5, "d3_full": 1, "d4_leaf": 233}
            and review["source_only"] is True and review["acceptance_claimed"] is False
            and isinstance(review["reviewer"], str) and review["reviewer"], "Source review scope")
    rows = universe["targets"]
    require(isinstance(rows, list) and len(rows) == 239, "Target universe size")
    names, roles, d3_cursor, d4_cursor = {}, [], 0, 0
    for index, row in enumerate(rows):
        require(set(row) == set(rules["target_exact_keys"]), "Target universe record fields")
        require(row["parameter"] == PARAMETER, "Target parameter mismatch")
        item = row["source_binding"]
        wanted_keys = set(rules["source_binding"]["common_keys"])
        role = "d3_group" if index < 5 else ("d3_full" if index == 5 else "d4_leaf")
        if role == "d4_leaf":
            wanted_keys.update(rules["source_binding"]["d4_extra_keys"])
        require(set(item) == wanted_keys and row["role"] == role, "Source-binding schema/order")
        name = item["module"]
        require(isinstance(name, str) and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", name)
                and name not in names, "Duplicate/invalid module")
        relative(item["path"])
        hex_value(item["sha256"])
        positive_int(item["bytes"])
        require(item["classification"] == NEW and item["definition_only"] is False
                and item["new_mathematical_credit"] is True, "Changed original target classification")
        require(isinstance(item["imports"], list) and len(item["imports"]) == len(set(item["imports"])),
                "Duplicate imports")
        require(isinstance(item["endpoints"], list)
                and len(item["endpoints"]) == (2 if role == "d3_full" else 1)
                and len(set(item["endpoints"])) == len(item["endpoints"]), "Endpoint counts")
        r = item["range"]
        require(type(row["start"]) is int and row["start"] >= 0, "Range start")
        positive_int(row["count"])
        require(r == {"kind": "source" if role == "d4_leaf" else "source_assembly",
                      "depth": 4 if role == "d4_leaf" else 3, "start": row["start"],
                      "count": row["count"], "parameter": PARAMETER}, "Exact range ABI")
        if role == "d3_group":
            require(name == D3_GROUPS[index] and row["start"] == d3_cursor, "D3 group order/gap")
            d3_cursor += row["count"]
        elif role == "d3_full":
            require(name == D3_MODULE and row["start"] == 0 and row["count"] == d3_cursor == 78964,
                    "D3 final complete interval")
        else:
            require(row["start"] == d4_cursor and row["count"] <= 1024, "D4 interval gap/bound")
            require(item["public_parameter"] == PARAMETER, "D4 public parameter")
            d4_cursor += row["count"]
        names[name] = row
        roles.append(role)
    require(d4_cursor == 237443 and sum(len(r["source_binding"]["endpoints"]) for r in rows) == 240,
            "Complete universe domain/endpoints")
    return shared, universe, names


def unchanged_proof_controls(plan, base):
    for key in ("runner_sha256", "intake_sha256", "utility_sha256", "intake_path", "utility_path",
                "runtime", "limits", "execution_mode", "historical_attempts"):
        require(plan[key] == base[key], "Proof control changed: " + key)
    require((plan["runner_sha256"], plan["intake_sha256"], plan["utility_sha256"]) == (B9, B00, UTILITY),
            "Original proof controller pins")
    require(plan["execution_mode"] == "native", "Wrong execution mode")


def actual_staging(inputs, spec, parent):
    staging = checked_json(inputs, spec["staging_receipt"])
    require(staging["schema"] == "e8-d4-cohort-source-staging-review-v1"
            and staging["status"] == "STAGED_SOURCE_ONLY_NOT_RUN"
            and staging["helper_sha256"] == STAGER, "Actual a19a staging receipt required")
    require(staging["native_input"] == parent and staging["base_plan_sha256"] == BASE_PLAN["sha256"],
            "Staging parent/base binding")
    require(staging["source_interval_overlap"] is False and staging["import_closure_pass"] is True
            and staging["same_original_cohort_dependency_order"] is True
            and staging["all_new_targets_uncompiled"] is True
            and staging["all_accepted_source_files_preserved"] is True, "Staging controls")
    require(all(staging[key] is False for key in ("compiler_invoked", "checker_invoked",
                "intake_invoked", "generator_invoked", "predicate_evaluated", "catalog_invoked",
                "git_mutation", "source_commit_or_context_created", "fanin_invoked")),
            "Unexpected action in staging receipt")
    return staging


def cohort_source_plan(frozen, wrapper, cohort, staging, parent, modules, rows, shared, base):
    cid = cohort["id"]
    proof = wrapper["proof"]
    descriptor = {"path": proof["plan_path"], "sha256": proof["plan_sha256"], "bytes": proof["plan_bytes"]}
    require(staging["source_plan_outputs"][cid] == descriptor, "Actual staged plan pin differs")
    plan = checked_json(frozen, descriptor)
    unchanged_proof_controls(plan, base)
    require(plan["status"] == "SOURCE_READY_NOT_RUN" and plan["native_input"] == parent,
            "Proof plan must retain source-only state and actual parent")
    order = proof["target_order"]
    require(plan["target_order"] == order and set(plan["modules"]) == set(order),
            "Exact frozen target order")
    require(plan["branch"] == "e8-native-source/" + cid, "Actual native source branch label")
    metadata = plan["native_d4_cohort_staging"]
    require(metadata["cohort_id"] == cid and metadata["shared_evidence"] == shared
            and metadata["specification_sha256"] == staging["specification_sha256"],
            "Source plan/a19a staging context differs")
    require(metadata["explicit_selected_cohorts"] == staging["cohort_selections"]
            and metadata["all_new_targets_uncompiled"] is True
            and metadata["new_acceptance_claimed"] is False
            and metadata["same_batch_predecessors_require_successful_strict_gates"] is True
            and metadata["fanin_adapter_is_not_an_input_or_control"] is True,
            "Source-plan cohort/acceptance boundary")
    selected = [c for c in staging["cohort_selections"] if c["id"] == cid]
    require(len(selected) == 1 and selected[0]["target_order"] == order
            and selected[0]["output_plan_path"] == proof["plan_path"], "Selection/order mismatch")
    require(order == [n for n in rows if n in set(order)], "Universe order must be preserved")
    require(len(order) == len(set(order)) and set(order).isdisjoint(modules), "Repeated accepted target")
    evidence = plan["evidence"]
    require(all(item in evidence for item in shared.values()), "Missing shared descriptor in original plan")
    ready, seen_sources, endpoints = set(modules), [], []
    for name in order:
        require(name in rows, "Target outside exact239 universe")
        row, item = rows[name], plan["modules"][name]
        require(item == row["source_binding"], "Full original source-binding mismatch")
        require(all(dep in ready for dep in item["imports"] if dep.startswith("P196.")),
                "Future sibling cannot satisfy an original cohort import")
        if name == D3_MODULE:
            require(all(group in ready for group in D3_GROUPS), "D3 final lacks same-cohort/actual groups")
        pin = {k: item[k] for k in ("path", "sha256", "bytes")}
        data = checked(frozen, pin, read=True)
        text = data.decode("utf-8")
        imports = [word for line in re.findall(r"^import[ \t]+(.+)$", text, re.M)
                   for word in line.split()]
        require(imports == item["imports"], "Frozen source import declaration differs")
        ready.add(name)
        seen_sources.append(pin)
        endpoints.extend(item["endpoints"])
    counts = plan["target_counts"]
    require(counts == {"modules": len(order), "restoration_modules": 0,
                      "new_proof_modules": len(order), "literal_data_modules": 0,
                      "printed_endpoints": len(endpoints), "restored_endpoints": 0,
                      "new_endpoints": len(endpoints)}, "Exact proof target counts")
    require(proof["endpoint_counts"] == [len(plan["modules"][n]["endpoints"]) for n in order]
            and proof["endpoint_count"] == len(endpoints)
            and selected[0]["expected_endpoint_count"] == len(endpoints), "Audited endpoint inventory")
    require(plan["scope"]["cohort_id"] == cid and plan["scope"]["graph_query"] is False
            and plan["scope"]["public_parameter"] == PARAMETER, "Changed mathematical scope")
    return plan, descriptor, seen_sources


def wrapper_plan(controls, inputs, cohort, baseline, common, parent):
    require(set(cohort) == {"id", "wrapper_plan", "delta_reassembler_review"}, "Cohort input fields")
    cid = cohort["id"]
    require(isinstance(cid, str) and re.fullmatch(r"[a-z][a-z0-9_]{0,31}", cid), "Unsafe cohort id")
    key = "e8-hosted-d4-" + cid
    prefix = "research/ci/e8_hosted_d4_" + cid + "_v1"
    workflow_path = ".github/workflows/research-" + key + ".yml"
    require(cohort["wrapper_plan"]["path"] == prefix + "/wrapper_plan.json", "Wrapper plan location")
    plan = checked_json(controls, cohort["wrapper_plan"])
    require(set(plan) == set(baseline) | {"cohort_id"}, "Wrapper plan ABI changed")
    require(plan["schema"] == "e8-hosted-native-d4-cohort-wrapper-plan-v1"
            and plan["binding_status"] == "FROZEN_READY" and plan["pending_bindings"] == [],
            "Actual frozen wrapper plan required")
    require(plan["cohort_id"] == cid and plan["repository"] == REPOSITORY
            and plan["branch"] == "research/" + key and plan["workflow_path"] == workflow_path,
            "Distinct derived cohort publication identity")
    require(not os.path.lexists(at(controls, workflow_path, must_exist=False)),
            "Workflow already exists in inputs; new output cannot overwrite it")
    require(plan["accepted_input"] == parent, "Wrapper actual parent tuple")
    require(plan["runtime_artifact"] == baseline["runtime_artifact"]
            and plan["limits"] == baseline["limits"], "Original runtime/budgets changed")
    require(plan["wrapper"] == {"path": prefix + "/hosted_native_d4_cohort_wrapper.py",
                               "sha256": WRAPPER, "bytes": 20255}, "Reviewed wrapper identity")
    checked(controls, plan["wrapper"])
    helpers = plan["helpers"]
    require(set(helpers) == set(baseline["helpers"]), "Helper set changed")
    fixed_paths = ("base_content_transport", "download", "installer", "packer", "parts_reconstruction")
    for name in fixed_paths:
        require(helpers[name] == baseline["helpers"][name], "Original prefix6 helper changed")
    require(helpers["content_transport"] == {
        "path": prefix + "/intake_delta_content_transport.py",
        "sha256": baseline["helpers"]["content_transport"]["sha256"],
        "bytes": baseline["helpers"]["content_transport"]["bytes"]}, "Original dd5 bytes required")
    require(helpers["delta_parts_reconstruction"]["path"] == prefix + "/reassemble_delta_parts.py",
            "Delta parts helper path")
    for descriptor in helpers.values():
        checked(controls, descriptor)
    helper_review = checked_json(inputs, cohort["delta_reassembler_review"])
    helper_source = helper_review["source"]
    require(isinstance(helper_review["status"], str) and helper_review["status"].startswith("PASS")
            and isinstance(helper_review["reviewer"], str) and helper_review["reviewer"],
            "Actual independent delta helper source review required")
    require(helper_source["sha256"] == helpers["delta_parts_reconstruction"]["sha256"]
            and helper_source["bytes"] == helpers["delta_parts_reconstruction"]["bytes"],
            "Delta helper review pin mismatch")
    proof = plan["proof"]
    require(set(proof) == set(baseline["proof"]), "Original proof binding fields changed")
    for name in ("base_commit", "checker_sha256", "checker_source_commit", "compiler_sha256",
                 "controller_sha256", "intake_sha256", "utility_sha256"):
        require(proof[name] == baseline["proof"][name], "Proof/runtime pin changed")
    require(proof["base_commit"] == BASE and proof["controller_sha256"] == B9
            and proof["intake_sha256"] == B00 and proof["utility_sha256"] == UTILITY,
            "Original native controls required")
    require(proof["accepted_input_pairs"] == parent["pairs"], "Wrapper parent count")
    positive_int(proof["target_count"], 239)
    require(isinstance(proof["target_order"], list)
            and len(proof["target_order"]) == proof["target_count"]
            and len(set(proof["target_order"])) == proof["target_count"], "Cohort target order")
    for key_name in ("source_commit", "source_tree", "source_bundle", "base_commit"):
        require(proof[key_name] == common[key_name], "Common source freeze differs")
    checked(controls, proof["source_bundle"])
    transport = plan["intake_transport"]
    require(set(transport) == set(baseline["intake_transport"]), "Transport metadata ABI changed")
    for name in ("archive", "parts_manifest", "manifest_sha256", "inventory",
                 "base_inventory_counts_preserved_as_history"):
        require(transport[name] == baseline["intake_transport"][name], "Original base243 changed")
    checked(controls, transport["inventory"])
    delta_parts = transport["delta_parts_manifest"]
    delta_archive = transport["delta_archive"]
    require(delta_parts["path"].startswith(prefix + "/")
            and delta_archive["path"].startswith(prefix + "/"), "Delta outside cohort prefix")
    parts_rel = delta_parts["path"][len(prefix) + 1:]
    archive_rel = delta_archive["path"][len(prefix) + 1:]
    require(re.fullmatch(r"assets/[a-z][a-z0-9_]{0,63}/PARTS\.json", parts_rel),
            "Unsafe shell/YAML delta manifest path")
    require(re.fullmatch(r"assets/[a-z][a-z0-9_]{0,63}\.zip", archive_rel),
            "Unsafe shell/YAML delta archive path")
    hex_value(transport["delta_manifest_sha256"])
    for key_name in ("delta_content_bytes", "delta_objects", "restored_directories",
                     "restored_file_bytes", "restored_files", "reused_base_objects", "unique_objects"):
        positive_int(transport[key_name])
    for name in ("new_gate_invoked", "new_runtime_build", "old_pairs_recompiled",
                 "old_pairs_replayed", "historical_lost_receipt_reconstructed", "graph_or_data_query"):
        require(plan["scope"][name] is False, "Wrapper pre-result scope mismatch")
    require(plan["scope"]["P196_verdict"] == "UNDECIDED", "Unexpected global claim")
    tokens = {
        "COHORT_ID": cid, "JOB_KEY": key, "CONTROL_PREFIX": prefix,
        "WRAPPER_PLAN_SHA256": cohort["wrapper_plan"]["sha256"],
        "DELTA_PARTS_REL": parts_rel, "DELTA_PARTS_SHA256": delta_parts["sha256"],
        "DELTA_ARCHIVE_REL": archive_rel, "TARGET_COUNT": str(proof["target_count"]),
    }
    return plan, tokens, workflow_path


def render(template, changes, tokens):
    expected = set(changes["dynamic_tokens"])
    require(set(tokens) == expected, "Wrong template token names")
    require(set(re.findall(r"@@([A-Z][A-Z0-9_]*)@@", template)) == expected, "Unspecified template token")
    text = template
    counts = {}
    for name in sorted(tokens):
        value = tokens[name]
        require(isinstance(value, str) and value and value.isascii() and chr(96) not in value
                and not any(char in value for char in "'\"$\\:\n\r\t {}[]()"),
                "Unsafe interpolated YAML/shell value")
        token = "@@" + name + "@@"
        counts[name] = text.count(token)
        require(counts[name] > 0, "Missing template token")
        text = text.replace(token, value)
    require("@@" not in text, "Unresolved template token")
    # Structural changes are exhausted by pinned original->template replacements.
    # Actual interpolated values cannot introduce a YAML/shell token or a line.
    blocks = []
    lines = text.splitlines()
    index = 0
    while index < len(lines):
        if lines[index].strip() == "python3 - <<'PY'":
            index += 1
            body = []
            while index < len(lines) and lines[index].strip() != "PY":
                body.append(lines[index])
                index += 1
            require(index < len(lines), "Unclosed original Python heredoc")
            code = textwrap.dedent("\n".join(body)) + "\n"
            ast.parse(code)
            blocks.append(hashlib.sha256(code.encode()).hexdigest())
        index += 1
    require(len(blocks) == 3, "Original embedded-Python count changed")
    require(text.count("actions/checkout@11d5960a326750d5838078e36cf38b85af677262") == 1
            and text.count("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02") == 2,
            "Original action pins/counts changed")
    return text.encode("utf-8"), {"token_occurrences": counts, "embedded_python_ast_hashes": blocks}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", required=True, help="Closed actual metadata specification directory")
    parser.add_argument("--specification-sha256", required=True)
    parser.add_argument("--controls", required=True, help="Read-only actual publication input tree")
    parser.add_argument("--frozen-sources", required=True, help="Read-only actual frozen proof-source tree")
    parser.add_argument("--out", required=True, help="Fresh external workflow-source output directory")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Optimized Python is not permitted.")
    inputs, controls, frozen = map(directory, (args.inputs, args.controls, args.frozen_sources))
    package = directory(Path(__file__).resolve().parent.parent)
    output = Path(args.out).absolute()
    require(not os.path.lexists(output) and output == output.resolve(), "Output must be fresh/canonical")
    require(output.parent.is_dir() and not output.parent.is_symlink(), "Output parent must exist")
    require(all(not os.path.lexists(parent / ".git") for parent in output.parents),
            "Output must be outside every Git checkout/worktree")
    for root in (inputs, controls, frozen, package):
        require(not output.is_relative_to(root) and not root.is_relative_to(output),
                "Output overlaps read-only input/package")
    hex_value(args.specification_sha256)
    specification_path = at(inputs, "specification.json")
    specification_length = specification_path.stat().st_size
    spec = checked_json(inputs, {"path": "specification.json", "sha256": args.specification_sha256,
                                 "bytes": specification_length})
    require(spec["schema"] == "e8-d4-cohort-workflow-generation-inputs-v1"
            and spec["status"] == "ACTUAL_INPUTS_FROZEN_FOR_SOURCE_GENERATION",
            "Actual reviewed input specification required")
    self_path = Path(__file__).resolve()
    self_digest, self_length = file_hash(self_path)
    require(spec["builder_sha256"] == self_digest, "Specification must bind this exact builder")
    READS[str(self_path)] = (self_digest, self_length)
    require(spec["immutable_inputs_during_generation"] is True
            and spec["output_is_not_a_git_checkout"] is True, "Immutable-input/fresh-output precondition")
    output.mkdir(mode=0o700)
    started = {"schema": "e8-d4-cohort-workflow-generation-v1", "status": "STARTED",
               "specification_sha256": args.specification_sha256, "builder_sha256": spec["builder_sha256"],
               "output": str(output), "workflow_execution": False, "proof_actions": 0,
               "intake_actions": 0, "network_actions": 0, "git_actions": 0}
    save_json_new(output / "STARTED.json", started)
    written = []
    try:
        template, changes, baseline, interface = references(package)
        require(spec["repository"] == REPOSITORY, "Repository differs")
        base_plan = checked_json(frozen, BASE_PLAN)
        parent, modules = actual_parent(inputs, spec, base_plan)
        staging = actual_staging(inputs, spec, parent)
        shared, universe, rows = shared_universe(frozen, spec, interface, staging)
        # All original a19a selections are considered together, so sibling
        # disjointness is checked before any generated workflow is written.
        cohorts = spec["cohorts"]
        require(isinstance(cohorts, list) and 1 <= len(cohorts) <= 239, "Cohort list bound")
        ids = [c["id"] for c in cohorts]
        require(len(ids) == len(set(ids)), "Duplicate cohort id")
        require(ids == [c["id"] for c in staging["cohort_selections"]],
                "Do not silently omit or add staged siblings")
        require(set(staging["source_plan_outputs"]) == set(ids), "Staged output inventory differs")
        common = spec["common_source"]
        require(set(common) == {"base_commit", "source_commit", "source_tree", "source_bundle"},
                "Common source tuple fields")
        require(common["base_commit"] == BASE, "Wrong public bundle base")
        hex_value(common["source_commit"], 40)
        hex_value(common["source_tree"], 40)
        common_bundle = checked(controls, common["source_bundle"])
        header = bundle_header(common_bundle, common)
        # The exact original freeze receipt is retained as evidence, not
        # rewritten or interpreted as a newly trusted Git checker.
        checked(inputs, spec["source_freeze_evidence"])
        universe_accepted = [n for n in rows if n in modules]
        for name in universe_accepted:
            item, binding = rows[name]["source_binding"], modules[name]
            require(binding["source_sha256"] == item["sha256"]
                    and binding["imports"] == item["imports"]
                    and binding["endpoints"] == item["endpoints"], "Already accepted universe source differs")
        require(staging["universe_currently_accepted_modules"] == universe_accepted,
                "Original already-accepted source list changed")
        selected, d4_ranges, products, archive_cache, endpoint_total = set(), [], [], {}, 0
        for cohort in cohorts:
            wrapper, tokens, workflow_path = wrapper_plan(controls, inputs, cohort, baseline, common, parent)
            plan, plan_pin, sources = cohort_source_plan(
                frozen, wrapper, cohort, staging, parent, modules, rows, shared, base_plan)
            order = plan["target_order"]
            require(selected.isdisjoint(order), "Sibling cohorts schedule the same module")
            selected.update(order)
            endpoint_total += wrapper["proof"]["endpoint_count"]
            for name in order:
                row = rows[name]
                if row["role"] == "d4_leaf":
                    d4_ranges.append((row["start"], row["start"] + row["count"], name, cohort["id"]))
            transport = wrapper["intake_transport"]
            part_checks = []
            for descriptor_name, archive_name, schema in (
                    ("parts_manifest", "archive", "e8-intake243-opaque-parts-v1"),
                    ("delta_parts_manifest", "delta_archive", None)):
                descriptor, archive = transport[descriptor_name], transport[archive_name]
                cache_key = (descriptor["path"], descriptor["sha256"], descriptor["bytes"],
                             archive["path"], archive["sha256"], archive["bytes"])
                if cache_key not in archive_cache:
                    archive_cache[cache_key] = opaque_parts(controls, descriptor, archive, schema)
                part_checks.append(archive_cache[cache_key])
            data, rendering = render(template, changes, tokens)
            product = {"cohort_id": cohort["id"], "branch": wrapper["branch"],
                       "workflow_path": workflow_path, "wrapper_plan": cohort["wrapper_plan"],
                       "source_plan": plan_pin, "target_order": order,
                       "target_count": len(order), "endpoint_count": wrapper["proof"]["endpoint_count"],
                       "source_bindings": sources, "workflow": bytes_pin(workflow_path, data),
                       "tokens": tokens, "render_checks": rendering, "opaque_parts_checks": part_checks,
                       "status": "GENERATED_WORKFLOW_SOURCE_NOT_PUBLISHED_OR_RUN"}
            products.append((product, data))
        for left, right in zip(sorted(d4_ranges), sorted(d4_ranges)[1:]):
            require(left[1] <= right[0], "Overlapping D4 sibling intervals")
        require(len(selected) == staging["selected_target_count"]
                and endpoint_total == staging["selected_endpoint_count"], "Total staged scope differs")
        require(sorted(d4_ranges) == sorted(tuple(x) for x in staging["selected_d4_intervals"]),
                "Staging D4 interval ledger differs")
        all_reads_unchanged()
        for product, data in products:
            path = at(output, product["workflow_path"], must_exist=False)
            write_new(path, data)
            written.append(product["workflow"])
        all_reads_unchanged()
        for product, data in products:
            require(at(output, product["workflow_path"]).read_bytes() == data, "Workflow exact readback")
        result = dict(started)
        result.update(
            status="GENERATED_WORKFLOW_SOURCES_ONLY_NOT_PUBLISHED_OR_RUN",
            common_parent=parent, common_source=common, bundle_header=header,
            source_freeze_evidence=spec["source_freeze_evidence"], staging_receipt=spec["staging_receipt"],
            shared_evidence=shared, selected_targets=len(selected), selected_endpoints=endpoint_total,
            selected_d4_intervals=sorted(d4_ranges), cohorts=[p for p, _ in products],
            original_workflow=changes["baseline"], template=changes["template"],
            input_files=[{"absolute_path": name, "sha256": value[0], "bytes": value[1]}
                         for name, value in sorted(READS.items())],
            same_original_cohort_dependencies=True, sibling_modules_disjoint=True,
            sibling_d4_intervals_disjoint=True, accepted_objects_read=0,
            archive_reconstruction_invocations=0, actual_git_verification_invocations=0,
            runtime_downloads=0, helper_imports=0, helper_invocations=0,
            source_plan_creation=False, future_receipts_created=False,
            publication_or_ref_actions=0, mathematical_acceptance_claimed=False,
            remaining_gate="Independent actual-bound publication review and root activation; unchanged394b/b00/b9 remain mandatory.")
        save_json_new(output / "GENERATION_RECEIPT.json", result)
        print(json.dumps({"status": result["status"], "cohorts": len(products),
                          "selected_targets": len(selected), "output": str(output)}, sort_keys=True))
    except BaseException as error:
        failure = dict(started)
        failure.update(status="SOURCE_GENERATION_FAILED_PRESERVED", written_files=written,
                       error=repr(error), traceback=traceback.format_exc())
        save_json_new(output / "FAILURE.json", failure)
        raise


if __name__ == "__main__":
    main()
