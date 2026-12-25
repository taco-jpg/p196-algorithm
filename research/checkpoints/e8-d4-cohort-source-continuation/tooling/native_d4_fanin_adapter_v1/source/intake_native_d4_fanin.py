#!/usr/bin/env python3
"""Fixed D3-summary/D4-leaf fan-in of original b00-validated native intakes.

This is a metadata adapter, not a gate. Every original chain is retained. No
combined proof master or fictitious serial chain is created. Future native
result/assembler consumers require separate reviewed dispatch adaptations.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import sys
import traceback

sys.dont_write_bytecode = True
ORIGINAL_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_targets.py"
ORIGINAL_SHA = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
ORIGINAL_BYTES = 49311
SELF_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_d4_fanin.py"
UTILITY_PATH = "research/ci/d13_spatial4_periodfree/gate.py"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY_PATH = "research/ci/e8_prefix_certificate_recovery/intake127.py"
LEGACY_SHA = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
GATE_SHA = "b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5"
BASE_COMMIT = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
ASSEMBLER_SHA = "87ff37c8fd347728da9c5e016d2a528da7051775412d57c6e14351e577db1be0"
D4_INVENTORY_SHA = "62660ad9f48c10f7798314532e68098725a9495ebbf1a5e13e2f36388f360590"
D4_INVENTORY_BYTES = 300625
NEW = "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"
PLAN_SCHEMA = "e8-native-d3-d4-fanin-plan-v1"
INTAKE_STATUS = "EXACT_MULTIPARENT_D3_D4_BINDINGS_RESTORED_NO_PROOF_EXECUTION"
PARAMETER = "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
PRODUCTION3 = "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3"
PRODUCTION4 = "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4"
RETAINED2 = "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
PACKED = "P196.PackedRankData"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources/"
RUNTIME = {
    "lean_release": "leanprover/lean4:v4.19.0",
    "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
    "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
    "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "checker_repository": "https://github.com/leanprover/lean4checker",
}
LIMITS = {
    "cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8 * 1024**3,
    "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210,
    "native_attempt_is_fresh": True,
}
REQUIRED_BASE_SOURCES = {
    PACKED: "90d0df45f4b8c8bdbd1858bb5a874bf56c3d62d8627c45b85238a337f03ccdc9",
    "P196.NeutralNineCap.EightBulkDepthTwoProduction":
        "556a4bf505cd3932eebf7f9c3642466615f3d6b9279a9f2cbf6fad6eaccfedc4",
    RETAINED2: "95a0e860e82aaa30c55b5068d90572da890d15520595cd7b682bdffc1a24779d",
    PRODUCTION3: "8fad50294bb2d515c5ee19a22b3d89be8beef2a9365893bca960ddc37c5622f4",
    "P196.NeutralNineCap.RankDataRecovered.Depth4":
        "f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a",
    "P196.NeutralNineCap.RetainedTreeRecovered.Depth4":
        "090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f",
    PRODUCTION4: "100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7",
}
REFERENCE_NAMES = {
    "target_universe": "target_universe.json",
    "target_universe_review": "target_universe_review.json",
    "d4_source_inventory": "d4_source_inventory.json",
    "d3_input_manifest": "d3_input_manifest.json",
    "d3_source_manifest": "d3_source_manifest.json",
}
PIN_KEYS = {"pairs", "source_plan_sha256", "intake_receipt_sha256", "modules_sha256"}
ORIGINAL_ROOT_NAMES = {
    "source_pins.json", "intake_receipt.json", "modules.json", "outer_files.json",
    "payload", "proof_basis", "parent_intake", "native_source", "original",
}


def need(value, message):
    if not value:
        raise ValueError(message)


def runtime_guard():
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError("Python optimization is forbidden; original validators use assertions.")


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=reject_constant)


def read_json(path):
    return parse(Path(path).read_bytes())


def relative(name):
    need(isinstance(name, str) and name and "\\" not in name and not any(ord(c) < 32 for c in name),
         "Invalid relative path")
    p = PurePosixPath(name)
    need(not p.is_absolute() and all(x not in ("", ".", "..") for x in name.split("/")),
         "Unsafe relative path")
    need(p.as_posix() == name, "Noncanonical relative path")
    return p


def file_at(root, name):
    return Path(root).joinpath(*relative(name).parts)


def imports(path):
    return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", Path(path).read_text(), re.M)


def canonical_root(path):
    p = Path(os.path.abspath(path))
    need(p.resolve(strict=True) == p, "Symlink or noncanonical root")
    need(stat.S_ISDIR(p.lstat().st_mode), "Expected directory")
    return p


def digest_string(value, length=64):
    need(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + r"}", value),
         "Malformed digest")
    return value


def natural(value, positive=False):
    need(type(value) is int and value >= (1 if positive else 0), "Invalid natural number")
    return value


def descriptor(value):
    need(isinstance(value, dict) and set(value) == {"path", "sha256", "bytes"},
         "Exact file descriptor required")
    relative(value["path"])
    digest_string(value["sha256"])
    natural(value["bytes"], True)
    return value


def checked_file(path, digest, size=None):
    path = Path(path)
    need(path.resolve(strict=True) == path.absolute(), "Symlink in file path")
    need(stat.S_ISREG(path.lstat().st_mode), "Nonregular file")
    if size is not None:
        need(path.stat().st_size == size, "File size mismatch: " + str(path))
    need(sha(path) == digest, "File hash mismatch: " + str(path))
    return path


def intake_pin(pin):
    need(isinstance(pin, dict) and set(pin) == PIN_KEYS, "Exact original intake tuple required")
    natural(pin["pairs"], True)
    for key in PIN_KEYS - {"pairs"}:
        digest_string(pin[key])
    return pin


def original_plan(root, pin):
    intake_pin(pin)
    for filename, key in (("source_pins.json", "source_plan_sha256"),
                          ("intake_receipt.json", "intake_receipt_sha256"),
                          ("modules.json", "modules_sha256")):
        checked_file(Path(root) / filename, pin[key])
    plan = read_json(Path(root) / "source_pins.json")
    need(plan["intake_path"] == ORIGINAL_PATH and plan["intake_sha256"] == ORIGINAL_SHA,
         "Only original b00 intake plans are admitted")
    need(plan["runtime"] == RUNTIME and encoded(plan["limits"]) == encoded(LIMITS), "Original runtime/limits mismatch")
    need(plan["utility_path"] == UTILITY_PATH and plan["utility_sha256"] == UTILITY_SHA and
         plan["legacy_intake_path"] == LEGACY_PATH and plan["legacy_intake_sha256"] == LEGACY_SHA,
         "Original intake control paths or hashes changed")
    return plan


def controls(repo, plan):
    runtime_guard()
    need(plan["intake_path"] == SELF_PATH and plan["intake_sha256"] == sha(__file__),
         "Fan-in helper/source-plan mismatch")
    checked_file(file_at(repo, SELF_PATH), plan["intake_sha256"])
    need(plan["original_native_intake"] == {
        "path": ORIGINAL_PATH, "sha256": ORIGINAL_SHA, "bytes": ORIGINAL_BYTES},
        "Original b00 implementation is fixed")
    for path_key, digest_key, path, digest in (
        ("utility_path", "utility_sha256", UTILITY_PATH, UTILITY_SHA),
        ("legacy_intake_path", "legacy_intake_sha256", LEGACY_PATH, LEGACY_SHA),
    ):
        need(plan[path_key] == path and plan[digest_key] == digest, "Pinned control mismatch")
        checked_file(file_at(repo, path), digest)
    checked_file(file_at(repo, ORIGINAL_PATH), ORIGINAL_SHA, ORIGINAL_BYTES)
    need(plan["runtime"] == RUNTIME and encoded(plan["limits"]) == encoded(LIMITS), "Runtime or limits changed")


def original_helper(repo, plan):
    controls(repo, plan)
    path = file_at(repo, ORIGINAL_PATH)
    spec = importlib.util.spec_from_file_location("exact_original_b00_for_d4_fanin", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper


def utility(repo, plan):
    """Unchanged b9 entry point; load only the exact existing utility through b00."""
    return original_helper(Path(repo).resolve(), plan).utility(repo, plan)


def plan_shape(plan):
    required = {"schema", "status", "execution_mode", "intake_path", "intake_sha256",
                "original_native_intake", "utility_path", "utility_sha256",
                "legacy_intake_path", "legacy_intake_sha256", "runtime", "limits",
                "common_parent", "shared_source", "cohorts", "storage"} | set(REFERENCE_NAMES)
    need(isinstance(plan, dict) and set(plan) == required, "Unknown or missing fan-in plan field")
    need(plan["schema"] == PLAN_SCHEMA and plan["execution_mode"] == "metadata_only",
         "Wrong fan-in schema/mode")
    need(plan["status"] == "ACTUAL_ORIGINAL_RECORDS_BOUND_PENDING_FANIN", "Actual input plan required")
    intake_pin(plan["common_parent"])
    shared = plan["shared_source"]
    need(set(shared) == {"base_commit", "source_commit", "source_tree", "bundle_sha256", "bundle_bytes"},
         "Exact common source-freeze tuple required")
    need(shared["base_commit"] == BASE_COMMIT, "Native source base changed")
    for key in ("source_commit", "source_tree"):
        digest_string(shared[key], 40)
    digest_string(shared["bundle_sha256"]); natural(shared["bundle_bytes"], True)
    for key in REFERENCE_NAMES:
        descriptor(plan[key])
    need(len({plan[k]["path"] for k in REFERENCE_NAMES}) == len(REFERENCE_NAMES), "Reference paths collide")
    need(plan["d4_source_inventory"]["sha256"] == D4_INVENTORY_SHA and
         plan["d4_source_inventory"]["bytes"] == D4_INVENTORY_BYTES, "D4 source universe changed")
    cohorts = plan["cohorts"]
    need(isinstance(cohorts, list) and 2 <= len(cohorts) <= 239, "Bounded multi-parent cohort list required")
    ids = []
    for item in cohorts:
        need(set(item) == {"id", "intake", "transport_artifact", "target_order"}, "Cohort descriptor fields")
        need(isinstance(item["id"], str) and re.fullmatch(r"[a-z][a-z0-9_]{0,63}", item["id"]),
             "Unsafe cohort id")
        need(item["id"] != "parent", "Reserved cohort id")
        ids.append(item["id"])
        intake_pin(item["intake"])
        order = item["target_order"]
        need(isinstance(order, list) and 0 < len(order) <= 239 and len(set(order)) == len(order),
             "Invalid original cohort target order")
        need(isinstance(item["transport_artifact"], dict), "Original complete transport descriptor required")
    need(len(ids) == len(set(ids)), "Duplicate cohort id")
    storage = plan["storage"]
    need(set(storage) == {"mode", "maximum_copy_bytes", "minimum_free_after_bytes"}, "Storage policy required")
    need(storage["mode"] == "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY", "Unknown storage policy")
    natural(storage["maximum_copy_bytes"])
    need(natural(storage["minimum_free_after_bytes"]) >= 256 * 1024**2,
         "Explicit storage reserve must be at least256MiB")


def reference_documents(root, plan, stored=False):
    docs, paths = {}, {}
    for key, filename in REFERENCE_NAMES.items():
        binding = plan[key]
        path = Path(root) / "metadata" / filename if stored else file_at(root, binding["path"])
        checked_file(path, binding["sha256"], binding["bytes"])
        docs[key], paths[key] = read_json(path), path
    return docs, paths


def cover(intervals, start, count):
    cursor = start
    for lo, size in intervals:
        natural(lo); natural(size, True)
        need(lo == cursor, "Gap, overlap, or unsorted interval")
        cursor += size
    need(cursor == start + count, "Coverage endpoint mismatch")


def reviewed_universe(plan, docs, parent_modules, parent_root):
    universe, review, inventory = (docs[x] for x in
                                   ("target_universe", "target_universe_review", "d4_source_inventory"))
    need(set(universe) == {"schema", "status", "common_parent", "parameter", "d3_namespace",
                           "d4_inventory_sha256", "assembly_generator_sha256",
                           "d3_input_manifest_sha256", "d3_assembly_manifest_sha256", "targets"},
         "Target universe has unknown or missing fields")
    need(universe["schema"] == "e8-reviewed-d3-d4-target-universe-v1" and
         universe["status"] == "SOURCE_UNIVERSE_ONLY_NO_PROOF_ACCEPTANCE", "Source universe status")
    need(universe["common_parent"] == plan["common_parent"], "Universe/common-parent mismatch")
    need(universe["parameter"] == PARAMETER and universe["d4_inventory_sha256"] == D4_INVENTORY_SHA and
         universe["assembly_generator_sha256"] == ASSEMBLER_SHA, "Universe predicate/source pins")
    need(review["schema"] == "e8-d3-d4-target-universe-review-v1" and
         review["status"] == "PASS_SOURCE_AND_COHORT_SCOPE_REVIEW_ONLY", "Closed independent universe review required")
    need(review["universe_sha256"] == plan["target_universe"]["sha256"] and
         review["d4_inventory_sha256"] == D4_INVENTORY_SHA and
         review["assembly_generator_sha256"] == ASSEMBLER_SHA and review["parameter"] == PARAMETER,
         "Universe review binding changed")
    need(review["universe_bytes"] == plan["target_universe"]["bytes"] and
         review["source_only"] is True and review["acceptance_claimed"] is False and
         isinstance(review["reviewer"], str) and bool(review["reviewer"].strip()),
         "Independent source-only review identity or universe size differs")
    for field, key in (("d3_input_manifest_sha256", "d3_input_manifest"),
                       ("d3_assembly_manifest_sha256", "d3_source_manifest")):
        need(universe[field] == review[field] == plan[key]["sha256"], "Original D3 manifest binding differs")
    need(review["approved_role_counts"] == {"d3_group": 5, "d3_full": 1, "d4_leaf": 233},
         "Universe role review differs")
    need(inventory["schema"] == "e8-existing233-d4-source-cohort-inventory-v1" and
         inventory["modules"] == 233 and inventory["indices"] == 237443, "Pinned D4 inventory schema")
    d4 = {r["module"]: r for r in inventory["records"]}
    need(len(d4) == 233, "D4 inventory repeats a module")
    cover([(r["range"]["start"], r["range"]["count"]) for r in inventory["records"]], 0, 237443)
    ns = universe["d3_namespace"]
    need(ns == "NeutralNineCap.RangeAssemblies.DepthThreeSource", "Original D3 assembly namespace required")
    final_name = "P196." + ns
    group_names = [final_name + f".Grouped.L000G{i:06d}" for i in range(5)]
    items = universe["targets"]
    need(isinstance(items, list) and len(items) == 239, "Fixed6+233 source universe required")
    records, role_counts, groups = {}, {"d3_group": 0, "d3_full": 0, "d4_leaf": 0}, {}
    for record in items:
        need(set(record) == {"role", "start", "count", "parameter", "source_binding"}, "Universe target fields")
        role = record["role"]
        need(role in role_counts, "Unknown source role")
        role_counts[role] += 1
        natural(record["start"]); natural(record["count"], True)
        need(record["parameter"] == PARAMETER, "D2Inverse premise changed")
        item = record["source_binding"]
        common_keys = {"module", "path", "sha256", "bytes", "imports", "endpoints", "classification",
                       "definition_only", "new_mathematical_credit", "options", "source_scope", "range"}
        extra_keys = {"private_intervals", "public_parameter", "expanded_public_type"} if role == "d4_leaf" else set()
        need(isinstance(item, dict) and set(item) == common_keys | extra_keys,
             "Complete exact source-binding fields required; no invented object fields")
        need(item["range"] == {"kind": "source" if role == "d4_leaf" else "source_assembly",
                                "depth": 4 if role == "d4_leaf" else 3, "start": record["start"],
                                "count": record["count"], "parameter": PARAMETER},
             "Source range/depth/premise binding differs")
        expected_options = ["set_option autoImplicit false", "set_option Elab.async false"]
        if role == "d4_leaf":
            expected_options.append("set_option maxHeartbeats 12000000")
        expected_options.append("set_option maxRecDepth 1000")
        need(item["options"] == expected_options and isinstance(item["source_scope"], str) and item["source_scope"],
             "Source option or scope metadata differs")
        name = item["module"]
        need(isinstance(name, str) and re.fullmatch(r"P196\.[A-Za-z0-9_.]+", name), "Invalid module name")
        need(name not in records, "Duplicate source universe module")
        need(item["path"] == SOURCE_PREFIX + name.replace(".", "/") + ".lean", "Source path/module mismatch")
        digest_string(item["sha256"]); natural(item["bytes"], True)
        need(item["classification"] == NEW and item["new_mathematical_credit"] is True,
             "Only reviewed proof targets are admitted")
        need(item["definition_only"] is False, "Literal/restoration cohort target")
        need(isinstance(item["imports"], list) and len(item["imports"]) == len(set(item["imports"])), "Duplicate import")
        need(isinstance(item["endpoints"], list) and item["endpoints"] and
             len(item["endpoints"]) == len(set(item["endpoints"])), "Endpoint inventory")
        if role == "d4_leaf":
            need(name in d4, "Unknown D4 leaf")
            original = d4[name]
            need((item["sha256"], item["bytes"], item["path"]) ==
                 (original["source"]["sha256"], original["source"]["bytes"], original["source_plan_path"]),
                 "Original D4 leaf bytes changed")
            need(item["imports"] == [PRODUCTION4, RETAINED2] and
                 item["endpoints"] == [original["endpoint"]], "Original D4 API changed")
            need(item["range"] == original["range"] and item["private_intervals"] == original["private_intervals"],
                 "D4 source interval binding changed")
            need((record["start"], record["count"]) == (original["range"]["start"], original["range"]["count"]),
                 "D4 interval metadata changed")
            expected_type = (f"forall (hI : {PARAMETER}), P196.PackedRankData.ValidRange "
                             f"(NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) "
                             f"{record['start']} {record['count']}")
            need(item["public_parameter"] == PARAMETER and item["expanded_public_type"] == expected_type,
                 "D4 expanded public parameter/type differs")
        elif role == "d3_group":
            need(name in group_names and item["endpoints"] == [name[5:] + ".valid"], "D3 group identity")
            leaf_imports = [d for d in item["imports"] if d not in (PACKED, PRODUCTION3)]
            need(len(leaf_imports) == 16 and item["imports"] == sorted([PACKED, PRODUCTION3] + leaf_imports),
                 "Original16-leaf grouped interface required")
            intervals = []
            for dep in leaf_imports:
                match = re.fullmatch(r"P196\.NeutralNineCap\.DepthChainProduction\.Depth3\.Source([0-9]{6})Count([0-9]{6})", dep)
                need(match is not None and dep in parent_modules, "D3 leaf absent from actual common parent")
                intervals.append(tuple(map(int, match.groups())))
            cover(sorted(intervals), record["start"], record["count"])
            groups[name] = record
        else:
            need(name == final_name and (record["start"], record["count"]) == (0, 78964), "D3 full summary interval")
            need(item["endpoints"] == [ns + ".full_range", ns + ".full_fin"] and
                 item["imports"] == sorted([PACKED, PRODUCTION3] + group_names), "D3 full summary imports/endpoints")
        records[name] = record
    need(list(records) == group_names + [final_name] + list(d4), "Original source-universe target order differs")
    need(role_counts == {"d3_group": 5, "d3_full": 1, "d4_leaf": 233}, "Target universe role counts")
    cover([(groups[name]["start"], groups[name]["count"]) for name in group_names], 0, 78964)
    need(len({d for r in groups.values() for d in r["source_binding"]["imports"] if d not in (PACKED, PRODUCTION3)}) == 80,
         "D3 groups must use80 distinct original accepted leaves")
    for name, digest in REQUIRED_BASE_SOURCES.items():
        need(name in parent_modules and parent_modules[name]["source_sha256"] == digest,
             "Required actual parent source is absent or differs: " + name)
    d3_manifest_bindings(plan, docs, parent_modules, parent_root, records)
    return records


def d3_manifest_bindings(plan, docs, parent_modules, parent_root, records):
    """Read original bba/87ff metadata; proof acceptance remains original b00."""
    manifest, assembly = docs["d3_input_manifest"], docs["d3_source_manifest"]
    predicate = "NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3"
    namespace = "NeutralNineCap.RangeAssemblies.DepthThreeSource"
    need(manifest["schema"] == "e8-validrange-passed-leaves-v1" and
         manifest["profile"] == "depth3_source" and manifest["predicate"] == predicate and
         manifest["parameter"] == PARAMETER and manifest["total"] == 78964 and
         manifest["namespace"] == namespace, "Original D3 input-manifest interface differs")
    accepted = manifest["accepted"]
    need(accepted["helper"]["path"] == ORIGINAL_PATH and accepted["helper"]["sha256"] == ORIGINAL_SHA,
         "Original D3 accepted-manifest helper differs")
    accepted_pin = {"pairs": accepted["pairs"], "source_plan_sha256": accepted["source_plan_sha256"],
                    "intake_receipt_sha256": accepted["receipt_sha256"],
                    "modules_sha256": accepted["modules_sha256"]}
    intake_pin(accepted_pin)
    # original.recovered has already validated this entire chain. Match the
    # original three-file identity, without inventing or rerunning an intake.
    ancestor, found = Path(parent_root), False
    for _ in range(64):
        files = (("source_pins.json", "source_plan_sha256"),
                 ("intake_receipt.json", "intake_receipt_sha256"),
                 ("modules.json", "modules_sha256"))
        if all(sha(ancestor / filename) == accepted_pin[key] for filename, key in files):
            original_plan(ancestor, accepted_pin)
            receipt = read_json(ancestor / "intake_receipt.json")
            need(receipt["status"] == "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION" and
                 receipt["pairs"] == accepted_pin["pairs"], "Original D3 common-intake count/status differs")
            found = True
            break
        following = ancestor / "parent_intake"
        if not following.is_dir() or following.is_symlink():
            break
        ancestor = following
    need(found, "D3 manifest intake is not the validated common parent or an original ancestor")
    need(manifest["predicate_source_sha256"] == parent_modules[PRODUCTION3]["source_sha256"] and
         manifest["predicate_object_sha256"] == parent_modules[PRODUCTION3]["object_sha256"],
         "D3 predicate source/object pair differs")
    leaves, leaf_names, cursor = manifest["leaves"], set(), 0
    need(isinstance(leaves, list) and len(leaves) == 80, "Exactly80 original accepted D3 leaves required")
    for leaf in leaves:
        lo, count = natural(leaf["start"]), natural(leaf["count"], True)
        name = leaf["module"]
        need(lo == cursor and name ==
             f"P196.NeutralNineCap.DepthChainProduction.Depth3.Source{lo:06d}Count{count:06d}" and
             name not in leaf_names and name in parent_modules, "D3 leaf identity/order/parent mismatch")
        binding = parent_modules[name]
        need(leaf["predicate"] == predicate and leaf["parameter"] == PARAMETER and
             leaf["endpoint"] == name[5:] + ".valid" and binding["endpoints"] == [leaf["endpoint"]],
             "D3 leaf predicate/premise/endpoint mismatch")
        need(leaf["source_sha256"] == binding["source_sha256"] and
             leaf["object_sha256"] == binding["object_sha256"] and
             leaf["receipt"]["sha256"] == binding["provenance"]["target_receipt_sha256"] and
             leaf["master"]["sha256"] == binding["provenance"]["master_sha256"] and
             binding["provenance"]["definition_only"] is False,
             "D3 leaf original source/object/receipt provenance differs")
        leaf_names.add(name); cursor += count
    need(cursor == 78964, "Original D3 manifest coverage differs")
    need(assembly["schema"] == "e8-validrange-grouped-assembly-source-v1" and
         assembly["status"] == "SOURCE_READY_NOT_COMPILED" and
         assembly["generator_sha256"] == ASSEMBLER_SHA and
         assembly["input_manifest_sha256"] == plan["d3_input_manifest"]["sha256"] and
         assembly["accepted_intake_helper_sha256"] == ORIGINAL_SHA,
         "Original87ff source-manifest binding differs")
    need(all(assembly[k] == manifest[k] for k in ("profile", "predicate", "parameter", "total")) and
         assembly["leaf_count"] == 80 and assembly["join_count"] == len(assembly["join_tree"]) == 79 and
         assembly["max_certificate_imports_per_module"] == 16 and
         assembly["max_total_imports_per_module"] <= 18 and assembly["max_local_join_depth"] <= 4 and
         assembly["support_imports"] == [PACKED, PRODUCTION3], "Original grouped-D3 interface differs")
    need(all(assembly[k] == 0 for k in ("predicate_evaluations", "compiler_invocations",
                                      "checker_invocations", "graph_queries")), "Assembly source-only status differs")
    pairs = assembly["required_pairs"]
    need(leaf_names | {PACKED, PRODUCTION3} <= set(pairs), "Original D3 required pairs are incomplete")
    for name, pair in pairs.items():
        need(name in parent_modules and pair == {
            "source_sha256": parent_modules[name]["source_sha256"],
            "object_sha256": parent_modules[name]["object_sha256"]}, "Original D3 dependency pair differs")
    names = [name for name, record in records.items() if record["role"] != "d4_leaf"]
    units = assembly["generated_modules"]
    need(assembly["target_order"] == names and set(units) == set(names) and len(names) == 6,
         "Original D3 assembly target order differs")
    for name in names:
        unit, record = units[name], records[name]
        item = record["source_binding"]
        need(unit["module"] == name and unit["namespace"] == name[5:] and
             unit["status"] == "SOURCE_READY_NOT_COMPILED" and
             unit["final"] is (record["role"] == "d3_full"), "Original D3 unit identity/status differs")
        need(unit["source"] == {"path": name.replace(".", "/") + ".lean",
                                "sha256": item["sha256"], "bytes": item["bytes"]} and
             unit["imports"] == item["imports"] and unit["endpoints"] == item["endpoints"] and
             (unit["start"], unit["count"]) == (record["start"], record["count"]),
             "Original D3 unit source/API differs from reviewed universe")
    final = units[names[-1]]
    need(assembly["source"] == final["source"] and assembly["endpoints"] == final["endpoints"],
         "Original D3 final source/endpoint binding differs")


def tree_snapshot(root, original=False):
    """Inventory complete regular-file trees; never follow links or omit ancestry."""
    root = canonical_root(root)
    if original:
        names = {x.name for x in root.iterdir()}
        need(names <= ORIGINAL_ROOT_NAMES and ORIGINAL_ROOT_NAMES - {"original"} <= names,
             "Unexpected original b00 root membership")
    files, directories = {}, {"": stat.S_IMODE(root.lstat().st_mode)}
    for current, dirs, names in os.walk(root, followlinks=False):
        current = Path(current)
        for name in sorted(dirs):
            path = current / name
            mode = path.lstat().st_mode
            need(stat.S_ISDIR(mode) and not path.is_symlink(), "Symlink/special directory")
            rel = path.relative_to(root).as_posix(); relative(rel)
            directories[rel] = stat.S_IMODE(mode)
        for name in sorted(names):
            path = current / name
            before = path.lstat()
            need(stat.S_ISREG(before.st_mode) and not path.is_symlink(), "Symlink/special file")
            rel = path.relative_to(root).as_posix(); relative(rel)
            digest = sha(path)
            after = path.lstat()
            need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_mode) ==
                 (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_mode),
                 "Source changed during inventory")
            files[rel] = {"bytes": before.st_size, "sha256": digest, "mode": stat.S_IMODE(before.st_mode)}
    return {"files": dict(sorted(files.items())), "directories": dict(sorted(directories.items()))}


def parent_projection(snapshot, prefix=""):
    """b00 omits only its parent's top-level redundant original extraction."""
    result = {"files": {}, "directories": {}}
    for kind in result:
        for name, binding in snapshot[kind].items():
            if prefix:
                if name == prefix:
                    name = ""
                elif name.startswith(prefix + "/"):
                    name = name[len(prefix) + 1:]
                else:
                    continue
            if name == "original" or name.startswith("original/"):
                continue
            result[kind][name] = binding
    return result


def binding_matches(name, binding, item):
    need(binding["source"] == "sources/" + name.replace(".", "/") + ".lean" and
         binding["object"] == "lib/" + name.replace(".", "/") + ".olean", "Payload module paths changed")
    need(binding["source_sha256"] == item["sha256"] and binding["imports"] == item["imports"] and
         binding["endpoints"] == item["endpoints"], "Accepted source/import/endpoint variant")
    digest_string(binding["object_sha256"])


def source_api(path, record):
    item, role = record["source_binding"], record["role"]
    checked_file(path, item["sha256"], item["bytes"])
    need(imports(path) == item["imports"], "Actual source imports differ")
    if role == "d4_leaf":
        return  # Its entire unchanged source is pinned by original inventory6266.
    text = Path(path).read_text()
    namespace = item["module"][5:]
    need(re.findall(r"^namespace ([A-Za-z0-9_.]+)$", text, re.M) == [namespace], "D3 namespace changed")
    need(not re.search(r"\b(decide|native_decide|sorry|admit|axiom|implemented_by)\b", text),
         "D3 grouped source is not the preserved symbolic assembly interface")
    binder = " (hI : " + PARAMETER + ")"
    predicate = "(NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3 hI)"
    if role == "d3_group":
        expected = f"theorem valid{binder} : ValidRange {predicate} {record['start']} {record['count']} :="
        need(expected in text.splitlines(), "D3 typed subrange/premise changed")
        prints = ["valid"]
    else:
        need(f"theorem full_range{binder} : ValidRange {predicate} 0 78964 :=" in text.splitlines(),
             "D3 full_range statement changed")
        need(f"theorem full_fin{binder} :\n    \u2200 i : Fin 78964, {predicate} i.val=true :=" in text,
             "D3 full_fin statement changed")
        prints = ["full_range", "full_fin"]
    need(re.findall(r"^#print axioms (\S+)$", text, re.M) == prints, "D3 printed inventory changed")
    need(re.findall(r"^set_option .+$", text, re.M) == [
        "set_option autoImplicit false", "set_option Elab.async false", "set_option maxRecDepth 1000"],
        "Original grouped source options changed")


def required_evidence(proof_plan, plan):
    evidence = proof_plan["evidence"]
    need(isinstance(evidence, list), "Original evidence inventory missing")
    for key in REFERENCE_NAMES:
        expected = plan[key]
        matching = [x for x in evidence if x["path"] == expected["path"]]
        need(len(matching) == 1 and all(matching[0][k] == expected[k] for k in expected),
             "Shared reviewed universe/reference not frozen in original cohort source")


def validate_inputs(roots, plan, util, docs, snapshots):
    """All proof acceptance delegates to exact original b00.recovered."""
    runtime_guard()
    repo = Path.cwd().resolve()
    controls(repo, plan); plan_shape(plan)
    checked_file(Path(util.__file__).resolve(), UTILITY_SHA)
    need(Path(util.__file__).resolve() == file_at(repo, UTILITY_PATH).resolve(), "Wrong supplied utility module")
    original = original_helper(repo, plan)
    need(set(roots) == {"parent"} | {c["id"] for c in plan["cohorts"]}, "Original root mapping differs")
    parent_plan = original_plan(roots["parent"], plan["common_parent"])
    parent = original.recovered(roots["parent"], parent_plan, util)
    parent_modules = parent["modules"]
    need(len(parent_modules) == plan["common_parent"]["pairs"], "Actual common parent count differs")
    records = reviewed_universe(plan, docs, parent_modules, roots["parent"])
    modules = dict(parent_modules)
    owners = {name: ("parent", binding) for name, binding in modules.items()}
    membership = {name: {"kind": "UNCHANGED_COMMON_PARENT_BINDING"} for name in modules}
    for name, record in records.items():
        if name in parent_modules:
            binding_matches(name, parent_modules[name], record["source_binding"])
            source_api(file_at(parent["payload"], parent_modules[name]["source"]), record)
    scheduled, identities, summaries = set(), set(), []
    common_contract = plan["common_parent"]
    for cohort in plan["cohorts"]:
        cid, root, pin = cohort["id"], roots[cohort["id"]], cohort["intake"]
        child_plan = original_plan(root, pin)
        artifact = child_plan["transport_artifact"]
        need(artifact == cohort["transport_artifact"] and artifact["execution_mode"] == "native",
             "Original native transport descriptor differs")
        child = original.recovered(root, child_plan, util)
        master = child["master"]
        need(master["schema"] == "e8-native-prefix-certificate-gate-v1" and master["execution_mode"] == "native",
             "Original native master required")
        need(master["status"] in ("passed", "failed"), "Only terminal original cohorts are eligible")
        need(parent_projection(snapshots[cid], "parent_intake") == parent_projection(snapshots["parent"]),
             "Original child ancestry differs from the common parent")
        need(master["verified_import_bindings"] == parent_modules, "Different original parent module map")
        need(master["native_input_contract"] == common_contract and
             {"pairs": artifact["baseline_pair_count"],
              "source_plan_sha256": artifact["baseline_source_plan_sha256"],
              "intake_receipt_sha256": artifact["baseline_intake_receipt_sha256"],
              "modules_sha256": artifact["baseline_modules_sha256"]} == common_contract,
             "Original parent source/receipt/map/count tuple differs")
        basis = Path(root) / "proof_basis"
        proof_plan = read_json(basis / "source_pins.json")
        need(proof_plan["runner_sha256"] == GATE_SHA and proof_plan["intake_sha256"] == ORIGINAL_SHA and
             proof_plan["intake_path"] == ORIGINAL_PATH and proof_plan["utility_sha256"] == UTILITY_SHA and
             proof_plan["runtime"] == RUNTIME and encoded(proof_plan["limits"]) == encoded(LIMITS),
             "Original child gate/runtime/control mismatch")
        need(proof_plan["native_input"] == common_contract, "Child source plan uses another parent")
        required_evidence(proof_plan, plan)
        context, shared = master["native_context"], plan["shared_source"]
        for key in ("source_commit", "source_tree"):
            need(master[key] == artifact[key] == context[key] == shared[key], "Source freeze differs across cohorts")
        packet = artifact["native_source_packet"]
        need(packet["bundle_sha256"] == shared["bundle_sha256"] and packet["bundle_bytes"] == shared["bundle_bytes"],
             "Shared original source bundle differs")
        need(context["source_bundle_sha256"] == shared["bundle_sha256"] and
             context["source_bundle_base_commit"] == BASE_COMMIT, "Original context lacks exact shared bundle binding")
        for category, value in (("run", master["native_run_id"]), ("master", artifact["execution_sha256"]),
                                ("context", artifact["native_context_sha256"]), ("plan", artifact["source_plan_sha256"]),
                                ("transport", artifact["sha256"])):
            need((category, value) not in identities, "Same original cohort/result supplied twice")
            identities.add((category, value))
        order = proof_plan["target_order"]
        need(order == cohort["target_order"], "Original complete target order differs")
        ready = set(parent_modules)
        for name in order:
            need(name in records and name not in scheduled and name not in parent_modules,
                 "Unknown, duplicate, conflicting, or already accepted scheduled module")
            item = proof_plan["modules"][name]
            need(item == records[name]["source_binding"], "Original exact target source binding differs from reviewed universe")
            need(all(dep in ready for dep in item["imports"] if dep.startswith("P196.")),
                 "Missing original same-cohort predecessor; sibling imports are forbidden")
            source_api(file_at(basis / "original_target_sources", "sources/" + name.replace(".", "/") + ".lean"), records[name])
            scheduled.add(name); ready.add(name)
        accepted = master["completed_targets"]
        need(accepted == order[:len(accepted)] == artifact["accepted_target_order"], "Exact complete passed prefix required")
        need(set(child["modules"]) == set(parent_modules) | set(accepted) and len(child["modules"]) == pin["pairs"],
             "Child map is not original parent plus its complete passed prefix")
        for name, binding in parent_modules.items():
            need(child["modules"][name] == binding, "Child changed an inherited binding")
        accepted_ready = set(parent_modules)
        for index, name in enumerate(accepted):
            binding = child["modules"][name]
            need(name not in modules, "Duplicate accepted module, including same-source repeats")
            binding_matches(name, binding, records[name]["source_binding"])
            provenance = binding["provenance"]
            need(provenance["kind"] == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH" and
                 provenance["classification"] == NEW and provenance["definition_only"] is False and
                 provenance["new_mathematical_credit_in_original_batch"] is True,
                 "New accepted binding has incorrect original provenance")
            need(all(dep in accepted_ready for dep in binding["imports"] if dep.startswith("P196.")),
                 "Accepted same-cohort dependency closure missing")
            accepted_ready.add(name)
            modules[name] = binding  # Preserve the entire original entry verbatim.
            owners[name] = (cid, binding)
            membership[name] = {
                "kind": "UNCHANGED_ORIGINAL_PASSED_NATIVE_TARGET", "cohort_id": cid,
                "native_run_id": master["native_run_id"], "original_target_index": index,
                "original_master_sha256": artifact["execution_sha256"],
                "original_source_plan_sha256": artifact["source_plan_sha256"],
                "original_context_sha256": artifact["native_context_sha256"],
                "original_target_receipt_sha256": artifact["accepted_targets"][name]["receipt_sha256"],
            }
        started = list(master["targets"])
        summaries.append({
            "id": cid, "original_intake": pin, "original_master_status": master["status"],
            "original_master_sha256": artifact["execution_sha256"], "native_run_id": master["native_run_id"],
            "original_target_order": order, "original_completed_targets": accepted,
            "original_nonpassed_started_targets": [x for x in started if x not in accepted],
            "original_unstarted_targets": order[len(started):],
            "original_chain_length": child["receipt"]["chain_length"],
            "all_failed_and_skipped_evidence_preserved": True,
        })
    d4_scheduled = sorted((records[n]["start"], records[n]["count"]) for n in scheduled if records[n]["role"] == "d4_leaf")
    need(all(a + b <= c for (a, b), (c, _) in zip(d4_scheduled, d4_scheduled[1:])), "Cross-cohort D4 range overlap")
    d4_accepted = [r for n, r in records.items() if n in modules and r["role"] == "d4_leaf"]
    scope = {
        "known_source_universe_modules": 239, "actual_common_parent_pairs": len(parent_modules),
        "actual_combined_pairs": len(modules), "actual_original_new_accepted_modules": len(modules) - len(parent_modules),
        "actual_original_new_endpoint_count": sum(len(modules[n]["endpoints"]) for n in modules if n not in parent_modules),
        "d4_domain": 237443, "d4_accepted_leaf_modules": len(d4_accepted),
        "d4_accepted_indices": sum(r["count"] for r in d4_accepted),
        "d3_accepted_group_modules": sum(n in modules and r["role"] == "d3_group" for n, r in records.items()),
        "d3_original_full_summary_present": any(n in modules and r["role"] == "d3_full" for n, r in records.items()),
        "typed_aggregate_created_by_this_intake": False, "new_mathematical_results_in_this_intake": 0,
        "policy": "Preserve every declared original complete passed prefix, including partial failed cohorts.",
    }
    return {"modules": modules, "owners": owners, "membership": membership, "cohorts": summaries, "scope": scope}


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")


def fsync_directory(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def write_json(path, value, replace=False):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    need(not os.path.lexists(path) or replace, "Refuse to overwrite output")
    if os.path.lexists(path):
        need(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1,
             "Receipt replacement must not affect any linked original")
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("xb") as stream:
        stream.write(encoded(value)); stream.flush(); os.fsync(stream.fileno())
    os.replace(temporary, path)
    fsync_directory(path.parent)


def saved_roots(directory, plan):
    roots = {"parent": Path(directory) / "provenance/common_parent"}
    roots.update({c["id"]: Path(directory) / "provenance/cohorts" / c["id"] for c in plan["cohorts"]})
    return roots


def immutable_link_possible(path, binding, device):
    current = Path(path).lstat()
    need(stat.S_ISREG(current.st_mode) and not Path(path).is_symlink(), "Regular source required")
    need(stat.S_IMODE(current.st_mode) == binding["mode"] and current.st_size == binding["bytes"],
         "Source mode or size changed")
    need(not (binding["mode"] & 0o7000), "Special permission bits forbidden")
    return current.st_dev == device and not (binding["mode"] & 0o222)


def storage_preflight(out, roots, snapshots, result, plan, reference_paths, pins):
    """A bounded full-tree plan; no copy-first/dedup-later assumption."""
    out = Path(out)
    out_parent = canonical_root(out.parent)
    destinations = saved_roots(out, plan)
    device = out_parent.stat().st_dev
    fs = os.statvfs(out_parent)
    block = max(4096, fs.f_frsize)
    actions, copy_bytes, copy_allocation, link_count, directory_count, journal_bytes = 0, 0, 0, 0, 0, 0
    def journal_bound(source, target, binding, link):
        row = {"source": str(source), "target": str(target),
               "method": "FRESH_IMMUTABLE_HARDLINK" if link else "FRESH_EXACT_COPY", **binding}
        return len((json.dumps(row, sort_keys=True) + "\n").encode("utf-8"))
    for key, root in roots.items():
        directory_count += len(snapshots[key]["directories"])
        for name, binding in snapshots[key]["files"].items():
            actions += 1
            link = immutable_link_possible(file_at(root, name), binding, device)
            journal_bytes += journal_bound(file_at(root, name), file_at(destinations[key], name), binding, link)
            if link:
                link_count += 1
            else:
                copy_bytes += binding["bytes"]
                copy_allocation += ((binding["bytes"] + block - 1) // block) * block
    payload_directories = set()
    for name, (owner, binding) in result["owners"].items():
        for key in ("source", "object"):
            rel = "payload/" + binding[key]
            identity = snapshots[owner]["files"][rel]
            actions += 1
            link = immutable_link_possible(file_at(roots[owner], rel), identity, device)
            journal_bytes += journal_bound(file_at(roots[owner], rel), file_at(out, rel), identity, link)
            if link:
                link_count += 1
            else:
                copy_bytes += identity["bytes"]
                copy_allocation += ((identity["bytes"] + block - 1) // block) * block
            payload_directories.update(str(x) for x in PurePosixPath(rel).parents if str(x) != ".")
    directory_count += len(payload_directories) + len(roots) + 4
    metadata = sum(p.stat().st_size for p in reference_paths.values()) + Path(pins).stat().st_size
    metadata += sum(len(encoded(x)) for x in (snapshots, result["modules"], result["membership"],
                                             result["cohorts"], result["scope"]))
    # Per-entry directory/journal allowance, plus bounded own metadata overhead.
    metadata_reserve = metadata + journal_bytes + (directory_count + actions + 32) * block + 16 * 1024**2
    policy = plan["storage"]
    need(copy_bytes <= policy["maximum_copy_bytes"], "Explicit original-byte copy budget exceeded")
    needed = copy_allocation + metadata_reserve + policy["minimum_free_after_bytes"]
    free = shutil.disk_usage(out_parent).free
    need(free >= needed, "Insufficient fresh space for full original evidence preservation")
    if fs.f_files:
        need(fs.f_favail >= actions - link_count + directory_count + 1024, "Insufficient free inodes")
    return {
        "schema": "e8-fanin-storage-preflight-v1", "mode": policy["mode"],
        "source_roots": {key: str(value) for key, value in roots.items()},
        "logical_file_actions": actions, "immutable_hardlink_actions": link_count,
        "exact_copy_actions": actions - link_count, "exact_copy_bytes": copy_bytes,
        "copy_allocation_bound": copy_allocation, "metadata_reserve_bytes": metadata_reserve,
        "journal_byte_bound": journal_bytes,
        "directory_count_bound": directory_count, "free_bytes_observed": free,
        "required_free_bytes": needed, "minimum_free_after_bytes": policy["minimum_free_after_bytes"],
        "all_original_tree_paths_retained": True, "original_files_modified": False,
    }


def materialize_file(source, target, binding, journal, reserve):
    """Fresh link to immutable same-device bytes, or fresh exact independent copy."""
    source, target = Path(source), Path(target)
    checked_file(source, binding["sha256"], binding["bytes"])
    target.parent.mkdir(parents=True, exist_ok=True)
    need(target.parent.resolve() == target.parent.absolute() and not os.path.lexists(target),
         "Unsafe or existing materialization target")
    link = immutable_link_possible(source, binding, target.parent.stat().st_dev)
    needed = reserve + (0 if link else binding["bytes"]) + 8192
    need(shutil.disk_usage(target.parent).free >= needed, "Storage reserve consumed by another operation")
    before = source.lstat()
    if link:
        os.link(source, target, follow_symlinks=False)
        after = target.lstat()
        need((before.st_dev, before.st_ino) == (after.st_dev, after.st_ino) and
             stat.S_ISREG(after.st_mode) and not (after.st_mode & 0o222), "Immutable hardlink mismatch")
        method = "FRESH_IMMUTABLE_HARDLINK"
    else:
        with source.open("rb") as incoming, target.open("xb") as outgoing:
            shutil.copyfileobj(incoming, outgoing, 1048576)
            outgoing.flush(); os.fsync(outgoing.fileno())
        need(target.stat().st_nlink == 1, "Copied target unexpectedly linked")
        target.chmod(binding["mode"])
        method = "FRESH_EXACT_COPY"
    checked_file(target, binding["sha256"], binding["bytes"])
    checked_file(source, binding["sha256"], binding["bytes"])
    after = source.lstat()
    need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_mode) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_mode),
         "Original source changed during materialization")
    need(stat.S_IMODE(target.lstat().st_mode) == binding["mode"], "Original file mode changed")
    fsync_directory(target.parent)
    entry = {"source": str(source), "target": str(target), "method": method, **binding}
    journal.write(json.dumps(entry, sort_keys=True) + "\n"); journal.flush(); os.fsync(journal.fileno())
    return method


def clone_tree(source, target, snapshot, journal, reserve):
    need(not os.path.lexists(target), "Original evidence destination already exists")
    Path(target).mkdir(parents=True, mode=0o700)
    for rel in sorted(snapshot["directories"], key=lambda x: (x.count("/"), x)):
        if rel:
            file_at(target, rel).mkdir(mode=0o700, exist_ok=False)
    counts = {"FRESH_IMMUTABLE_HARDLINK": 0, "FRESH_EXACT_COPY": 0}
    for rel, binding in snapshot["files"].items():
        method = materialize_file(file_at(source, rel), file_at(target, rel), binding, journal, reserve)
        counts[method] += 1
    for rel in sorted(snapshot["directories"], key=lambda x: (x.count("/"), x), reverse=True):
        directory = file_at(target, rel) if rel else Path(target)
        directory.chmod(snapshot["directories"][rel]); fsync_directory(directory)
    need(tree_snapshot(source) == snapshot and tree_snapshot(target) == snapshot,
         "Original evidence tree changed or copy differs")
    return counts


OUTPUT_JSON = {
    "modules": "modules.json", "membership": "membership.json",
    "cohorts": "original_cohorts.json", "scope": "scope.json",
}


def all_regular_files(root, include_directories=False):
    root = canonical_root(root)
    files, seen_directories = set(), set()
    for current, directories, names in os.walk(root, followlinks=False):
        current = Path(current)
        for name in directories:
            path = current / name
            need(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(), "Output symlink/special directory")
            seen_directories.add(path.relative_to(root).as_posix())
        for name in names:
            path = current / name
            need(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(), "Output symlink/special file")
            files.add(path.relative_to(root).as_posix())
    return (files, seen_directories) if include_directories else files


def verify_output(directory, plan, result, snapshots, receipt):
    directory = canonical_root(directory)
    need(receipt["schema"] == "e8-native-d3-d4-fanin-receipt-v1" and receipt["status"] == INTAKE_STATUS,
         "No completed fan-in metadata receipt")
    need(receipt["execution_mode"] == "metadata_only" and
         receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0,
         "Unexpected proof/query execution claim")
    need(not any(k in receipt for k in ("master", "chain_length", "completed_targets", "workflow_run")),
         "Synthetic proof master or serial chain is forbidden")
    need(receipt["source_plan_sha256"] == sha(directory / "source_pins.json") and
         read_json(directory / "source_pins.json") == plan, "Own original source plan changed")
    need(receipt["original_common_parent"] == plan["common_parent"] and
         receipt["shared_source"] == plan["shared_source"] and
         receipt["original_intake_direct_validation_calls"] == len(plan["cohorts"]) + 1,
         "Original parent/cohort evidence binding mismatch")
    need(receipt["all_original_chains_preserved"] is True and receipt["original_entries_unchanged"] is True and
         receipt["new_mathematical_results_in_this_intake"] == 0, "Improper fan-in acceptance description")
    need(receipt["pairs"] == len(result["modules"]) and
         receipt["reused_existing_pair_count"] == plan["common_parent"]["pairs"] and
         receipt["accepted_target_count"] == len(result["modules"]) - plan["common_parent"]["pairs"],
         "Actual derived module counts differ")
    need(receipt["modules_sha256"] == sha(directory / "modules.json"), "Combined map hash differs")
    for key, filename in OUTPUT_JSON.items():
        need(read_json(directory / filename) == result[key], "Derived original-evidence view differs: " + key)
    roots = saved_roots(directory, plan)
    expected = {"source_pins.json", "intake_receipt.json", "evidence_trees.json", "storage_plan.json",
                "storage_receipt.json", "storage_journal.jsonl"} | set(OUTPUT_JSON.values())
    expected |= {"metadata/" + name for name in REFERENCE_NAMES.values()}
    for key, root in roots.items():
        need(tree_snapshot(root, original=True) == snapshots[key], "Preserved original evidence tree changed")
        prefix = root.relative_to(directory).as_posix() + "/"
        expected.update(prefix + name for name in snapshots[key]["files"])
    need(read_json(directory / "evidence_trees.json") == snapshots, "Original tree snapshots differ")
    for name, (owner, binding) in result["owners"].items():
        for key, hash_key in (("source", "source_sha256"), ("object", "object_sha256")):
            path = file_at(directory / "payload", binding[key])
            identity = snapshots[owner]["files"]["payload/" + binding[key]]
            checked_file(path, binding[hash_key], identity["bytes"])
            need(stat.S_IMODE(path.lstat().st_mode) == identity["mode"], "Payload mode differs")
            expected.add("payload/" + binding[key])
        need(imports(file_at(directory / "payload", binding["source"])) == binding["imports"], "Payload imports differ")
    actual_files, actual_directories = all_regular_files(directory, include_directories=True)
    expected_directories = {str(parent) for name in expected for parent in PurePosixPath(name).parents
                            if str(parent) != "."}
    for key, root in roots.items():
        prefix = root.relative_to(directory).as_posix()
        expected_directories.update(prefix + "/" + name if name else prefix
                                    for name in snapshots[key]["directories"])
    need(actual_files == expected and actual_directories == expected_directories,
         "Unexpected or missing union output file/directory")
    records = receipt["own_file_bindings"]
    own = expected - {"intake_receipt.json"} - {
        name for name in expected if name.startswith("provenance/") or name.startswith("payload/")}
    need(set(records) == own, "Own metadata manifest differs")
    for name in own:
        path = file_at(directory, name)
        need(records[name] == {"bytes": path.stat().st_size, "sha256": sha(path)}, "Own metadata changed")
    stored = read_json(directory / "storage_receipt.json")
    need(stored["status"] == "FULL_ORIGINAL_TREES_MATERIALIZED" and
         stored["original_files_modified"] is False and stored["omitted_original_files"] == 0,
         "Incomplete original evidence materialization")
    need(stored["journal_sha256"] == sha(directory / "storage_journal.jsonl") and
         stored["preflight_sha256"] == sha(directory / "storage_plan.json"), "Storage evidence binding differs")


def recovered(directory, plan, util):
    """b9-compatible read-only acceptance API; no invented master/chain is returned."""
    runtime_guard()
    directory = canonical_root(directory)
    plan_shape(plan); controls(Path.cwd().resolve(), plan)
    need(read_json(directory / "source_pins.json") == plan, "Supplied intake plan differs")
    receipt = read_json(directory / "intake_receipt.json")
    need(receipt["status"] == INTAKE_STATUS, "Failed or unfinished intake")
    docs, _ = reference_documents(directory, plan, stored=True)
    roots = saved_roots(directory, plan)
    snapshots = read_json(directory / "evidence_trees.json")
    need(set(snapshots) == set(roots), "Original evidence root inventory differs")
    for key, root in roots.items():
        need(tree_snapshot(root, original=True) == snapshots[key], "Original preserved tree mismatch")
    result = validate_inputs(roots, plan, util, docs, snapshots)
    verify_output(directory, plan, result, snapshots, receipt)
    return {"modules": result["modules"], "payload": directory / "payload", "receipt": receipt,
            "receipt_path": directory / "intake_receipt.json",
            "original_cohort_receipts": result["cohorts"], "membership": result["membership"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins", required=True)
    parser.add_argument("--pins-sha256", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--parent-intake", required=True)
    parser.add_argument("--child-intake", action="append", required=True, metavar="ID=PATH")
    args = parser.parse_args()
    runtime_guard()
    repo = Path.cwd().resolve()
    pins = Path(args.pins).absolute()
    checked_file(pins, digest_string(args.pins_sha256))
    plan = read_json(pins)
    plan_shape(plan); controls(repo, plan)
    roots = {"parent": canonical_root(args.parent_intake)}
    for entry in args.child_intake:
        cid, separator, raw = entry.partition("=")
        need(separator and cid != "parent" and cid not in roots, "Duplicate or malformed child mapping")
        roots[cid] = canonical_root(raw)
    need(set(roots) == {"parent"} | {c["id"] for c in plan["cohorts"]}, "Missing or extra original child input")
    need(len(set(roots.values())) == len(roots), "Same input directory used twice")
    out = Path(os.path.abspath(args.out))
    canonical_root(out.parent)
    need(not os.path.lexists(out), "Every prior attempt must be preserved")
    need(not out.is_relative_to(repo) and not repo.is_relative_to(out), "Output cannot overlap source repository")
    for incoming in list(roots.values()) + [pins.parent]:
        need(not out.is_relative_to(incoming) and not incoming.is_relative_to(out), "Output overlaps an original input")
    need(shutil.disk_usage(out.parent).free >= 2 * 1024**2, "No space for initial failure receipt")
    out.mkdir(mode=0o700)
    receipt_path = out / "intake_receipt.json"
    receipt = {
        "schema": "e8-native-d3-d4-fanin-receipt-v1", "status": "starting", "execution_mode": "metadata_only",
        "compilers_invoked": 0, "checkers_invoked": 0, "graph_queries_invoked": 0,
        "source_plan_sha256": args.pins_sha256,
    }
    write_json(receipt_path, receipt)
    try:
        docs, reference_paths = reference_documents(repo, plan)
        # Source validation and the fresh-space requirement precede all large
        # evidence materialization. Failures retain the initial owned receipt.
        snapshots = {key: tree_snapshot(path, original=True) for key, path in roots.items()}
        util = utility(repo, plan)
        result = validate_inputs(roots, plan, util, docs, snapshots)
        storage = storage_preflight(out, roots, snapshots, result, plan, reference_paths, pins)
        with (out / "source_pins.json").open("xb") as stream:
            stream.write(pins.read_bytes()); stream.flush(); os.fsync(stream.fileno())
        write_json(out / "storage_plan.json", storage)
        write_json(out / "evidence_trees.json", snapshots)
        destinations = saved_roots(out, plan)
        materialized = {"FRESH_IMMUTABLE_HARDLINK": 0, "FRESH_EXACT_COPY": 0}
        reserve = plan["storage"]["minimum_free_after_bytes"]
        with (out / "storage_journal.jsonl").open("x", encoding="utf-8") as journal:
            for key, source in roots.items():
                counts = clone_tree(source, destinations[key], snapshots[key], journal, reserve)
                for method in counts:
                    materialized[method] += counts[method]
            for name, (owner, binding) in result["owners"].items():
                for key in ("source", "object"):
                    relative_payload = "payload/" + binding[key]
                    identity = snapshots[owner]["files"][relative_payload]
                    method = materialize_file(file_at(roots[owner], relative_payload),
                                              file_at(out, relative_payload), identity, journal, reserve)
                    materialized[method] += 1
        need(materialized["FRESH_IMMUTABLE_HARDLINK"] == storage["immutable_hardlink_actions"] and
             materialized["FRESH_EXACT_COPY"] == storage["exact_copy_actions"], "Storage actions differ from preflight")
        metadata = out / "metadata"; metadata.mkdir()
        for key, source in reference_paths.items():
            target = metadata / REFERENCE_NAMES[key]
            with target.open("xb") as stream:
                stream.write(source.read_bytes()); stream.flush(); os.fsync(stream.fileno())
            checked_file(target, plan[key]["sha256"], plan[key]["bytes"])
        for key, filename in OUTPUT_JSON.items():
            write_json(out / filename, result[key])
        write_json(out / "storage_receipt.json", {
            "status": "FULL_ORIGINAL_TREES_MATERIALIZED", "methods": materialized,
            "preflight_sha256": sha(out / "storage_plan.json"), "journal_sha256": sha(out / "storage_journal.jsonl"),
            "free_bytes_after": shutil.disk_usage(out).free, "original_files_modified": False,
            "omitted_original_files": 0, "all_original_receipt_bytes_preserved": True,
        })
        for key, source in roots.items():
            need(tree_snapshot(source, original=True) == snapshots[key], "An original input changed during output")
        need(shutil.disk_usage(out).free >= reserve, "Final storage reserve was not retained")
        checked_file(pins, args.pins_sha256)
        controls(repo, plan)
        own_files = all_regular_files(out) - {"intake_receipt.json"}
        own_files = {n for n in own_files if not n.startswith("provenance/") and not n.startswith("payload/")}
        receipt.update(
            status=INTAKE_STATUS, pairs=len(result["modules"]),
            reused_existing_pair_count=plan["common_parent"]["pairs"],
            accepted_target_count=len(result["modules"]) - plan["common_parent"]["pairs"],
            modules_sha256=sha(out / "modules.json"), original_common_parent=plan["common_parent"],
            shared_source=plan["shared_source"], original_intake_direct_validation_calls=len(plan["cohorts"]) + 1,
            metadata_git_validation_performed=True, all_original_chains_preserved=True,
            original_entries_unchanged=True, new_mathematical_results_in_this_intake=0,
            own_file_bindings={n: {"bytes": file_at(out, n).stat().st_size, "sha256": sha(file_at(out, n))}
                               for n in sorted(own_files)})
        # All original validators already ran above. Exact source/clone snapshots
        # and original pins are rechecked here; future b9 calls recovered afresh.
        # Keep the on-disk receipt unfinished until every final check returns.
        verify_output(out, plan, result, snapshots, receipt)
        write_json(receipt_path, receipt, replace=True)
    except BaseException as error:
        receipt.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        write_json(receipt_path, receipt, replace=True)
        raise
    finally:
        print(json.dumps({"status": receipt["status"], "receipt": str(receipt_path),
                          "pairs": receipt.get("pairs")}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
