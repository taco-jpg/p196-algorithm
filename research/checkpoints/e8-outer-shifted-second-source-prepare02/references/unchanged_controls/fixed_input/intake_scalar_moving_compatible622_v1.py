#!/usr/bin/env python3
"""Fixed622 composition from the actual620 forest and original Scalar03+Moving618 chain.

Both original validation branches remain in their own proof contexts. All616
complete common Local records and both full original evidence trees are retained.
Only the two original passed Scalar03/Moving records are added. No synthetic
proof master, serial chain, mathematical credit, or native edge above620 is
created. Native consumers require separately reviewed fixed622 dispatch.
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
PARTITIONED_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
PARTITIONED_SHA = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
PARTITIONED_BYTES = 55258
PARTITIONED_STATUS = "EXACT_PARTITIONED_DEPTH4_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
SELF_PATH = "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py"
UTILITY_PATH = "research/ci/d13_spatial4_periodfree/gate.py"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY_PATH = "research/ci/e8_prefix_certificate_recovery/intake127.py"
LEGACY_SHA = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
GATE_SHA = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
BASE_COMMIT = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
NEW = "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"
PLAN_SCHEMA = "e8-native-scalar-moving-compatible622-plan-v1"
INTAKE_STATUS = "EXACT_FIXED_SCALAR_MOVING622_BINDINGS_RESTORED_NO_PROOF_EXECUTION"
MAX_CHAIN_DEPTH = 64
EVEN = "P196.NeutralNineCap.EightBulkEvenCharge"
LOCAL = "P196.NeutralNineCap.EightBulkLocalColumns"
MASS = "P196.NeutralNineCap.EightBulkPhaseOneMassCover"
BOUNDARY = "P196.NeutralNineCap.EightBulkEvenTerminalBoundary"
CHARGE = "P196.NeutralNineCap.EightBulkPhaseOneCharge"
SCALAR = "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction"
MOVING = "P196.NeutralNineCap.EightBulkCanonicalMovingStencil"
EVEN_SOURCE = "8a6656662b76663a818540fcb6329c2cdb79106fcdf5330f330aefc9411ec329"
LOCAL_SOURCE = "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96"
FAILED_LOCAL_SOURCE = "989f7ca3903b59eec3cff0e65f5a7b077b178a996e57d72401f345fd40685f51"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources/"
BASE_SIBLING = {
    "path": "research/ci/e8_prefix_certificate_recovery/intake_physical_width_compatible620_v1.py",
    "sha256": "aedfeec8c8f0f8bcaaea7787ef866c037fb957966d3c7ee34f91c059e05d0058",
    "bytes": 65482
}
BASE_PROFILE = {
    "path": "research/ci/e8_prefix_certificate_recovery/physical_width_compatible620_profile_v1.json",
    "sha256": "178bc89a11d3b763f5a9aaec36b5ed7d1c3a90b4bb1bbef555a3d651a344f17b",
    "bytes": 49578
}
ORIGINAL_COMMON_PARENT = {
    "pairs": 616,
    "source_plan_sha256": "03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12",
    "intake_receipt_sha256": "0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491",
    "modules_sha256": "05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a"
}
COMMON_PARENT = {
    "pairs": 620,
    "source_plan_sha256": "1f8b84dfa06a34d6d7a5a9fd2dff1f6e5a61f45d08d6ac1f1f013fb139f663df",
    "intake_receipt_sha256": "f456983472da3510597ac974b84e3c96945a895963880739742a93d4cee33149",
    "modules_sha256": "49416e618d23c50b1f70684e09784704011c78d32714c6e6f255a2c3b15a9130"
}
FIXED_PARENTS = {
    "local": {
        "pairs": 616,
        "source_plan_sha256": "03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12",
        "intake_receipt_sha256": "0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491",
        "modules_sha256": "05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a"
    }
}
FIXED_INPUTS = {
    "scalar": {
        "pairs": 618,
        "source_plan_sha256": "3155e0cc5bb771ba7f8ac24899caa2acb27b500ff93c069acb258f051ebf0cae",
        "intake_receipt_sha256": "e0102bcf5b23fa4c16c8f5cb7b12d5a0f30b43e2c6f6a4ec2f1f67aa0391220d",
        "modules_sha256": "f203ab8706a2a3225b5a6c31a239db36802bb6de5e519161201a87cb54d826f6"
    }
}
FIXED_TARGET_ORDERS = {
    "scalar": [
        "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction",
        "P196.NeutralNineCap.EightBulkCanonicalMovingStencil"
    ]
}
FIXED_MODULES = {
    "scalar": [
        "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction",
        "P196.NeutralNineCap.EightBulkCanonicalMovingStencil"
    ]
}
FIXED_PARENT_COHORTS = {
    "scalar": "local"
}
FIXED_SOURCES = {
    "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction": "b0f246e481fff0b987d9f8e6a9ffdedc64c4bd8361591ff37707f5cfb393a0f1",
    "P196.NeutralNineCap.EightBulkCanonicalMovingStencil": "ebe819698918fccf2bb9ec34c6e63f3b60e312bed294a30bf02198e19a3516f8"
}
FIXED_BASE_SOURCES = {
    "P196.NeutralNineCap.EightBulkEvenCharge": "8a6656662b76663a818540fcb6329c2cdb79106fcdf5330f330aefc9411ec329",
    "P196.NeutralNineCap.EightBulkLocalColumns": "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96",
    "P196.NeutralNineCap.EightBulkPhaseOneMassCover": "6ba63b839e69e1bd64020a401913836909c5dbf91b5fef20531be63d6bdba5d8",
    "P196.NeutralNineCap.EightBulkEvenTerminalBoundary": "5082803f84ce900bd4fda6ae5e594a3e3635485d9ed9eacfbe31d0c0a8d4f764",
    "P196.NeutralNineCap.EightBulkPhaseOneCharge": "4d5be2d37000515b996006c999bdabd05d868e75e824fca8bd7e90c26b219123"
}
BASE_FOREST = {
    "base_effective_ancestry_depth": 14,
    "base_forest": {
        "composition_layers": 1,
        "kind": "FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST",
        "maximum_effective_ancestry_depth": 14,
        "maximum_original_chain_length": 13,
        "original_chain_lengths": {
            "even": 13,
            "local": 13
        }
    },
    "composition_layers": 1,
    "kind": "FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST",
    "maximum_effective_ancestry_depth": 15,
    "maximum_input_ancestry_depth": 14,
    "original_chain_lengths": {
        "boundary": 14,
        "charge": 14,
        "mass": 14
    }
}
PROFILE_BINDING = {
    "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json",
    "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb",
    "bytes": 44980
}
REFERENCE_NAMES = {"composition_profile": "composition_profile.json"}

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
    if pin == COMMON_PARENT:
        expected_path, expected_sha = BASE_SIBLING["path"], BASE_SIBLING["sha256"]
    else:
        need(pin in FIXED_INPUTS.values() or pin in FIXED_PARENTS.values(),
             "Only the fixed original Local616 and Scalar03+Moving618 tuples are admitted")
        expected_path, expected_sha = PARTITIONED_PATH, PARTITIONED_SHA
    plan = read_json(Path(root) / "source_pins.json")
    need(plan["intake_path"] == expected_path and plan["intake_sha256"] == expected_sha,
         "The original intake implementation differs from its fixed profile")
    need(plan["runtime"] == RUNTIME and encoded(plan["limits"]) == encoded(LIMITS), "Original runtime/limits mismatch")
    need(plan["utility_path"] == UTILITY_PATH and plan["utility_sha256"] == UTILITY_SHA and
         plan["legacy_intake_path"] == LEGACY_PATH and plan["legacy_intake_sha256"] == LEGACY_SHA,
         "Original intake control paths or hashes changed")
    return plan


def controls(repo, plan):
    runtime_guard()
    need(plan["intake_path"] == SELF_PATH and plan["intake_sha256"] == sha(__file__),
         "Fixed compatible622 validator/source-plan mismatch")
    checked_file(file_at(repo, SELF_PATH), plan["intake_sha256"])
    need(plan["original_native_intake"] == {
        "path": ORIGINAL_PATH, "sha256": ORIGINAL_SHA, "bytes": ORIGINAL_BYTES},
        "Original b00 implementation is fixed")
    need(plan["original_partitioned_intake"] == {
        "path": PARTITIONED_PATH, "sha256": PARTITIONED_SHA, "bytes": PARTITIONED_BYTES},
        "Original ded888 implementation is fixed")
    need(plan["base_sibling_intake"] == BASE_SIBLING and plan["base_sibling_profile"] == BASE_PROFILE,
         "The accepted fixed620 validator and original profile are unchanged")
    for binding in (BASE_SIBLING, BASE_PROFILE):
        checked_file(file_at(repo, binding["path"]), binding["sha256"], binding["bytes"])
    for path_key, digest_key, path, digest in (
        ("utility_path", "utility_sha256", UTILITY_PATH, UTILITY_SHA),
        ("legacy_intake_path", "legacy_intake_sha256", LEGACY_PATH, LEGACY_SHA),
    ):
        need(plan[path_key] == path and plan[digest_key] == digest, "Pinned control mismatch")
        checked_file(file_at(repo, path), digest)
    checked_file(file_at(repo, ORIGINAL_PATH), ORIGINAL_SHA, ORIGINAL_BYTES)
    checked_file(file_at(repo, PARTITIONED_PATH), PARTITIONED_SHA, PARTITIONED_BYTES)
    need(plan["composition_profile"] == PROFILE_BINDING, "Only the fixed compatible622 profile is admitted")
    checked_file(file_at(repo, PROFILE_BINDING["path"]), PROFILE_BINDING["sha256"], PROFILE_BINDING["bytes"])
    need(plan["runtime"] == RUNTIME and encoded(plan["limits"]) == encoded(LIMITS), "Runtime or limits changed")


def original_helper(repo, plan):
    controls(repo, plan)
    path = file_at(repo, ORIGINAL_PATH)
    spec = importlib.util.spec_from_file_location("exact_original_b00_for_d4_fanin", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper


def base_sibling_helper(repo, plan):
    controls(repo, plan)
    path = file_at(repo, BASE_SIBLING["path"])
    spec = importlib.util.spec_from_file_location("exact_original_fixed_even_local617", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper


def partitioned_helper(repo, plan):
    controls(repo, plan)
    path = file_at(repo, PARTITIONED_PATH)
    spec = importlib.util.spec_from_file_location("exact_original_ded888_for_even_local", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper


def utility(repo, plan):
    """Gate-compatible entry point; load the exact existing utility through b00."""
    return original_helper(Path(repo).resolve(), plan).utility(repo, plan)


def plan_shape(plan):
    required = {"schema", "status", "execution_mode", "intake_path", "intake_sha256",
                "original_native_intake", "original_partitioned_intake", "base_sibling_intake",
                "base_sibling_profile", "utility_path", "utility_sha256",
                "legacy_intake_path", "legacy_intake_sha256", "runtime", "limits",
                "common_parent", "cohorts", "storage"} | set(REFERENCE_NAMES)
    need(isinstance(plan, dict) and set(plan) == required, "Unknown or missing compatible622 plan field")
    need(plan["schema"] == PLAN_SCHEMA and plan["execution_mode"] == "metadata_only",
         "Wrong compatible622 schema/mode")
    need(plan["status"] == "ACTUAL_ORIGINAL_RECORDS_BOUND_PENDING_COMPOSITION", "Actual input plan required")
    intake_pin(plan["common_parent"])
    need(plan["common_parent"] == COMMON_PARENT, "The exact accepted Compatible620 forest is required")
    need(plan["base_sibling_intake"] == BASE_SIBLING and plan["base_sibling_profile"] == BASE_PROFILE,
         "The executed fixed620 profile is required")
    descriptor(plan["composition_profile"])
    need(plan["composition_profile"] == PROFILE_BINDING, "Fixed composition profile differs")
    cohorts = plan["cohorts"]
    need(isinstance(cohorts, list) and len(cohorts) == 1, "Exactly one fixed original Scalar618 branch is required")
    need([c["id"] for c in cohorts] == ["scalar"], "Fixed original extension order differs")
    for item in cohorts:
        need(set(item) == {"id", "intake", "transport_artifact", "target_order",
                          "parent_cohort", "parent_intake"}, "Original extension descriptor fields")
        intake_pin(item["intake"]); intake_pin(item["parent_intake"])
        need(item["intake"] == FIXED_INPUTS[item["id"]], "Different original extension intake tuple")
        need(item["parent_cohort"] == FIXED_PARENT_COHORTS[item["id"]] and
             item["parent_intake"] == FIXED_PARENTS[item["parent_cohort"]],
             "Original616 parent must remain its own Local context")
        need(item["target_order"] == FIXED_TARGET_ORDERS[item["id"]], "Original complete target order differs")
        need(isinstance(item["transport_artifact"], dict), "Original complete transport descriptor required")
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


def reviewed_profile(plan, docs, parent_modules, parent_root):
    profile = docs["composition_profile"]
    need(profile["schema"] == "e8-fixed-compatible620-scalar618-evidence-profile-v1" and
         profile["status"] == "FIXED_ORIGINAL_EVIDENCE_PROFILE_BOUND",
         "Fixed compatible622 evidence profile must be fully bound")
    need(profile["base_input"] == plan["common_parent"] == COMMON_PARENT and
         profile["common_original616"] == ORIGINAL_COMMON_PARENT,
         "Profile/base/common616 mismatch")
    need(profile["original_validation_helpers"] == {
        "base_620": BASE_SIBLING, "base_profile": BASE_PROFILE,
        "original_children": plan["original_partitioned_intake"]},
        "Profile original validator pins differ")
    need(profile["fixed_original_parents"] == FIXED_PARENTS and profile["base_forest"] == BASE_FOREST,
         "Original fixed620 forest or the actual Local616 context differs")
    need(len(parent_modules) == 620 and all(name in parent_modules for name in FIXED_BASE_SOURCES) and
         not any(name in parent_modules for name in (SCALAR, MOVING)),
         "The accepted base scope differs")
    need(profile["base_accepted_bindings"] == {name: parent_modules[name] for name in FIXED_BASE_SOURCES} and
         all(parent_modules[name]["source_sha256"] == digest for name, digest in FIXED_BASE_SOURCES.items()),
         "Complete accepted base contribution records differ")
    cohorts = profile["cohorts"]
    need([c["id"] for c in cohorts] == ["scalar"], "Fixed profile extension order differs")
    need(profile["unbound_required_original_fields"] == [] and
         profile["known_publications"] == {
             "compatible620": "634d7388e850ccb578c700d12e4eec50d5270c50",
             "scalar618": "c77faf88e0e7b47fa9c2ef122d833414b51bd837"},
         "Actual original Compatible620 or Scalar618 custody differs")
    records = {}
    for cohort, declared in zip(cohorts, plan["cohorts"]):
        keys = ("id", "intake", "transport_artifact", "target_order", "parent_cohort", "parent_intake")
        need(declared == {key: cohort[key] for key in keys},
             "Actual source plan does not bind the complete fixed original extension")
        cid = cohort["id"]
        need(cohort["intake"] == FIXED_INPUTS[cid] and
             cohort["parent_cohort"] == FIXED_PARENT_COHORTS[cid] and
             cohort["parent_intake"] == FIXED_PARENTS[cohort["parent_cohort"]],
             "Original child or original parent tuple differs")
        need(cohort["completed_targets"] == FIXED_MODULES[cid] and
             set(cohort["accepted_bindings"]) == set(cohort["completed_targets"]),
             "Only the exact two original Scalar03+Moving contributions are allowed")
        need(cohort["intake_chain_length"] == cohort["expected_intake_chain_length"] == 14,
             "Actual original extension depth differs")
        for name, binding in cohort["accepted_bindings"].items():
            need(isinstance(binding, dict) and name not in records and name not in parent_modules,
                 "Missing, repeated or already inherited contribution")
            need(binding["source_sha256"] == FIXED_SOURCES[name] and
                 binding["provenance"]["original_source_binding"] == cohort["original_proof_targets"][name],
                 "Original accepted source record differs")
            records[name] = binding
    need(set(records) == {SCALAR, MOVING}, "Exactly the two fixed original additions are required")
    failed = profile["original_failed_same_name_history"]
    need(failed["cohort_id"] == "even" and failed["module"] == LOCAL and
         failed["source_sha256"] == FAILED_LOCAL_SOURCE and failed["status"] == "failed" and
         failed["accepted"] is False, "Failed Local01 remains unaccepted original history")
    required = set()
    pending = [dependency for binding in records.values() for dependency in binding["imports"]
               if dependency.startswith("P196.")]
    while pending:
        name = pending.pop()
        if name in required:
            continue
        need(name in parent_modules, "An addition requires an absent or new sibling dependency")
        required.add(name)
        need(len(required) <= len(parent_modules), "Dependency closure exceeded the fixed base")
        pending.extend(d for d in parent_modules[name]["imports"] if d.startswith("P196."))
    need(len(required) == profile["required_base_import_count"] == 100 and
         sorted(required) == profile["required_base_imports"], "Exact base100 import closure differs")
    need(profile["required_consumers_import_count"] == 103 and
         profile["required_consumers_additions"] == [LOCAL, BOUNDARY, SCALAR, MOVING],
         "The consumer closure is distinct from the whole622 input"
    )
    consumer_records = dict(parent_modules); consumer_records.update(records)
    consumer_required, pending = set(), [MOVING, BOUNDARY, SCALAR]
    while pending:
        name = pending.pop()
        if name in consumer_required:
            continue
        need(name in consumer_records, "An OuterUniform dependency is absent from both original contexts")
        consumer_required.add(name)
        need(len(consumer_required) <= len(consumer_records), "Consumer closure exceeded the fixed union")
        pending.extend(d for d in consumer_records[name]["imports"] if d.startswith("P196."))
    need(len(consumer_required) == 103 and sorted(consumer_required) == profile["required_consumers_imports"],
         "The exact OuterUniform logical103 import closure differs")
    need(profile["source_freezes_are_distinct"] is True and profile["synthetic_master_forbidden"] is True and
         profile["original_records_rewritten"] is False, "Invalid original-context preservation policy")
    need(all(value is None for value in profile["actual_output"].values()), "Profile cannot invent a future output")
    return profile, records


def tree_snapshot(root, original=False):
    """Inventory complete regular-file trees; never follow links or omit ancestry."""
    root = canonical_root(root)
    if original:
        names = {x.name for x in root.iterdir()}
        need(names <= ORIGINAL_ROOT_NAMES and ORIGINAL_ROOT_NAMES - {"original"} <= names,
             "Unexpected original intake root membership")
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
    """Original b00/ded888 omit only their parent root redundant original extraction."""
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
    item = record["source_binding"]
    checked_file(path, item["sha256"], item["bytes"])
    need(imports(path) == item["imports"], "Actual original source imports differ")
    need(item["module"].startswith("P196.") and
         item["path"] == SOURCE_PREFIX + item["module"].replace(".", "/") + ".lean",
         "Original source identity/path differs")
    need(item["classification"] == NEW and item["definition_only"] is False and
         item["new_mathematical_credit"] is True, "Original proof source classification differs")


def required_evidence(proof_plan, fixed):
    need(proof_plan["runner_sha256"] == GATE_SHA and proof_plan["intake_sha256"] == PARTITIONED_SHA and
         proof_plan["intake_path"] == PARTITIONED_PATH and proof_plan["utility_sha256"] == UTILITY_SHA and
         proof_plan["runtime"] == RUNTIME and encoded(proof_plan["limits"]) == encoded(LIMITS),
         "Original child gate/runtime/control mismatch")
    need(proof_plan["native_input"] == fixed["parent_intake"],
         "The original Scalar03+Moving proof keeps its own exact Local616 parent")
    need(proof_plan["target_order"] == fixed["target_order"] and
         proof_plan["modules"] == fixed["original_proof_targets"], "Complete original proof source scope differs")
    need(set(proof_plan["modules"]) == set(proof_plan["target_order"]), "Original scheduled source set differs")
    # This composition profile was not part of any historical proof plan.


def validate_inputs(roots, plan, util, docs, snapshots, depth=0):
    """Validate the actual620 forest and original Scalar618 chain without rebasing any proof."""
    runtime_guard()
    need(type(depth) is int and 0 <= depth < MAX_CHAIN_DEPTH, "Explicit finite ancestry bound")
    repo = Path.cwd().resolve()
    controls(repo, plan); plan_shape(plan)
    checked_file(Path(util.__file__).resolve(), UTILITY_SHA)
    need(Path(util.__file__).resolve() == file_at(repo, UTILITY_PATH).resolve(), "Wrong supplied utility module")
    sibling = base_sibling_helper(repo, plan)
    partitioned = partitioned_helper(repo, plan)
    need(set(roots) == {"parent", "scalar"} and set(snapshots) == set(roots),
         "Fixed original root mapping differs")
    parent_plan = original_plan(roots["parent"], plan["common_parent"])
    parent = sibling.recovered(roots["parent"], parent_plan, util, depth + 1)
    parent_modules = parent["modules"]
    need(len(parent_modules) == 620 == plan["common_parent"]["pairs"] and
         parent["forest_ancestry"] == BASE_FOREST and
         parent["receipt"]["pairs"] == 620,
         "Actual fixed620 base or its ancestry differs")
    profile, accepted_records = reviewed_profile(plan, docs, parent_modules, roots["parent"])
    original_roots = sibling.saved_roots(roots["parent"], parent_plan)
    nested_parent_plan = sibling.original_plan(original_roots["parent"], sibling.COMMON_PARENT)
    original_root = canonical_root(original_roots["parent"] / "provenance/cohorts/local")
    original_plan(original_root, FIXED_PARENTS["local"])
    original_maps = {"local": read_json(original_root / "modules.json")}
    common_names = set(parent_modules) - {EVEN, MASS, BOUNDARY, CHARGE}
    need(len(common_names) == 616 and set(original_maps["local"]) == common_names and
         len(original_maps["local"]) == 616, "The complete original common616 membership differs")
    need(all(original_maps["local"][name] == parent_modules[name] for name in common_names),
         "A complete original Local616 record differs from the accepted620 forest")
    modules = dict(parent_modules)
    owners = {name: ("parent", binding) for name, binding in modules.items()}
    membership = {name: {"kind": "UNCHANGED_FIXED_COMPATIBLE620_BINDING"} for name in modules}
    identities, summaries, child_depths = set(), [], {}
    for original_cohort in parent_plan["cohorts"] + nested_parent_plan["cohorts"]:
        artifact = original_cohort["transport_artifact"]
        for category, value in (("run", artifact["native_run_id"]), ("master", artifact["execution_sha256"]),
                                ("context", artifact["native_context_sha256"]), ("plan", artifact["source_plan_sha256"]),
                                ("transport", artifact["sha256"])):
            identities.add((category, value))
    for cohort, fixed in zip(plan["cohorts"], profile["cohorts"]):
        cid, root, pin = cohort["id"], roots[cohort["id"]], cohort["intake"]
        parent_id = cohort["parent_cohort"]
        original_parent = original_maps[parent_id]
        original_contract = FIXED_PARENTS[parent_id]
        need(cid == fixed["id"] and pin == fixed["intake"] and
             cohort["parent_intake"] == fixed["parent_intake"] == original_contract,
             "Fixed original extension or own-parent tuple differs")
        child_plan = original_plan(root, pin)
        artifact = child_plan["transport_artifact"]
        need(artifact == cohort["transport_artifact"] == fixed["transport_artifact"] and
             artifact["execution_mode"] == "native", "Original complete native transport descriptor differs")
        child = partitioned.recovered(root, child_plan, util, depth + 1)
        master = child["master"]
        need(child["receipt"]["status"] == PARTITIONED_STATUS and
             child["receipt"]["chain_length"] == fixed["intake_chain_length"] == 14 and
             child["receipt"]["parent_intake_receipt_sha256"] == original_contract["intake_receipt_sha256"],
             "Original extension receipt, own-parent receipt or chain depth differs")
        child_depths[cid] = child["receipt"]["chain_length"]
        need(master["schema"] == "e8-native-depth4-partitioned-literal-gate-v1" and
             master["execution_mode"] == "native", "Original partitioned native master required")
        need(master["status"] == fixed["original_master_status"], "Original terminal outcome differs")
        original_prefix = "provenance/common_parent/provenance/cohorts/" + parent_id
        need(parent_projection(snapshots[cid], "parent_intake") ==
             parent_projection(snapshots["parent"], original_prefix),
             "The original extension parent tree differs from its own preserved616 chain")
        need(master["verified_import_bindings"] == original_parent,
             "The original proof was not checked against its exact complete616 map")
        need(master["native_input_contract"] == original_contract and
             {"pairs": artifact["baseline_pair_count"],
              "source_plan_sha256": artifact["baseline_source_plan_sha256"],
              "intake_receipt_sha256": artifact["baseline_intake_receipt_sha256"],
              "modules_sha256": artifact["baseline_modules_sha256"]} == original_contract,
             "Original parent source/receipt/map/count tuple differs")
        basis = Path(root) / "proof_basis"
        proof_plan = read_json(basis / "source_pins.json")
        checked_file(basis / "source_pins.json", fixed["proof_plan_sha256"])
        required_evidence(proof_plan, fixed)
        context = master["native_context"]
        fixed_context = fixed["original_source_context"]
        for key in ("source_commit", "source_tree", "native_run_id"):
            need(master[key] == artifact[key] == context[key] == fixed_context[key],
                 "Original per-cohort context differs")
        need(master["source_plan_sha256"] == artifact["source_plan_sha256"] == context["source_plan_sha256"] ==
             fixed_context["source_plan_sha256"] == fixed["proof_plan_sha256"],
             "Original per-cohort proof plan differs")
        need(artifact["native_context_sha256"] == fixed_context["native_context_sha256"],
             "Original context bytes differ")
        packet = artifact["native_source_packet"]
        need(context["source_bundle_sha256"] == packet["bundle_sha256"] == fixed_context["bundle_sha256"] and
             context["source_bundle_base_commit"] == fixed_context["base_commit"] == BASE_COMMIT,
             "Original per-cohort bundle binding differs")
        for category, value in (("run", master["native_run_id"]), ("master", artifact["execution_sha256"]),
                                ("context", artifact["native_context_sha256"]), ("plan", artifact["source_plan_sha256"]),
                                ("transport", artifact["sha256"])):
            need((category, value) not in identities, "Same original cohort/result supplied twice")
            identities.add((category, value))
        order = proof_plan["target_order"]
        need(order == cohort["target_order"] == fixed["target_order"], "Original complete target order differs")
        started = list(master["targets"])
        expected_started_count = len(fixed["completed_targets"]) + (1 if fixed["original_master_status"] == "failed" else 0)
        need(started == order[:expected_started_count], "Exact original started prefix differs")
        need({name: master["targets"][name]["status"] for name in started} ==
             {name: ("passed" if name in fixed["completed_targets"] else "failed") for name in started},
             "Original passed and failed started-target statuses differ")
        ready = set(original_parent)
        for name in order:
            item = proof_plan["modules"][name]
            need(name not in original_parent and name not in ready, "Original scheduled identity already present")
            need(item == fixed["original_proof_targets"][name], "Original exact scheduled source binding differs")
            need(all(dep in ready for dep in item["imports"] if dep.startswith("P196.")),
                 "Missing original same-cohort predecessor")
            source_api(file_at(basis / "original_target_sources", "sources/" + name.replace(".", "/") + ".lean"),
                       {"source_binding": item})
            ready.add(name)
        accepted = master["completed_targets"]
        need(accepted == fixed["completed_targets"] == order[:len(accepted)] == artifact["accepted_target_order"] and
             accepted == FIXED_MODULES[cid], "Only the exact original two-target passed prefix may contribute")
        need(set(child["modules"]) == set(original_parent) | set(accepted) and
             len(child["modules"]) == pin["pairs"] == 618, "Extra or missing original extension contribution")
        for name, binding in original_parent.items():
            need(child["modules"][name] == binding == parent_modules[name],
                 "An extension changed an inherited complete record")
        accepted_ready = set(original_parent)
        for index, name in enumerate(accepted):
            binding = child["modules"][name]
            need(name not in modules, "Duplicate accepted module, including same-source repeats")
            need(binding == fixed["accepted_bindings"][name] == accepted_records[name],
                 "Original full accepted source/object/provenance record differs")
            binding_matches(name, binding, fixed["original_proof_targets"][name])
            provenance = binding["provenance"]
            need(provenance["kind"] == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH" and
                 provenance["classification"] == NEW and provenance["definition_only"] is False and
                 provenance["new_mathematical_credit_in_original_batch"] is True,
                 "Accepted contribution has incorrect original provenance")
            need(all(dep in accepted_ready for dep in binding["imports"] if dep.startswith("P196.")),
                 "Accepted original dependency closure missing")
            accepted_ready.add(name)
            modules[name] = binding
            owners[name] = (cid, binding)
            membership[name] = {
                "kind": "UNCHANGED_ORIGINAL_PASSED_NATIVE_TARGET", "cohort_id": cid,
                "original_parent_cohort": parent_id, "original_parent_intake": original_contract,
                "native_run_id": master["native_run_id"], "original_target_index": index,
                "original_master_sha256": artifact["execution_sha256"],
                "original_source_plan_sha256": artifact["source_plan_sha256"],
                "original_context_sha256": artifact["native_context_sha256"],
                "original_target_receipt_sha256": artifact["accepted_targets"][name]["receipt_sha256"],
            }
        summaries.append({
            "id": cid, "original_intake": pin, "original_parent_cohort": parent_id,
            "original_parent_intake": original_contract, "original_master_status": master["status"],
            "original_master_sha256": artifact["execution_sha256"], "native_run_id": master["native_run_id"],
            "original_source_commit": artifact["source_commit"], "original_source_tree": artifact["source_tree"],
            "original_bundle_sha256": packet["bundle_sha256"],
            "original_target_order": order, "original_completed_targets": accepted,
            "original_started_targets": started,
            "original_target_statuses": {name: master["targets"][name]["status"] for name in started},
            "original_unstarted_targets": order[len(started):],
            "original_blocked_targets_record": master.get("blocked_targets", []),
            "original_nonaccepted_targets": [name for name in order if name not in accepted],
            "original_chain_length": child_depths[cid],
            "all_failed_and_skipped_evidence_preserved": True,
        })
    base_depth = parent["forest_ancestry"]["maximum_effective_ancestry_depth"]
    maximum_input = max([base_depth] + list(child_depths.values()))
    ancestry = {
        "kind": "FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST",
        "base_forest": parent["forest_ancestry"],
        "base_effective_ancestry_depth": base_depth,
        "original_chain_lengths": child_depths,
        "maximum_input_ancestry_depth": maximum_input,
        "composition_layers": 1,
        "maximum_effective_ancestry_depth": maximum_input + 1,
    }
    need(base_depth == maximum_input == 15 and depth + maximum_input + 1 <= MAX_CHAIN_DEPTH,
         "Maximum inherited forest/chain depth plus the new layer exceeds the fixed bound")
    need(len(modules) == 622 and set(modules) - set(parent_modules) == {SCALAR, MOVING},
         "Only accepted620 plus the two fixed original contributions is permitted")
    need(modules[LOCAL]["source_sha256"] == LOCAL_SOURCE and
         modules[LOCAL]["source_sha256"] != FAILED_LOCAL_SOURCE,
         "Failed Local01 cannot supply the accepted LocalColumns binding")
    endpoint_count = sum(len(record["endpoints"]) for record in accepted_records.values())
    need(endpoint_count == 4, "Fixed additional original endpoint count differs")
    scope = {
        "actual_common_parent_pairs": 620, "original_common616_pairs": 616,
        "actual_combined_pairs": len(modules), "actual_additional_original_modules": 2,
        "actual_additional_original_endpoint_count": endpoint_count,
        "all_original_contribution_modules": 7, "all_original_contribution_endpoints": 13,
        "required_base_dependency_pairs": 100, "consumer_import_closure_pairs": 103,
        "distinct_original_source_freezes": 6,
        "failed_same_name_source_retained_only_as_history": FAILED_LOCAL_SOURCE,
        "accepted_local_source": LOCAL_SOURCE, "ancestry": ancestry,
        "typed_aggregate_created_by_this_intake": False, "new_mathematical_results_in_this_intake": 0,
        "policy": "Validate the fixed620 forest and original Scalar03+Moving618 chain in its original Local616 context; preserve every full record and evidence tree.",
    }
    need(profile["prospective_output"] == {
        "pairs": len(modules), "unchanged_base_pairs": 620, "original_common_parent_pairs": 616,
        "additional_original_accepted_contribution_count": 2, "additional_original_endpoint_count": endpoint_count,
        "all_original_accepted_contribution_count": 7, "all_original_endpoint_count": 13,
        "base_effective_ancestry_depth": base_depth, "maximum_input_ancestry_depth": maximum_input,
        "composition_layers": 1, "maximum_effective_ancestry_depth": maximum_input + 1,
        "new_mathematical_results": 0}, "Fixed output scope differs from validated original evidence")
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
    need(receipt["schema"] == "e8-native-scalar-moving-compatible622-receipt-v1" and receipt["status"] == INTAKE_STATUS,
         "No completed fixed compatible622 metadata receipt")
    need(receipt["execution_mode"] == "metadata_only" and
         receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0,
         "Unexpected proof/query execution claim")
    need(not any(k in receipt for k in ("master", "chain_length", "completed_targets", "workflow_run")),
         "Synthetic proof master or serial chain is forbidden")
    need(receipt["source_plan_sha256"] == sha(directory / "source_pins.json") and
         read_json(directory / "source_pins.json") == plan, "Own original source plan changed")
    need(receipt["base_forest_intake"] == plan["common_parent"] and
         receipt["composition_profile_sha256"] == PROFILE_BINDING["sha256"] and
          receipt["ancestry"] == result["scope"]["ancestry"] and
         receipt["direct_input_validation_calls"] == len(plan["cohorts"]) + 1,
         "Original parent/cohort evidence binding mismatch")
    need(receipt["all_original_chains_preserved"] is True and receipt["original_entries_unchanged"] is True and
         receipt["new_mathematical_results_in_this_intake"] == 0, "Improper fixed622 composition description")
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
        need(tree_snapshot(root, original=(key != "parent")) == snapshots[key], "Preserved original evidence tree changed")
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


def recovered(directory, plan, util, depth=0):
    """Gate-compatible original-evidence API; no invented master or serial chain."""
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
        need(tree_snapshot(root, original=(key != "parent")) == snapshots[key], "Original preserved tree mismatch")
    result = validate_inputs(roots, plan, util, docs, snapshots, depth)
    verify_output(directory, plan, result, snapshots, receipt)
    return {"modules": result["modules"], "payload": directory / "payload", "receipt": receipt,
            "receipt_path": directory / "intake_receipt.json",
            "original_cohort_receipts": result["cohorts"], "membership": result["membership"],
            "forest_ancestry": result["scope"]["ancestry"]}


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
        "schema": "e8-native-scalar-moving-compatible622-receipt-v1", "status": "starting", "execution_mode": "metadata_only",
        "compilers_invoked": 0, "checkers_invoked": 0, "graph_queries_invoked": 0,
        "source_plan_sha256": args.pins_sha256,
    }
    write_json(receipt_path, receipt)
    try:
        docs, reference_paths = reference_documents(repo, plan)
        # Source validation and the fresh-space requirement precede all large
        # evidence materialization. Failures retain the initial owned receipt.
        snapshots = {key: tree_snapshot(path, original=(key != "parent")) for key, path in roots.items()}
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
            need(tree_snapshot(source, original=(key != "parent")) == snapshots[key], "An original input changed during output")
        need(shutil.disk_usage(out).free >= reserve, "Final storage reserve was not retained")
        checked_file(pins, args.pins_sha256)
        controls(repo, plan)
        own_files = all_regular_files(out) - {"intake_receipt.json"}
        own_files = {n for n in own_files if not n.startswith("provenance/") and not n.startswith("payload/")}
        receipt.update(
            status=INTAKE_STATUS, pairs=len(result["modules"]),
            reused_existing_pair_count=plan["common_parent"]["pairs"],
            accepted_target_count=len(result["modules"]) - plan["common_parent"]["pairs"],
            modules_sha256=sha(out / "modules.json"), base_forest_intake=plan["common_parent"],
            composition_profile_sha256=PROFILE_BINDING["sha256"], ancestry=result["scope"]["ancestry"],
            direct_input_validation_calls=len(plan["cohorts"]) + 1,
            metadata_git_validation_performed=True, all_original_chains_preserved=True,
            original_entries_unchanged=True, new_mathematical_results_in_this_intake=0,
            own_file_bindings={n: {"bytes": file_at(out, n).stat().st_size, "sha256": sha(file_at(out, n))}
                               for n in sorted(own_files)})
        # All original validators already ran above. Exact source/clone snapshots
        # and original pins are rechecked here; future declared gates call recovered afresh.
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
