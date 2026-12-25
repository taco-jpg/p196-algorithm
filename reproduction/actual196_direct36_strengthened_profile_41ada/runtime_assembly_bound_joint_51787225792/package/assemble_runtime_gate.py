#!/usr/bin/env python3
"""Inert, once-only metadata assembly for the reviewed original36 constructor.

No network, compiler, checker, encoder, adapter, control program or native query
is invoked. FINAL_PLAN_SHA256 remains None in this source-only preparation.
A populated child and independent execution review are required before any read.
"""
from pathlib import Path, PurePosixPath
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import sys
import zlib

sys.dont_write_bytecode = True
FINAL_PLAN_SHA256 = 'c6ff3c990ffe9a72d2fd985687c676bc3a1e6c8a650e913057db38162d16b178'
MAX_FILE_BYTES = 4 * 1024 * 1024
MAX_INPUT_BYTES = 128 * 1024 * 1024
MAX_DECODED_BYTES = 128 * 1024 * 1024
MIN_FREE_RESERVE = 64 * 1024 * 1024
ORDER = "cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection"
DRIVER = "dfa196_search/run_actual196_direct36_strengthened_profile.py"
BINDING = "dfa196_search/direct36_strengthened_profile_binding.json"
GUARD = "dfa196_search/profile_strengthened_gate.py"
PROOF = "dfa196_search/profile_strengthened_proof"
MANIFEST = PROOF + "/frozen_evidence_manifest.json"
OLD_GATES = ("incoming_profile_gate", "anchored_successor_gate",
             "reachable_cutoff_gate", "inactive_tail_gate",
             "inactive_profile_gate", "reverse_profile_gate")
BINDING_REMAINDER_SHA = "1834fd90fa4d391bd9ba3a83db6a3734dff305bf8ddaac991d1d6671e04f3d44"
REFERENCE_PINS = json.loads(r'''{
  "available_proof_specifications.unbound.json": {
    "path": "available_proof_specifications.unbound.json",
    "bytes": 13183,
    "sha256": "ae41ca41aaa16a65d19d5f26b956d5d9f28ec049a02281a143cd9de29d121436"
  },
  "available_evidence_manifest.unbound.json": {
    "path": "available_evidence_manifest.unbound.json",
    "bytes": 40609,
    "sha256": "f342ad1c197782c431f3e3e53c3caa98c3813fc76809730f634d47e034f6e4ae"
  },
  "known_input_inventory.json": {
    "path": "known_input_inventory.json",
    "bytes": 203443,
    "sha256": "d0e5df14e89669ce18d57014a1f14e1bfb72b273bef40a5a7d8d41871c47a50c"
  },
  "integration_review_contract.unbound.json": {
    "path": "integration_review_contract.unbound.json",
    "bytes": 4252,
    "sha256": "7ae74fe0cc10ef928d09af067a82786a48d70830d0f154031712fd5373aa497f"
  },
  "references/canonical_core_manifest.json": {
    "path": "references/canonical_core_manifest.json",
    "bytes": 80960,
    "sha256": "d0bf33c11b33642a9bfab877e27bad775e29c832be00e1a55c35878771bfe460"
  },
  "references/runtime_guard.py.template": {
    "path": "references/runtime_guard.py.template",
    "bytes": 68772,
    "sha256": "55d32c6c760b6ca9f07d931239a3fa8b471996323fb0f6ffc43181b8f231da02"
  },
  "references/constructor_enablement.json": {
    "path": "references/constructor_enablement.json",
    "bytes": 2668,
    "sha256": "1a2bb97df8c188ff96e44256a94322c7ed5782745f16305a5b54d4b7c22ad7a9"
  },
  "references/core_binding.json": {
    "path": "references/core_binding.json",
    "bytes": 101676,
    "sha256": "7b0722f03eb47895cd8aea0bcf82a5bb8a4658a8795fac25414669e4840fb3a9"
  },
  "references/core_driver.py.txt": {
    "path": "references/core_driver.py.txt",
    "bytes": 46046,
    "sha256": "efe85480705c831eccf8c546c74fd8da58dcb97d09c85ff1d29df86a8fa5b992"
  }
}''')
ZERO_TARGET_COUNTS = {
    "compile_calls": 0, "checker_calls": 0, "proof_replays": 0,
    "control_calls": 0, "adapter_calls": 0, "solver_calls": 0, "native_queries": 0,
}

class AssemblyError(RuntimeError):
    pass

def need(condition, message):
    if not condition:
        raise AssemblyError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False, allow_nan=False).encode("utf-8")

def serialize(value):
    return (json.dumps(value, sort_keys=True, indent=2,
                       ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")

def same(left, right, message):
    need(canonical(left) == canonical(right), message)

def integer(value, minimum=0):
    return type(value) is int and value >= minimum

def digest_value(value):
    return type(value) is str and re.fullmatch(r"[0-9a-f]{64}", value) is not None

def git_value(value):
    return type(value) is str and re.fullmatch(r"[0-9a-f]{40}", value) is not None

def pairs_unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON member")
        result[key] = value
    return result

def no_constant(value):
    raise AssemblyError("Non-finite JSON value")

def strict_json(raw):
    return json.loads(raw, object_pairs_hook=pairs_unique, parse_constant=no_constant)

def relative(name):
    need(type(name) is str and name and "\\" not in name and "\0" not in name,
         "Canonical relative path required")
    path = PurePosixPath(name)
    need(not path.is_absolute() and path.as_posix() == name and
         all(x not in ("", ".", "..") for x in path.parts),
         "Canonical relative path required")
    return path

def absolute_directory(value):
    need(type(value) is str and value.startswith("/") and "\\" not in value and
         PurePosixPath(value).as_posix() == value and
         all(x not in (".", "..") for x in PurePosixPath(value).parts),
         "Canonical absolute directory required")
    path = Path(value)
    current = Path("/")
    for part in path.parts[1:]:
        current /= part
        info = os.lstat(current)
        need(stat.S_ISDIR(info.st_mode) and not stat.S_ISLNK(info.st_mode),
             "Existing non-symlink directory required")
    return path

def inside(root, name):
    rel = relative(name)
    current = root
    for part in rel.parts[:-1]:
        current /= part
        info = os.lstat(current)
        need(stat.S_ISDIR(info.st_mode) and not stat.S_ISLNK(info.st_mode),
             "Input parent must be an existing regular directory")
    return root.joinpath(*rel.parts)

def descriptor(path, raw):
    return {"path": path, "bytes": len(raw), "sha256": sha(raw)}

def validate_descriptor(entry, *, positive=False):
    need(type(entry) is dict and set(entry) == {"path", "bytes", "sha256"},
         "Exact raw descriptor required")
    relative(entry["path"])
    need(integer(entry["bytes"], 1 if positive else 0) and
         entry["bytes"] <= MAX_FILE_BYTES and digest_value(entry["sha256"]),
         "Bounded byte count and digest required")
    return entry

class Inputs:
    def __init__(self):
        self.reads = {}
        self.total = 0
        self.decoded = 0
        self.payloads = {}

    def read(self, root, entry):
        validate_descriptor(entry)
        path = inside(root, entry["path"])
        key = str(path)
        if key in self.reads:
            stored = self.reads[key]
            same(stored["entry"], entry, "A local input has conflicting descriptors")
            return stored["raw"]
        before = os.lstat(path)
        need(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode) and
             before.st_size == entry["bytes"], "Pinned regular input differs")
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
        try:
            with os.fdopen(fd, "rb") as stream:
                opened = os.fstat(stream.fileno())
                need((opened.st_dev, opened.st_ino, opened.st_size) ==
                     (before.st_dev, before.st_ino, before.st_size),
                     "Input identity changed before read")
                raw = stream.read(entry["bytes"] + 1)
                after_fd = os.fstat(stream.fileno())
        except BaseException:
            raise
        after = os.lstat(path)
        fields = lambda x: (x.st_dev, x.st_ino, x.st_size, x.st_mtime_ns, x.st_ctime_ns)
        need(fields(before) == fields(after_fd) == fields(after) and
             len(raw) == entry["bytes"] and sha(raw) == entry["sha256"],
             "Pinned input changed during read")
        self.total += len(raw)
        need(self.total <= MAX_INPUT_BYTES, "Aggregate input bound exceeded")
        self.reads[key] = {"root": root, "entry": dict(entry), "raw": raw}
        return raw

    def material(self, root, row):
        need(type(row) is dict and
             set(row) >= {"path", "bytes", "sha256", "transport"},
             "Payload transport descriptor required")
        decoded = {key: row[key] for key in ("path", "bytes", "sha256")}
        validate_descriptor(decoded)
        tr = row["transport"]
        need(type(tr) is dict and tr.get("kind") in ("raw", "gzip"),
             "Only exact raw and gzip carriers are supported")
        carrier = tr.get("carrier")
        need(type(carrier) is dict and
             set(carrier) == {"path", "git_blob", "bytes", "sha256"} and
             git_value(carrier["git_blob"]) and
             carrier["path"] == "carriers/" + carrier["git_blob"],
             "Exact immutable Git carrier required")
        raw = self.read(root, {k: carrier[k] for k in ("path", "bytes", "sha256")})
        need(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
             == carrier["git_blob"], "Original Git blob identity differs")
        if tr["kind"] == "raw":
            need(set(tr) == {"kind", "carrier"}, "Unexpected raw transport fields")
            value = raw
        else:
            need(set(tr) == {"kind", "carrier", "decoded"}, "Unexpected gzip fields")
            same(tr["decoded"], {"bytes": row["bytes"], "sha256": row["sha256"]},
                 "Exact decoded identity differs")
            # These are the two already accepted object carriers, not an archive.
            need(carrier["git_blob"] in {
                "112fab692cdc5dd116f74fa76b8b55ce218107ff",
                "2fb014886f2b6db9cd0e187350fdfb1e6f000294"},
                "Only the two reviewed accepted gzip objects may be decoded")
            decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
            value = decoder.decompress(raw, row["bytes"] + 1)
            need(decoder.eof and not decoder.unconsumed_tail and
                 not decoder.unused_data, "Single bounded gzip stream required")
        need(len(value) == row["bytes"] and sha(value) == row["sha256"],
             "Decoded original bytes differ")
        self.decoded += len(value)
        need(self.decoded <= MAX_DECODED_BYTES, "Aggregate decoded bound exceeded")
        old = self.payloads.get(row["path"])
        need(old is None or old == value, "Conflicting payload destination")
        self.payloads[row["path"]] = value
        return value

    def readback(self):
        result = {}
        fresh = Inputs()
        for path, record in sorted(self.reads.items()):
            raw = fresh.read(record["root"], record["entry"])
            need(raw == record["raw"], "Original input bytes changed")
            result[path] = {"bytes": len(raw), "sha256": sha(raw)}
        return result

def write_new(root, name, raw):
    rel = relative(name)
    current = root
    for part in rel.parts[:-1]:
        current /= part
        if not current.exists():
            current.mkdir()
        info = os.lstat(current)
        need(stat.S_ISDIR(info.st_mode) and not stat.S_ISLNK(info.st_mode),
             "Owned output parent differs")
    path = root.joinpath(*rel.parts)
    need(not path.exists() and not path.is_symlink(), "Refuse existing or partial output")
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(path.stat().st_size == len(raw) and path.read_bytes() == raw,
         "Exact output readback failed")
    return descriptor(name, raw)

def one_change(raw, before, after, label):
    need(before != after and raw.count(before) == 1 and raw.count(after) == 0,
         "Ambiguous source substitution: " + label)
    result = raw.replace(before, after, 1)
    need(result.replace(after, before, 1) == raw, "Source inverse differs: " + label)
    return result, {"label": label, "before": before.decode("utf-8"),
                    "after": after.decode("utf-8"), "occurrences": 1,
                    "before_sha256": sha(raw), "after_sha256": sha(result)}

def selector(value, path):
    need(type(path) is list and 1 <= len(path) <= 12 and
         all(type(x) is str and x for x in path), "Typed nonempty JSON selector required")
    for part in path:
        need(type(value) is dict and part in value, "Original review selector absent")
        value = value[part]
    return value

def proof_specs(available, actual):
    need(type(actual) is dict and set(actual) == set(available[4]),
         "Complete actual Joint specification required")
    for key, expected in available[4].items():
        if expected is not None and key != "acceptance_state":
            same(actual[key], expected, "The frozen Joint source contract changed")
    need(actual["acceptance_state"] == "FULL_PASS_EXISTING_EVIDENCE",
         "Genuine independent Joint acceptance is absent")
    hashes = ("source_sha256", "object_sha256", "compile_receipt_sha256",
              "compile_harness_sha256", "compile_protection_sha256", "primary_sha256",
              "official_receipt_sha256", "invocation_receipt_sha256", "plan_sha256",
              "wrapper_sha256", "execution_review_sha256", "protected_map_sha256")
    for key in hashes:
        need(digest_value(actual[key]), "Incomplete actual Joint digest")
    need(integer(actual["object_bytes"], 64) and
         integer(actual["protected_map_count"], 1) and
         integer(actual["prior_unknown_official_attempts"]) and
         type(actual["compile_command"]) is list and actual["compile_command"] and
         type(actual["primary_schema"]) is str and actual["primary_schema"] and
         type(actual["invocation_schema"]) is str and actual["invocation_schema"] and
         actual["first_replay_field"] in ("first_official_replay", "first_successful_official_replay"),
         "Incomplete actual Joint provenance")
    return copy.deepcopy(available[:4]) + [copy.deepcopy(actual)]

def bind_joint_review(plan, spec, inputs, carrier_root):
    entry = plan["joint_acceptance_review"]
    need(type(entry) is dict and set(entry) == {"file", "selectors", "status"},
         "The genuine independent Joint acceptance review remains unbound")
    fields = {"status", "primary_sha256", "source_sha256", "object_sha256",
              "official_receipt_sha256", "invocation_receipt_sha256"}
    need(type(entry["selectors"]) is dict and set(entry["selectors"]) == fields and
         type(entry["status"]) is str and entry["status"].startswith("PASS_"),
         "Actual independent acceptance selectors required")
    need(entry["file"].get("path") == "acceptance/joint_independent_review.json",
         "Separate fixed independent acceptance-review path required")
    raw = inputs.material(carrier_root, entry["file"])
    data = strict_json(raw)
    for name in fields:
        expected = entry["status"] if name == "status" else spec[name]
        same(selector(data, entry["selectors"][name]), expected,
             "Actual independent Joint acceptance is not bound to the original proof")
    return raw

def fill_manifest(plan, available, specs, known, inputs, carrier_root, contract):
    manifest = copy.deepcopy(available)
    need(type(plan["joint_files"]) is dict and
         set(plan["joint_files"]) == set(manifest["proofs"]["joint_witness"]),
         "Exactly sixteen actual Joint evidence roles required")
    for role, old in manifest["proofs"]["joint_witness"].items():
        row = plan["joint_files"][role]
        need(type(row) is dict and set(row) == {"path", "bytes", "sha256", "transport"},
             "Exact actual Joint raw file plus transport required")
        for key, expected in old.items():
            if expected is not None:
                same(row[key], expected, "Frozen Joint evidence path or source changed")
        inputs.material(carrier_root, row)
        manifest["proofs"]["joint_witness"][role] = {
            key: row[key] for key in ("path", "bytes", "sha256")}
    integration = plan["integration_review"]
    need(type(integration) is dict and set(integration) ==
         {"path", "bytes", "sha256", "transport"} and
         integration["path"] == available["integration_review"]["path"],
         "Genuine final integration review remains unbound")
    integration_raw = inputs.material(carrier_root, integration)
    actual = strict_json(integration_raw)
    expected = copy.deepcopy(contract["required_when_actual"])
    expected["primary_sha256"]["joint_witness"] = specs[4]["primary_sha256"]
    for key, value in expected.items():
        need(key in actual, "Actual integration field absent")
        same(actual[key], value, "Actual same-witness integration review differs")
    manifest["integration_review"] = {k: integration[k] for k in ("path", "bytes", "sha256")}
    manifest["status"] = "BOUND_ACTUAL_FULL_EVIDENCE"
    manifest["specs"] = specs
    entries = list(known)
    entries += [{"group": "joint_witness", "role": role, **entry}
                for role, entry in manifest["proofs"]["joint_witness"].items()]
    entries += [{"group": "integration", "role": "review", **manifest["integration_review"]}]
    need(len(entries) == len({r["path"] for r in entries}) == 105,
         "Complete unique 105-role runtime inventory required")
    payloads = [{k: row[k] for k in ("path", "bytes", "sha256")} for row in entries]
    for row in payloads:
        need(row["path"].startswith(PROOF + "/"), "Evidence leaves the owned proof directory")
        same(descriptor(row["path"], inputs.payloads[row["path"]]), row,
             "Evidence payload differs from exact original descriptor")
    manifest["payloads"] = sorted(payloads, key=lambda row: row["path"])
    return manifest, integration_raw

def generated_sources(plan, refs, inputs, manifest, specs):
    manifest_raw = serialize(manifest)
    template = refs["references/runtime_guard.py.template"]
    guard = template
    edits = []
    values = {
        "FROZEN_MANIFEST_SHA256": sha(manifest_raw),
        "FROZEN_MANIFEST_BYTES": len(manifest_raw),
        "SHARED_CONTROL_RESULT_SHA": manifest["controls"]["projections"]["files"]["receipt"]["sha256"],
        "SHARED_CONTROL_INVOCATION_SHA": manifest["controls"]["projections"]["files"]["invocation"]["sha256"],
        "SHARED_CONTROL_ACTUAL_REVIEW_SHA": manifest["controls"]["projections"]["files"]["actual_review"]["sha256"],
        "INTEGRATION_REVIEW_SHA": manifest["integration_review"]["sha256"],
    }
    for name, value in values.items():
        before = (name + " = None\n").encode()
        literal = str(value) if type(value) is int else json.dumps(value)
        after = (name + " = " + literal + "\n").encode()
        guard, delta = one_change(guard, before, after, "guard/" + name)
        edits.append(delta)
    pattern = rb"SPECS = json\.loads\(r'''[\s\S]*?'''\)"
    matches = list(re.finditer(pattern, guard))
    need(len(matches) == 1, "The reviewed guard must have one literal specification block")
    old_specs = matches[0].group()
    new_specs = ("SPECS = json.loads(r'''" +
                 json.dumps(specs, indent=2, ensure_ascii=False, allow_nan=False) +
                 "''')").encode("utf-8")
    guard, delta = one_change(guard, old_specs, new_specs, "guard/SPECS")
    edits.append(delta)
    recovered = guard
    for delta in reversed(edits):
        recovered = recovered.replace(delta["after"].encode(), delta["before"].encode(), 1)
    need(recovered == template, "The populated guard does not invert to the reviewed template")
    guard_entry = descriptor(GUARD, guard)
    manifest_entry = descriptor(MANIFEST, manifest_raw)
    pin = {"schema": "p196-profile-strengthened-proof-pin-v1",
           "status": "FULL_KERNEL_PASS", "project": "ProfileStrengthenedWitness",
           "module_count": 5, "endpoint_count": 29, "states": 36, "order": ORDER,
           "runtime_accepted": True, "guard": guard_entry,
           "evidence_manifest": manifest_entry}
    binding_original = refs["references/core_binding.json"]
    need(inputs.payloads[BINDING] == binding_original, "Canonical binding carrier differs")
    binding = strict_json(binding_original)
    remainder = copy.deepcopy(binding)
    remainder.pop("profile_strengthened_gate")
    need(sha(canonical(remainder)) == BINDING_REMAINDER_SHA,
         "Canonical original binding remainder differs")
    binding["profile_strengthened_gate"] = pin
    recovered_binding = copy.deepcopy(binding)
    recovered_binding["profile_strengthened_gate"] = strict_json(binding_original)["profile_strengthened_gate"]
    same(recovered_binding, strict_json(binding_original), "Only the new proof pin may change")
    binding_raw = serialize(binding)
    driver = refs["references/core_driver.py.txt"]
    need(inputs.payloads[DRIVER] == driver, "Canonical driver carrier differs")
    enablement = strict_json(refs["references/constructor_enablement.json"])
    need(type(enablement["allowed_driver_edits"]) is list and
         len(enablement["allowed_driver_edits"]) == 3,
         "Exactly three reviewed constructor substitutions required")
    replacements = {"__BOUND_GUARD_SHA256__": sha(guard),
                    "__BOUND_BINDING_SHA256__": sha(binding_raw)}
    driver_edits = []
    for row in enablement["allowed_driver_edits"]:
        need(type(row["occurrences"]) is int and row["occurrences"] == 1,
             "Exact single-occurrence constructor substitution required")
        before = row["before"]
        after = row.get("after", row.get("after_template"))
        need(type(before) is str and type(after) is str, "Frozen source strings required")
        for old, new in replacements.items():
            after = after.replace(old, new)
        driver, delta = one_change(driver, before.encode(), after.encode(), "constructor")
        driver_edits.append(delta)
    recovered = driver
    for row in reversed(driver_edits):
        recovered = recovered.replace(row["after"].encode(), row["before"].encode(), 1)
    need(recovered == refs["references/core_driver.py.txt"],
         "Actual driver does not invert to its complete canonical source")
    generated = {
        "runtime_manifest": (manifest_entry, manifest_raw),
        "guard": (guard_entry, guard),
        "binding": (descriptor(BINDING, binding_raw), binding_raw),
        "driver": (descriptor(DRIVER, driver), driver),
        "pin": (descriptor("strengthened_binding/runtime_pin.json", serialize(pin)), serialize(pin)),
    }
    need(type(plan["expected_generated"]) is dict and
         set(plan["expected_generated"]) == set(generated),
         "Independent final expected generated identities are absent")
    for name, (entry, raw) in generated.items():
        validate_descriptor(plan["expected_generated"][name], positive=True)
        same(entry, plan["expected_generated"][name],
             "Generated byte identity differs from independently reviewed expectation")
    return generated, pin, {"guard": edits, "driver": driver_edits,
                            "binding_only_new_pin": True, "all_inverses_exact": True}

def by_hash(inputs, root, name, digest):
    need(digest_value(digest), "Unbound required file digest")
    path = inside(root, name)
    info = os.lstat(path)
    need(stat.S_ISREG(info.st_mode) and not stat.S_ISLNK(info.st_mode) and
         0 <= info.st_size <= MAX_FILE_BYTES, "Bounded pinned regular file required")
    return inputs.read(root, {"path": name, "bytes": info.st_size, "sha256": digest})

def load_preflight(args):
    inputs = Inputs()
    package = absolute_directory(args.package)
    carriers = absolute_directory(args.carrier_root)
    need(package != carriers and not package.is_relative_to(carriers) and
         not carriers.is_relative_to(package), "Separate immutable package and carrier roots required")
    plan_raw = by_hash(inputs, package, "assembly_plan.json", FINAL_PLAN_SHA256)
    plan = strict_json(plan_raw)
    need(type(plan) is dict and plan.get("schema") ==
         "p196-strengthened-final-runtime-assembly-plan-v1" and
         plan.get("status") == "BOUND_GENUINE_JOINT_AND_INTEGRATION_READY_FOR_METADATA_COPY",
         "This unbound source preparation cannot perform a metadata copy")
    same(plan["references"], REFERENCE_PINS, "Frozen available input references changed")
    same(plan["limits"], {"maximum_file_bytes": MAX_FILE_BYTES,
                         "maximum_input_bytes": MAX_INPUT_BYTES,
                         "maximum_decoded_bytes": MAX_DECODED_BYTES,
                         "minimum_free_reserve_bytes": MIN_FREE_RESERVE},
         "Reviewed bounded file limits changed")
    same(plan["execution_policy"], {"metadata_only": True, "metadata_copy_limit": 1,
                                   "automatic_retry": False, **ZERO_TARGET_COUNTS},
         "Only one new metadata copy is authorized")
    need(plan.get("actual_copy") is None and plan.get("native_enablement_context") is None and
         plan.get("native_query") is None, "Do not reuse an old copy or native context")
    need(type(plan["output_root"]) is str and
         re.fullmatch(r"/tmp/p196_strengthened_runtime_assembly_[a-z0-9_]{8,80}",
                      plan["output_root"]) is not None,
         "Reviewed fresh task-owned output directory required")
    output = Path(plan["output_root"])
    absolute_directory(str(output.parent))
    need(not output.exists() and not output.is_symlink(),
         "Never repeat or overwrite a prior assembly attempt")
    need(not output.is_relative_to(package) and not output.is_relative_to(carriers),
         "Output must be separate from every input")
    refs = {name: inputs.read(package, entry) for name, entry in REFERENCE_PINS.items()}
    known = strict_json(refs["known_input_inventory.json"])
    available_specs = strict_json(refs["available_proof_specifications.unbound.json"])
    available_manifest = strict_json(refs["available_evidence_manifest.unbound.json"])
    contract = strict_json(refs["integration_review_contract.unbound.json"])
    same(available_manifest["specs"], available_specs, "Available proof specifications differ")
    need(known["schema"] == "p196-strengthened-known-runtime-input-inventory-v1" and
         len(known["core_sources"]) == 268 and len(known["evidence"]) == 88,
         "Canonical known-input inventory differs")
    specs = proof_specs(available_specs, plan["joint_spec"])
    need(contract["status"] == "UNBOUND_EXPECTED_SCHEMA_ONLY_NOT_A_REVIEW" and
         contract["actual_review"] is None and contract["joint_primary_sha256"] is None,
         "A contract must not be substituted for an actual review")
    template_pin = plan.get("runner_template_sha256")
    need(digest_value(template_pin), "Original assembly template pin is unbound")
    runner_path = Path(__file__)
    need(runner_path.is_absolute() and runner_path.parent == package and
         runner_path.name == "assemble_runtime_gate.py", "Exact installed assembly source required")
    runner_info = os.lstat(runner_path)
    need(stat.S_ISREG(runner_info.st_mode) and not stat.S_ISLNK(runner_info.st_mode) and
         runner_info.st_size <= MAX_FILE_BYTES, "Bounded exact assembly source required")
    # The independent review pins the actual source; its recovered inert template is pinned in the plan.
    review_raw = by_hash(inputs, package, "independent_execution_review.json",
                         args.execution_review_sha256)
    review = strict_json(review_raw)
    need(digest_value(review.get("runner_sha256")), "Final runner digest required")
    runner_raw = inputs.read(package, {"path": runner_path.name,
        "bytes": runner_info.st_size, "sha256": review["runner_sha256"]})
    bound_line = ("FINAL_PLAN_SHA256 = " + repr(FINAL_PLAN_SHA256) + "\n").encode()
    need(runner_raw.count(bound_line) == 1, "Exact final-plan literal binding required")
    recovered = runner_raw.replace(bound_line, b"FINAL_PLAN_SHA256 = None\n", 1)
    need(sha(recovered) == template_pin, "Assembly source does not invert to its reviewed template")
    need(review.get("status") == "PASS_BOUND_STRENGTHENED_RUNTIME_ASSEMBLY_EXECUTION" and
         git_value(review.get("reviewed_commit")) and
         type(review.get("metadata_copy_calls_allowed")) is int and
         review["metadata_copy_calls_allowed"] == 1,
         "A genuine final independent execution review is required")
    for name, value in {
        "plan_sha256": FINAL_PLAN_SHA256, "runner_sha256": sha(runner_raw),
        "runner_template_sha256": template_pin,
        "known_inventory_sha256": REFERENCE_PINS["known_input_inventory.json"]["sha256"],
        "integration_review_sha256": plan["integration_review"]["sha256"],
        "joint_primary_sha256": specs[4]["primary_sha256"],
        "joint_acceptance_review_sha256": plan["joint_acceptance_review"]["file"]["sha256"],
    }.items():
        same(review.get(name), value, "Final independent review byte binding differs")
    same(review.get("target_calls"), ZERO_TARGET_COUNTS,
         "Final review must authorize metadata only")
    same(review.get("expected_generated"), plan["expected_generated"],
         "Final review must bind every generated source identity")
    core = strict_json(refs["references/canonical_core_manifest.json"])
    need(len(core["files"]) == 268 and len({r["path"] for r in core["files"]}) == 268,
         "Exact original 268-source inventory required")
    same([{k: row[k] for k in ("path", "bytes", "sha256")} for row in known["core_sources"]],
         [{k: row[k] for k in ("path", "bytes", "sha256")} for row in core["files"]],
         "Known core inputs differ from the accepted original manifest")
    for row in known["core_sources"] + known["evidence"]:
        inputs.material(carriers, row)
    joint_review_raw = bind_joint_review(plan, specs[4], inputs, carriers)
    manifest, integration_raw = fill_manifest(
        plan, available_manifest, specs, known["evidence"], inputs, carriers, contract)
    generated, pin, derivation = generated_sources(plan, refs, inputs, manifest, specs)
    needed = 4 * (inputs.total + inputs.decoded) + MIN_FREE_RESERVE
    need(shutil.disk_usage(output.parent).free >= needed,
         "Insufficient reserved space for original inputs and preserved copy")
    return {"inputs": inputs, "plan": plan, "plan_raw": plan_raw,
            "review_raw": review_raw, "joint_review_raw": joint_review_raw,
            "manifest": manifest, "specs": specs, "generated": generated,
            "pin": pin, "derivation": derivation, "known": known, "output": output,
            "source_template_sha256": template_pin, "runner_sha256": sha(runner_raw),
            "integration_raw": integration_raw}

def check_written(root, expected):
    result = {}
    reads = Inputs()
    for name, raw in sorted(expected.items()):
        got = reads.read(root, descriptor(name, raw))
        need(got == raw, "Generated or copied original bytes changed")
        result[name] = descriptor(name, got)
    return result

def execute(data, state):
    inputs, plan, generated = data["inputs"], data["plan"], data["generated"]
    output, manifest, pin = data["output"], data["manifest"], data["pin"]
    source = output / "source"
    run_copy = output / "actual_copy"
    source.mkdir()
    run_copy.mkdir()
    original_sources = {row["path"]: inputs.payloads[row["path"]]
                        for row in data["known"]["core_sources"]}
    source_raw = dict(original_sources)
    for role in ("guard", "binding", "driver", "runtime_manifest"):
        entry, raw = generated[role]
        if role == "runtime_manifest":
            need(entry["path"] not in source_raw, "New manifest conflicts with an original source")
        source_raw[entry["path"]] = raw
    for entry in manifest["payloads"]:
        need(entry["path"] not in source_raw, "New evidence conflicts with original source")
        source_raw[entry["path"]] = inputs.payloads[entry["path"]]
    need(len(source_raw) == 374, "Exact prospective full source count differs")
    state["phase"] = "WRITE_EXACT_ORIGINALS_AND_REVIEWED_SOURCE_ENABLEMENT"
    for name, raw in sorted(source_raw.items()):
        write_new(source, name, raw)
    before_source = check_written(source, source_raw)
    inherited = strict_json(inputs.payloads[manifest["inherited_snapshot"]["path"]])
    config = {"states": 36, "profile_strengthened_gate": pin,
              "full_original_closure": True, "four_case_constraints": False,
              "native_proof_logging": True,
              "prefix_exclusions": "explicit_new_common_suffix_213",
              "profile_strengthened_order": ORDER, "native_search_state_reused": False,
              "native_learned_clauses_restored": False, "retained_completed_refinements": 6805,
              "direct_closure_binding_sha256": generated["binding"][0]["sha256"]}
    for key in OLD_GATES:
        config[key] = inherited[key]
    write_new(run_copy, "config.json", serialize(config))
    write_new(output, "provenance/final_plan.json", data["plan_raw"])
    write_new(output, "provenance/independent_execution_review.json", data["review_raw"])
    write_new(output, "provenance/joint_independent_acceptance_review.json", data["joint_review_raw"])
    write_new(output, "source_derivation.json", serialize(data["derivation"]))
    state["phase"] = "IMPORT_EXACT_METADATA_GUARD"
    guard_path = source / GUARD
    need(sha(guard_path.read_bytes()) == generated["guard"][0]["sha256"],
         "Generated metadata guard changed before import")
    spec = importlib.util.spec_from_file_location("p196_strengthened_metadata_guard", guard_path)
    need(spec is not None and spec.loader is not None, "Pinned metadata module loader required")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    state["phase"] = "SOLE_ORIGINAL_METADATA_COPY"
    state["metadata_guard_copy_invocations"] = 1
    write_new(output, "copy_started.json", serialize({
        "schema": "p196-strengthened-metadata-copy-started-v1",
        "status": "SOLE_METADATA_COPY_DISPATCHED", "plan_sha256": FINAL_PLAN_SHA256,
        "guard_sha256": generated["guard"][0]["sha256"],
        "metadata_guard_copy_invocations": 1, **ZERO_TARGET_COUNTS}))
    # This is the only guard operation. Its own source/copy readback is retained.
    identity = module.copy_gate_receipts(source, run_copy, pin)
    state["phase"] = "ORIGINAL_SOURCE_AND_COPIED_BYTE_READBACK"
    need(type(identity) is dict and identity.get("status") ==
         "PASS_BOUND_PROFILE_STRENGTHENED_FOUR_FAMILIES" and
         type(identity.get("source_payload_count")) is int and identity["source_payload_count"] == 105 and
         type(identity.get("copied_file_count")) is int and identity["copied_file_count"] == 111,
         "Actual complete metadata-copy identity required")
    same(identity.get("primary_sha256"), {s["key"]: s["primary_sha256"] for s in data["specs"]},
         "Actual identity differs from the five genuine primaries")
    expected_copy = {r["path"]: inputs.payloads[r["path"]] for r in manifest["payloads"]}
    expected_copy.update({
        PROOF + "/bound_constructor_driver.py.txt": generated["driver"][1],
        PROOF + "/bound_constructor_binding.json": generated["binding"][1],
        GUARD: generated["guard"][1], MANIFEST: generated["runtime_manifest"][1],
        "profile_strengthened_gate_pin.json": serialize(pin),
        "profile_strengthened_gate_identity.json": serialize(identity)})
    need(len(expected_copy) == 111, "Exact original copy inventory required")
    copied = check_written(run_copy, expected_copy)
    after_source = check_written(source, source_raw)
    same(before_source, after_source, "Original enabled source bytes changed during metadata copy")
    original_inputs = inputs.readback()
    write_new(output, "strengthened_binding/runtime_pin.json", generated["pin"][1])
    identity_entry = write_new(output, "strengthened_binding/identity.json", serialize(identity))
    readback = {"schema": "p196-strengthened-actual-copy-readback-v1",
                "status": "PASS_ACTUAL_PROFILE_STRENGTHENED_COPY_READBACK",
                "identity": identity, "all_bound_bytes_equal": True,
                "metadata_guard_copy_invocations": 1, **ZERO_TARGET_COUNTS,
                "plan_sha256": FINAL_PLAN_SHA256,
                "runner_sha256": data["runner_sha256"],
                "original_inputs_unchanged": original_inputs,
                "source_files": list(after_source.values()),
                "copied_files": list(copied.values()),
                "full_original_histories_preserved": True,
                "actual_native_emission_asserted": False,
                "native_activation": False}
    readback_entry = write_new(output, "strengthened_binding/readback.json", serialize(readback))
    inventory = {"schema": "p196-strengthened-enabled-source-inventory-v1",
                 "status": "ACTUAL_METADATA_COPY_ROOT_REVIEW_PENDING",
                 "source_files": 374, "source_groups": 50,
                 "files": list(after_source.values()),
                 "canonical_source_files": 268, "unchanged_canonical_files": 265,
                 "new_runtime_evidence_files": 106,
                 "actual_native_emission_asserted": False,
                 "P196": "UNRESOLVED", **ZERO_TARGET_COUNTS}
    write_new(output, "enabled_source_inventory.json", serialize(inventory))

    controls = manifest["controls"]
    context = {
        "schema": "p196-strengthened-native-operations-context-v1",
        "status": "BOUND_ACTUAL_FIVE_PROOFS_CONTROLS_AND_COPY",
        "native_dispatch_requires_original_preparation": True,
        "source_files": 374, "source_groups": 50,
        "primary_sha256": {s["key"]: s["primary_sha256"] for s in data["specs"]},
        "controls": {
            "unit_receipt_sha256": controls["cutoff_init"]["files"]["receipt.json"]["sha256"],
            "shared_receipt_sha256": controls["projections"]["files"]["receipt"]["sha256"],
            "shared_invocation_sha256": controls["projections"]["files"]["invocation"]["sha256"],
            "shared_actual_review_sha256": controls["projections"]["files"]["actual_review"]["sha256"]},
        "evidence_files": manifest["payloads"] + [generated["runtime_manifest"][0]],
        "enabled_sources": {generated[key][0]["path"]: generated[key][0]
                            for key in ("driver", "binding", "guard")},
        "gate_identity": identity_entry, "copy_readback": readback_entry,
        "integration_review": {"path": "source/" + manifest["integration_review"]["path"],
                               "bytes": len(data["integration_raw"]),
                               "sha256": sha(data["integration_raw"])},
        "runtime_manifest": generated["runtime_manifest"][0],
    }
    write_new(output, "operations_context.candidate.json", serialize(context))
    write_new(output, "assembly_completed.json", serialize({
        "schema": "p196-strengthened-runtime-assembly-result-v1",
        "status": "ACTUAL_METADATA_COPY_COMPLETE_FINAL_NATIVE_PACKET_REVIEW_PENDING",
        "plan_sha256": FINAL_PLAN_SHA256, "source_files": 374, "source_groups": 50,
        "metadata_guard_copy_invocations": 1, **ZERO_TARGET_COUNTS,
        "native_operations_templates_activated": False,
        "native_query": None, "refs_created": 0, "P196": "UNRESOLVED"}))
    state["phase"] = "METADATA_COPY_COMPLETE_ROOT_REVIEW_PENDING"
    print(json.dumps({"status": state["phase"], "output_root": str(output),
                      "identity_sha256": identity_entry["sha256"],
                      "copy_readback_sha256": readback_entry["sha256"],
                      "metadata_guard_copy_invocations": 1, **ZERO_TARGET_COUNTS}, sort_keys=True))

def main():
    # The inert source refuses before reading any filesystem or importing a payload.
    need(digest_value(FINAL_PLAN_SHA256),
         "UNBOUND: genuine Joint acceptance, integration and final execution review are absent")
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", required=True)
    parser.add_argument("--carrier-root", required=True)
    parser.add_argument("--execution-review-sha256", required=True)
    args = parser.parse_args()
    need(digest_value(args.execution_review_sha256), "Exact final independent review pin required")
    data = load_preflight(args)
    output = data["output"]
    need(not output.exists() and not output.is_symlink(), "Fresh final output required")
    output.mkdir()
    state = {"phase": "WRITE_STARTED_RECORD", "metadata_guard_copy_invocations": 0}
    try:
        write_new(output, "started.json", serialize({
            "schema": "p196-strengthened-runtime-assembly-started-v1",
            "status": "FIRST_METADATA_ASSEMBLY_STARTED",
            "plan_sha256": FINAL_PLAN_SHA256, "runner_sha256": data["runner_sha256"],
            "no_automatic_retry": True, "metadata_guard_copy_invocations": 0,
            **ZERO_TARGET_COUNTS}))
        execute(data, state)
    except BaseException as error:
        failure = {"schema": "p196-strengthened-runtime-assembly-failure-v1",
                   "status": "INCOMPLETE_PRESERVED_REQUIRES_EXPLICIT_REVIEW",
                   **state, "error_class": type(error).__name__,
                   "no_automatic_retry": True, "partial_output_preserved": True,
                   "native_activation": False, **ZERO_TARGET_COUNTS}
        write_new(output, "failure.json", serialize(failure))
        raise AssemblyError("Metadata assembly incomplete; preserve this attempt without retry") from None

if __name__ == "__main__":
    main()
