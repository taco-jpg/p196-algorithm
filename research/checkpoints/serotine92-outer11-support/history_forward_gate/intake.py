#!/usr/bin/env python3
"""Excluded metadata-only intake. No Lean, Lake, checker, network or ref writes.

This stages seven already accepted dependency modules outside the checkout.
The two new proof modules remain frozen and unverified by this program.
Fetch the pinned commits before invocation; no missing object is substituted.
"""
import argparse
import hashlib
import io
import json
import pathlib
import re
import subprocess
import sys
import zipfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from lean_source import strip

LIB_EXTENSIONS = (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")
TUPLE_FIELDS = ("source_sha256", "object_sha256", "trace_sha256", "canonical_replay_key")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def safe_path(name):
    p = pathlib.PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and "\\" not in name
            and "\x00" not in name, "Unsafe archive or Git path: " + repr(name))
    return p


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          timeout=90).stdout


def pinned_bytes(pin):
    require(re.fullmatch(r"[0-9a-f]{40}", pin["commit"]), "Missing immutable commit")
    require(re.fullmatch(r"[0-9a-f]{40}", pin["git_blob_sha1"]), "Missing immutable blob")
    safe_path(pin["path"])
    require(git("rev-parse", pin["commit"] + ":" + pin["path"]).decode().strip()
            == pin["git_blob_sha1"], "Git path/blob mismatch: " + pin["path"])
    data = git("cat-file", "blob", pin["git_blob_sha1"])
    require(len(data) == pin["bytes"] and sha(data) == pin["sha256"],
            "Original byte binding mismatch: " + pin["path"])
    return data


def checked_zip(data, label):
    archive = zipfile.ZipFile(io.BytesIO(data))
    members = archive.infolist()
    require(len({m.filename for m in members}) == len(members),
            "Duplicate ZIP member in " + label)
    require(len(members) <= 10000, "Unexpected archive size: " + label)
    names = []
    for member in members:
        safe_path(member.filename)
        require(((member.external_attr >> 16) & 0o170000) != 0o120000,
                "Symlink ZIP member: " + member.filename)
        require(member.file_size <= 128 * 1024 * 1024,
                "Unexpected member size: " + member.filename)
        if not member.is_dir():
            names.append(member.filename)
    require(archive.testzip() is None, "ZIP CRC failure: " + label)
    return archive, names


def member_bytes(archives, relative):
    safe_path(relative)
    candidates = []
    for label, archive, names in archives:
        for name in names:
            if name == relative or name.endswith("/" + relative):
                candidates.append((label + "::" + name, archive.read(name)))
    require(candidates, "Missing original member: " + relative)
    require(all(data == candidates[0][1] for _, data in candidates),
            "Conflicting original copies: " + relative)
    return candidates[0][1], [locator for locator, _ in candidates]


def bind_receipts(manifest, receipts):
    binding = receipts["artifact-binding.json"]
    prior = receipts["original-dependency-bindings.json"]
    official = receipts["official-report.json"]
    complete = receipts["complete-acceptance.json"]
    recovery = receipts["c-original-receipt.json"]
    independent = receipts["c-independent-binding.json"]
    require(binding["status"] == "PASSED_EXACT_SOURCE_OBJECT_REPLAY_AND_IMPORTED_AUDIT",
            "Original binding is not accepted")
    require(prior["status"] == "passed" and prior["ledger_modified"] is False
            and not prior["unaccepted_modules"], "Original imports are not exactly bound")
    require(complete["status"] == "PASSED_WITH_ALL_ORIGINAL_DEPENDENCIES_EXACTLY_BOUND",
            "Original complete acceptance is missing")
    require(official["status"] == "passed" and not official["errors"]
            and official["source_commit"] == "8d37e71a344f085c09770bc018fa99dcd9c512d5"
            and official["toolchain"] == manifest["toolchain"], "Original official report mismatch")
    replay = official["phases"]["kernel_replay"]
    require(replay["status"] == "passed" and not replay["errors"]
            and replay["incomplete_count"] == 0 and replay["module_count"] == 23
            and replay["requested_replay_count"] == 1 and replay["accepted_unchanged_count"] == 22,
            "Original replay result mismatch")
    require(complete["audited_endpoints"] == 143 and complete["native_commands_by_binders"] == 0,
            "Original binding scope mismatch")
    require(recovery["status"] == "complete" and not recovery["failures"]
            and recovery["module_count"] == 38 and recovery["file_count"] == 76
            and recovery["native_proof_commands"] == 0 and recovery["ledger_modified"] is False,
            "C recovery is incomplete")
    require(independent["status"] == "passed" and independent["module_count"] == 38
            and independent["companion_count"] == 76 and independent["native_proof_commands"] == 0,
            "Independent C binding is incomplete")
    for module, expected in manifest["modules"].items():
        rc = recovery["records"][module]
        ib = independent["checked_modules"][module]
        for field in TUPLE_FIELDS:
            require(rc[field] == ib[field] == expected[field], module + ": " + field)
        require(rc["complete"] is True and rc["files"] == expected["c_companions"],
                "C companion binding differs: " + module)
        if module in binding["module_bindings"]:
            original = binding["module_bindings"][module]
            require(replay["accepted_module_keys"][module] == expected["canonical_replay_key"],
                    "Original registered replay key differs: " + module)
        else:
            original = prior["records"][module]
            require(original["accepted"] is True and original["matches_original_full_report"] is True,
                    "Original foundational replay evidence missing: " + module)
            require(prior["prior_full_report"] == manifest["original_prior_report"],
                    "Original foundational report pin differs")
        for field in TUPLE_FIELDS:
            require(original[field] == expected[field], "Original tuple differs: " + module)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True,
                        help="New staging directory outside the repository")
    args = parser.parse_args()
    out = pathlib.Path(args.output).resolve()
    require(out != ROOT and ROOT not in out.parents, "Intake output must be outside the checkout")
    require(not out.exists(), "Do not overwrite an existing staging directory")
    manifest_raw = (HERE / "dependencies.json").read_bytes()
    manifest = json.loads(manifest_raw)
    require(manifest["schema"] == 1 and len(manifest["modules"]) == 7,
            "Unexpected dependency scope")
    require(manifest["toolchain"] == "leanprover/lean4:v4.19.0", "Toolchain mismatch")
    require(git("rev-parse", "--show-toplevel").decode().strip() == str(ROOT),
            "Unexpected repository root")
    require((ROOT / "lean/lean-toolchain").read_text().strip() == manifest["toolchain"],
            "Checkout toolchain differs")
    receipt_bytes = {name: pinned_bytes(pin) for name, pin in manifest["receipts"].items()}
    receipts = {name: json.loads(data) for name, data in receipt_bytes.items()}
    bind_receipts(manifest, receipts)

    original = b"".join(pinned_bytes(part) for part in manifest["original_archive"]["parts"])
    require(len(original) == manifest["original_archive"]["reassembled_bytes"]
            and sha(original) == manifest["original_archive"]["reassembled_sha256"],
            "Complete original archive mismatch")
    outer, names = checked_zip(original, "original-ci-artifact.zip")
    archives = [("original-ci-artifact.zip", outer, names)]
    nested_name = manifest["original_archive"]["allowed_nested_archive_basename"]
    # The original accepted binder uses a suffix, including prefixed carrier names.
    # Every candidate still belongs to the same fully pinned original ZIP.
    nested = [n for n in names if n.endswith(nested_name)]
    for nested_path in nested:
        inner, inner_names = checked_zip(outer.read(nested_path), nested_path)
        archives.append((nested_path, inner, inner_names))
    out.mkdir(parents=True)
    (out / "archive-intake-locators.json").write_text(json.dumps({
        "status": "ARCHIVE_AUTHENTICATED_MODULE_INTAKE_PENDING",
        "original_archive_sha256": sha(original),
        "original_nested_carriers": nested,
        "module_source_locations": {
            module: [label + "::" + name
                     for label, _, member_names in archives for name in member_names
                     if name == expected["source_path"] or name.endswith("/" + expected["source_path"])]
            for module, expected in manifest["modules"].items()},
        "native_proof_commands": 0, "new_endpoint_acceptance": False
    }, indent=2, sort_keys=True) + "\n")
    cbytes = pinned_bytes(manifest["c_archive"])
    czip, cnames = checked_zip(cbytes, "existing-c-companions.zip")
    require(len(cnames) == 76, "C companion archive member count differs")
    carchives = [("existing-c-companions.zip", czip, cnames)]

    staged = {}
    origins = {}
    for module, expected in manifest["modules"].items():
        stem = module.replace(".", "/")
        source_name = expected["source_path"]
        source, origin = member_bytes(archives, source_name)
        require(sha(source) == expected["source_sha256"], "Source mismatch: " + module)
        source_blob = hashlib.sha1(("blob " + str(len(source)) + "\0").encode() + source).hexdigest()
        require(source_blob == expected["source_git_blob_sha1"], "Source Git blob mismatch: " + module)
        require((ROOT / source_name).read_bytes() == source,
                "Baseline must already contain the accepted source: " + module)
        imports = re.findall(r"(?m)^import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", strip(source.decode()))
        require(imports == expected["direct_imports"], "Source import closure changed: " + module)
        require(set(imports) <= set(manifest["modules"]) | {"Std"},
                "Unexpected import outside the seven-module closure: " + module)
        staged[source_name] = source
        origins[source_name] = origin
        for extension in LIB_EXTENSIONS:
            relative = "lean/.lake/build/lib/lean/" + stem + extension
            staged[relative], origins[relative] = member_bytes(archives, relative)
        for relative, record in expected["c_companions"].items():
            data, origin = member_bytes(carchives, relative)
            require(len(data) == record["bytes"] and sha(data) == record["sha256"],
                    "C companion differs: " + relative)
            staged[relative], origins[relative] = data, origin
        obj = staged["lean/.lake/build/lib/lean/" + stem + ".olean"]
        trace = staged["lean/.lake/build/lib/lean/" + stem + ".trace"]
        require(sha(obj) == expected["object_sha256"] and sha(trace) == expected["trace_sha256"],
                "Original object or trace differs: " + module)
        require(sha(manifest["toolchain"].encode() + obj + trace) == expected["canonical_replay_key"],
                "Original canonical replay key differs: " + module)
    require(len(staged) == 56, "Expected seven sources and forty-nine original products")

    # No checkout, source, build cache, ledger, registry, branch, or ref is changed.
    out.mkdir(parents=True, exist_ok=True)
    for name, data in staged.items():
        path = out / "products" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    for name, data in receipt_bytes.items():
        path = out / "original-receipts" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    receipt = {
        "status": "METADATA_ONLY_ORIGINAL_DEPENDENCY_BYTES_VERIFIED",
        "dependency_manifest_sha256": sha(manifest_raw),
        "modules": list(manifest["modules"]),
        "files": {name: {"bytes": len(data), "sha256": sha(data), "original_locations": origins[name]}
                  for name, data in sorted(staged.items())},
        "native_proof_commands": 0, "new_endpoint_acceptance": False,
        "new_mathematical_credit": 0, "old_proof_rebuilds": [], "old_proof_replays": [],
        "source_tree_modified": False, "ledger_modified": False,
        "new_gate_status": "BLOCKED_ON_ACCEPTED_ELEVEN_CARRIER",
        "p196": "UNRESOLVED",
    }
    (out / "intake.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": receipt["status"], "output": str(out),
                      "modules": 7, "staged_files": 56, "native_proof_commands": 0}))


if __name__ == "__main__":
    main()
