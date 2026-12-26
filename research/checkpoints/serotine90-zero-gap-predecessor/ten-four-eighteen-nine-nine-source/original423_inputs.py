#!/usr/bin/env python3
"""Read-only original423 inputs for inactive native9. No installation or ledger writes.

The exact original239 authentication adapter is not present in this checkpoint.
The future live caller must measure the compiler version and authenticate its
parent context separately; saved receipts cannot authorize restoration.
"""
import hashlib
import importlib.util
import io
from pathlib import Path
import stat
import sys
import zipfile

sys.dont_write_bytecode = True
CURRENT_INPUTS_BLOB = "150dbba686eeae1b66c3a72bb6a13bf9b17240f7"
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/ten-four-eighteen-nine-nine-source"
_PACKET = Path(__file__).resolve(strict=True).parent
AUTHORITY_FILES = {
    "originalVerification": {"path": PACKET + "/authority/originalVerification.json",
                             "git_blob": "554c37d20e95ddf5ac4635e2a66f38d3783f107e"},
    "originalDependencies": {"path": PACKET + "/authority/originalDependencies.json",
                             "git_blob": "45e87a634b92f2d17a4a8ea4b0fd9698c73fdd62"},
    "originalBinding": {"path": PACKET + "/authority/originalBinding.json",
                        "git_blob": "2626dbfa86536a7e23eea7cb4880f6da7f929676"},
    "originalTrace": {"path": PACKET + "/authority/originalTrace.json",
                      "git_blob": "162cc64def60f9d0af4c044734545b28bb230e4f"},
}
MAX_BUNDLE_UNCOMPRESSED = 64 * 1024 * 1024
MAX_BUNDLE_MEMBERS = 10000
LEDGER = "lean/.lake/kernel-replay-ok.json"


def _load_inputs():
    path = _PACKET / "native9_inputs.py"
    if path.is_symlink() or not path.is_file():
        raise RuntimeError("Current input reader is not a regular nonsymlink file")
    raw = path.read_bytes()
    calculated = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
    if calculated != CURRENT_INPUTS_BLOB:
        raise RuntimeError("Current native9 input reader changed")
    spec = importlib.util.spec_from_file_location("p196_inactive_native9_inputs", path)
    if spec is None or spec.loader is None:
        raise RuntimeError("Cannot load exact inactive input reader")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


c = _load_inputs()
t = c.t
SUPPLIER = t.ORIGINAL423
FOUNDATION = t.REQUIRED_FOUNDATION_MATCH


def _source_bound_key(olean, trace, toolchain):
    """The existing canonical replay-key formula over immutable exact bytes."""
    h = hashlib.sha256(toolchain.encode())
    h.update(olean)
    h.update(trace)
    return h.hexdigest()


def read_original_authorities(root):
    rows = {}
    pins = {}
    for kind, descriptor in AUTHORITY_FILES.items():
        raw = c.regular_bytes(root, descriptor["path"])
        pins[kind] = c.check_record(raw, descriptor, "Original423 authority " + kind)
        rows[kind] = c.parse_json(raw, "Original423 authority " + kind)
    report = rows["originalVerification"]
    deps = rows["originalDependencies"]
    binding = rows["originalBinding"]
    trace = rows["originalTrace"]
    source = SUPPLIER["source"]
    authority = SUPPLIER["historical_authority"]
    module = SUPPLIER["module"]
    c.require(report["status"] == "passed" and report["errors"] == [],
              "Original423 report was not a complete pass")
    c.require(report["source_commit"] == authority["original_source"]
              and report["source_modules_sha256"][module] == source["sha256"],
              "Original423 source/report binding differs")
    c.require(report["toolchain"] == FOUNDATION["expected_toolchain"]
              and report["compiler_version"] == FOUNDATION["expected_compiler_version"],
              "Original423 compiler/toolchain differs")
    phases = report["phases"]
    c.require(all(phases[name]["status"] == "passed"
                  for name in ("rules", "build", "kernel_replay", "axioms")),
              "Original423 verification phase is incomplete")
    c.require(phases["kernel_replay"]["incomplete_count"] == 0
              and phases["kernel_replay"]["errors"] == []
              and phases["kernel_replay"]["accepted_module_keys"][module]
                  == authority["original_accepted_module_key"],
              "Original423 SAME-object key was not accepted")
    c.require(deps["status"] == "passed" and deps["errors"] == []
              and deps["ledger_modified"] is False and deps["native_invocations"] == 0,
              "Original dependency record differs")
    c.require(deps["records"][module] == SUPPLIER["expected_original_dependency_record"]
              and deps["records"][FOUNDATION["module"]] == FOUNDATION["original_dependency_record"],
              "Original dependency products or accepted keys differ")
    c.require(binding["run_id"] == authority["original_run"]
              and binding["job_id"] == authority["original_job"]
              and binding["source_commit"] == authority["original_source"]
              and binding["verification_report_sha256"] == pins["originalVerification"]["sha256"],
              "Original provider/report identity differs")
    messages = trace["log"]
    c.require(isinstance(messages, list)
              and all(row.get("level") != "error" for row in messages),
              "Original423 trace contains an error")
    expected_message = "'" + SUPPLIER["public_export"] + "' depends on axioms: [propext, Quot.sound]"
    c.require(sum(expected_message in row.get("message", "") for row in messages) == 1,
              "Original423 exact source axiom output is missing or repeated")
    c.require(report["endpoint_audits"].keys() == {"Incoming1000PredecessorControls"},
              "Unexpected original imported-audit scope")
    return rows, pins


def read_original_bundle(bundle_root, relative_name):
    expected = SUPPLIER["historical_authority"]["published_zip"]
    raw = c.regular_bytes(bundle_root, relative_name, max_bytes=expected["bytes"])
    zip_record = c.check_record(raw, expected, "Published original423 ZIP")
    wanted = {row["path"]: row for row in SUPPLIER["seven_original_products"]}
    c.require(len(wanted) == 7 and set(wanted) == set(c.build_paths(SUPPLIER["module"])),
              "Original423 seven-product inventory changed")
    selected = {}
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        all_info = archive.infolist()
        c.require(len(all_info) <= MAX_BUNDLE_MEMBERS, "Published bundle member bound exceeded")
        seen = set()
        total = 0
        for info in all_info:
            name = info.filename
            c.require(name not in seen, "Duplicate ZIP member: " + name)
            seen.add(name)
            c._relative(name[:-1] if info.is_dir() else name)
            c.require(info.flag_bits & 1 == 0 and info.compress_type in
                      (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                      "Encrypted or unsupported ZIP member")
            mode = (info.external_attr >> 16) & 0xffff
            c.require(not stat.S_ISLNK(mode), "Symlink ZIP member")
            total += info.file_size
            c.require(total <= MAX_BUNDLE_UNCOMPRESSED, "Published bundle inflated-byte bound exceeded")
        c.require(set(wanted) <= seen, "Published original423 product is missing")
        for name, expected_product in wanted.items():
            info = archive.getinfo(name)
            c.require(not info.is_dir() and info.file_size == expected_product["bytes"],
                      "Original423 product entry has wrong kind or size")
            data = archive.read(info)
            c.check_record(data, expected_product, name)
            selected[name] = data
    return raw, zip_record, selected


def validate_current_foundation(root, compiler_version_observation):
    """The caller supplies a live measured version, never a prior receipt's field."""
    c.require(compiler_version_observation == FOUNDATION["expected_compiler_version"],
              "Current measured compiler version differs")
    toolchain_raw = c.regular_bytes(root, "lean/lean-toolchain")
    c.require(c.git_blob(toolchain_raw) == FOUNDATION["expected_toolchain_file_git_blob"]
              and toolchain_raw.decode("utf-8").strip() == FOUNDATION["expected_toolchain"],
              "Current pinned toolchain file differs")
    source_raw = c.regular_bytes(root, c.source_path(FOUNDATION["module"]))
    c.require(c.git_blob(source_raw) == FOUNDATION["source_git_blob"]
              and hashlib.sha256(source_raw).hexdigest() == FOUNDATION["expected_source_sha256"],
              "Current Foundation source differs")
    products = {}
    fingerprints = {}
    for row in FOUNDATION["expected_products"]:
        data = c.regular_bytes(root, row["path"], max_bytes=64 * 1024 * 1024)
        fingerprints[row["path"]] = c.check_record(data, row, "Current Foundation " + row["suffix"])
        products[row["suffix"]] = data
    c.require(len(products) == 7, "Foundation comparison is not a full seven-product comparison")
    key = _source_bound_key(products[".olean"], products[".trace"], FOUNDATION["expected_toolchain"])
    c.require(key == FOUNDATION["expected_accepted_key"], "Current Foundation object/trace key differs")
    ledger_raw = c.regular_bytes(root, LEDGER)
    ledger = c.parse_json(ledger_raw, "Current preserved parent ledger")
    c.require(isinstance(ledger, dict), "Current ledger is not an object")
    present = FOUNDATION["module"] in ledger
    c.require(not present or ledger[FOUNDATION["module"]] == key,
              "Current genuine ledger conflicts with the accepted Foundation key")
    return {"source": c.record(source_raw), "toolchain": c.record(toolchain_raw),
            "compiler_version_observation": compiler_version_observation,
            "products": fingerprints, "accepted_key": key,
            "parent_ledger_contains_same_foundation_key": present,
            "ledger_raw": ledger_raw, "ledger": ledger}


def validate_original423_inputs(root, bundle_root, relative_zip, compiler_version_observation):
    """Return verified bytes and a read-only plan, without authorizing installation."""
    c.require_target_contract()
    authority_rows, authority_pins = read_original_authorities(root)
    foundation = validate_current_foundation(root, compiler_version_observation)
    source_raw = c.regular_bytes(root, SUPPLIER["source"]["canonical_path"])
    c.check_record(source_raw, SUPPLIER["source"], "Current exact original423 source")
    zip_raw, zip_pin, products = read_original_bundle(bundle_root, relative_zip)
    stem = "lean/.lake/build/lib/lean/" + SUPPLIER["module"].replace(".", "/")
    expected_key = SUPPLIER["historical_authority"]["original_accepted_module_key"]
    key = _source_bound_key(products[stem + ".olean"], products[stem + ".trace"],
                            FOUNDATION["expected_toolchain"])
    c.require(key == expected_key
              and key == authority_rows["originalDependencies"]["records"][SUPPLIER["module"]]["key"],
              "Original423 bytes do not yield the genuine accepted key")
    c.require(products[stem + ".trace"] == c.regular_bytes(
        root, AUTHORITY_FILES["originalTrace"]["path"]),
        "Original trace differs from the source-axiom authority")
    old_ledger = foundation["ledger"]
    present = SUPPLIER["module"] in old_ledger
    c.require(not present or old_ledger[SUPPLIER["module"]] == key,
              "Parent ledger conflicts with original423's genuine accepted key")
    destinations = {}
    root_path = Path(root).resolve(strict=True)
    for name, data in products.items():
        path = root_path.joinpath(*c._relative(name))
        c.require(not path.is_symlink(), "Supplier destination is a symlink")
        if path.exists():
            current = c.regular_bytes(root_path, name, max_bytes=64 * 1024 * 1024)
            c.require(current == data, "Existing supplier destination differs")
            destinations[name] = {"existing": True, "record": c.record(current)}
        else:
            destinations[name] = {"existing": False, "record": c.record(data)}
    c.require(c.regular_bytes(root, LEDGER) == foundation["ledger_raw"],
              "Parent ledger changed during read-only checking")
    return {
        "status": "READ_ONLY_INPUTS_VERIFIED_NO_INSTALLATION_OR_LEDGER_AUTHORIZATION",
        "source": c.record(source_raw), "published_zip": zip_pin,
        "original_authority_records": authority_pins,
        "current_foundation": {name: value for name, value in foundation.items()
                               if name not in ("ledger_raw", "ledger")},
        "original_accepted_key": key, "parent_ledger_contains_same_key": present,
        "parent_ledger_record": c.record(foundation["ledger_raw"]),
        "destinations": destinations, "product_bytes": products, "published_zip_bytes": zip_raw,
        "current_parent_authentication": None, "installation_authorized": False,
        "ledger_mutations": 0, "source_compilations": 0, "kernel_replays": 0
    }


if __name__ == "__main__":
    raise RuntimeError("Read-only library only; original239 runtime admission is unbound")
