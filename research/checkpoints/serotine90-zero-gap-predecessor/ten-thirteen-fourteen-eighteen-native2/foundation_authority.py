#!/usr/bin/env python3
"""Read-only selected-Foundation authority from one complete original251 carrier.

Only seven accepted products and the genuine original239 ledger are admissible.
The historical92af report is read through its pinned original239 binding entry.
No historical controller, compiler, replay, installation or network call occurs here.
"""
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import stat
import sys

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
INPUTS_BLOB = "c0f5a9d2da44edd9870ff7ff6f27856c2d38fc46"
SPEC_BLOB = "ea398f4d04597ef5f7d9abfe214d4170cb9e4bfb"
_bootstrap = _PACKET / "native2_inputs.py"
assert _bootstrap.is_file() and not _bootstrap.is_symlink()
_bootstrap_raw = _bootstrap.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_bootstrap_raw)).encode() + b"\0" + _bootstrap_raw).hexdigest() == INPUTS_BLOB
_loader = importlib.util.spec_from_file_location("p196_native2_guarded_input", _bootstrap)
assert _loader is not None and _loader.loader is not None
c = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(c)
t = c.t
require = c.require
SPEC_RAW = c.regular_bytes(_PACKET, "foundation-parent-spec.json")
require(c.git_blob(SPEC_RAW) == SPEC_BLOB, "Exact selected-parent specification differs")
SPEC = c.parse_json(SPEC_RAW, "Pinned original251 selected-input specification")
MAX_RAW = 32 * 1024 * 1024
MAX_TOTAL = 64 * 1024 * 1024


def _identity_pin(pin, label, full=False):
    require(isinstance(pin, dict) and type(pin.get("bytes")) is int and pin["bytes"] >= 0
            and isinstance(pin.get("sha256"), str)
            and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]), label + ": unbound byte identity")
    if full:
        require(isinstance(pin.get("computed_git_blob"), str)
                and re.fullmatch(r"[0-9a-f]{40}", pin["computed_git_blob"]),
                label + ": unbound raw Git identity")
    return {"bytes": pin["bytes"], "sha256": pin["sha256"]}


def _check_known(raw, pin, label):
    require(isinstance(pin, dict), label + ": missing static pin")
    observed = c.record(raw)
    for key in ("bytes", "sha256", "computed_git_blob"):
        if pin.get(key) is not None:
            require(observed[key] == pin[key], label + ": wrong " + key)
    return observed


def require_bound_parent_spec():
    c.require_target_contract()
    p = SPEC["parent"]
    require(SPEC["schema"] == "p196-native2-foundation-original251-selected-input-v1"
            and SPEC["repository"] == "taco-jpg/p196-algorithm",
            "Selected authority schema/repository differs")
    for name in ("source_commit", "base_commit"):
        require(isinstance(p[name], str) and re.fullmatch(r"[0-9a-f]{40}", p[name]),
                "Original parent " + name + " remains unbound")
    for name in ("run_id", "job_id", "run_attempt"):
        require(type(p[name]) is int and p[name] > 0, "Original provider identity remains unbound")
    a = p["artifact"]
    require(type(a["id"]) is int and a["id"] > 0 and isinstance(a["name"], str)
            and a["name"] != "" and type(a["bytes"]) is int and a["bytes"] > 0
            and re.fullmatch(r"[0-9a-f]{64}", a["sha256"]), "Original archive identity unbound")
    require(a["api_url"] == "https://api.github.com/repos/" + SPEC["repository"]
            + "/actions/artifacts/" + str(a["id"])
            and a["archive_download_url"] == a["api_url"] + "/zip",
            "Original endpoint changed")
    _identity_pin(p["binding"], "Current carrier binding", full=True)
    require(p["expected_payloads"] == 22993 and p["expected_total_files"] == 22994
            and len(p["expected_missing"]) == len(set(p["expected_missing"])) == 518
            and p["custody_errors"] == []
            and p["original247_complete"] is p["original239_complete"] is True,
            "Exact observed failed251 inventory differs")
    require(SPEC["original239_prefix"] == "original/original247/original/original239/",
            "Nested239 route changed")
    require(SPEC["bounds"]["single_raw_member_bytes"] == MAX_RAW
            and SPEC["bounds"]["total_raw_member_bytes"] == MAX_TOTAL,
            "Selected-member resource cap changed")
    rows = SPEC["minimum_raw_members"]
    require(len(rows) == len({r["capsule_path"] for r in rows}) == 15
            and len({r["carrier_member"] for r in rows}) == 15,
            "Exactly15 distinct raw evidence members are required")
    for row in rows:
        c._relative(row["capsule_path"])
        c._relative(row["carrier_member"])
        if row["source_kind"] == "original239_retained_member":
            c._relative(row["original239_member"])
            require(row["carrier_member"] == SPEC["original239_prefix"] + row["original239_member"],
                    "Selected member escaped exact nested239 route")
        else:
            require(row["capsule_path"] == "authority/carrier-binding.json"
                    and row["carrier_member"] == "artifact-bindings.json"
                    and row["original239_member"] is None,
                    "An unrecognized current-parent member was selected")
    installed = {r["capsule_path"] for r in rows if r["install"]}
    require(installed == set(t.APPLICATION_RETAINED_PRODUCT_PATHS) | {t.LEDGER}
            and len(installed) == 8, "Selected installation scope differs")
    require(SPEC["scope"] == {
        "retained_modules": 1, "retained_products": 7, "installed_files_including_ledger": 8,
        "fresh_modules": 2, "new_builds": 2, "first_replays": 2, "full_endpoints": 6,
        "explicit_arguments": 51, "final_products": 21}, "Exact native2 scope differs")
    require(SPEC["current_native2"]["ready"] is False,
            "A data input specification cannot claim current acceptance")
    return p


def _binding_file_records(binding, label, expected_count):
    files = binding["files"]
    require(isinstance(files, dict) and len(files) == expected_count,
            label + ": inconsistent file inventory")
    for name, pin in files.items():
        c._relative(name)
        _identity_pin(pin, label + ": " + name)
    return files


def validate_bindings(outer_raw, original_raw):
    """Authenticate both whole raw binding documents, not their serialized summaries."""
    p = require_bound_parent_spec()
    _check_known(outer_raw, p["binding"], "Exact original251 raw binding")
    old = SPEC["original239"]
    _check_known(original_raw, old["binding"], "Exact original239 raw binding")
    outer = c.parse_json(outer_raw, "Original251 complete member binding")
    original = c.parse_json(original_raw, "Original239 complete member binding")
    outer_files = _binding_file_records(outer, "Original251", p["expected_payloads"])
    old_files = _binding_file_records(original, "Original239", old["payload_files"])
    require(outer["schema"] == p["binding_schema"]
            and outer["source_commit"] == p["source_commit"]
            and str(outer["run_id"]) == str(p["run_id"])
            and str(outer["run_attempt"]) == str(p["run_attempt"])
            and len(outer_files) == outer["copied_files"] == p["expected_payloads"]
            and outer["missing"] == p["expected_missing"] and outer["custody_errors"] == []
            and outer["original247_complete"] is True and outer["original239_complete"] is True
            and outer["preserved_original_view_prefixes"]["original239"] == SPEC["original239_prefix"],
            "Original251 provenance or complete nested239 route differs")
    require(original["source_commit"] == old["source_commit"]
            and str(original["run_id"]) == str(old["run_id"])
            and str(original["run_attempt"]) == str(old["run_attempt"])
            and len(old_files) == old["payload_files"] == 22642
            and original["missing"] == [] and original["custody_errors"] == [],
            "Original239 raw binding identity/inventory differs")
    require(_identity_pin(outer_files[SPEC["original239_prefix"] + "artifact-bindings.json"],
                          "Retained239 binding")
            == _identity_pin(old["binding"], "Frozen239 binding"),
            "Current carrier does not bind the exact original239 binding")
    for missing in p["expected_missing"]:
        c._relative(missing)
        require(missing not in outer_files, "A reported missing original251 file is present")
    return outer, original


def selected_expected_records(outer, original):
    """Resolve every selected member from both byte-pinned binding maps."""
    resolved = {}
    for row in SPEC["minimum_raw_members"]:
        name = row["capsule_path"]
        if name == "authority/carrier-binding.json":
            bound = SPEC["parent"]["binding"]
        elif name == "authority/original239-binding.json":
            bound = SPEC["original239"]["binding"]
            require(_identity_pin(outer["files"][row["carrier_member"]], name)
                    == _identity_pin(bound, name), "Retained old binding record differs")
        else:
            old_pin = original["files"][row["original239_member"]]
            carrier_pin = outer["files"][row["carrier_member"]]
            require(old_pin == carrier_pin,
                    "Original239/current-carrier member records differ: " + name)
            bound = old_pin
        pair = _identity_pin(bound, name)
        require(pair["bytes"] <= MAX_RAW, "Selected original member exceeds32MiB: " + name)
        for key in ("bytes", "sha256"):
            if row["expected"].get(key) is not None:
                require(pair[key] == row["expected"][key], "Static selected pin differs: " + name)
        resolved[name] = dict(bound)
    require(sum(pin["bytes"] for pin in resolved.values()) <= MAX_TOTAL,
            "Selected15 raw members exceed64MiB")
    require(set(resolved) == {r["capsule_path"] for r in SPEC["minimum_raw_members"]},
            "Selected evidence map is incomplete")
    return resolved


def _complete_report(report, label):
    require(report["schema"] == 1 and report["status"] == "passed" and report["errors"] == []
            and report["toolchain"] == t.TOOLCHAIN
            and report["compiler_version"] == t.COMPILER_VERSION
            and set(report["allowed_axioms"]) == set(t.AXIOMS),
            label + ": canonical completion/compiler identity differs")
    require(isinstance(report["source_commit"], str)
            and re.fullmatch(r"[0-9a-f]{40}", report["source_commit"]),
            label + ": original source commit is absent")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed", label + ": incomplete " + phase)
    require(report["phases"]["rules"]["errors"] == []
            and report["phases"]["axioms"]["errors"] == [], label + ": canonical errors")
    replay = report["phases"]["kernel_replay"]
    require(replay["errors"] == [] and replay["incomplete_count"] == 0
            and replay["module_count"] == len(replay["accepted_module_keys"])
            and replay["module_count"] == replay["requested_replay_count"] + replay["accepted_unchanged_count"],
            label + ": replay ledger scope is incomplete")
    for key in replay["accepted_module_keys"].values():
        require(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key),
                label + ": malformed accepted object key")
    for project in report["endpoint_audits"].values():
        require(isinstance(project["requested"], list)
                and set(project["requested"]) == set(project["observed_axioms"])
                and all(isinstance(xs, list) and set(xs) <= set(t.AXIOMS)
                        for xs in project["observed_axioms"].values()),
                label + ": incomplete endpoint axiom evidence")
    return replay


def authenticate_foundation(root, view):
    """Fresh read-only raw authority validation; no receipt authorizes restoration."""
    require_bound_parent_spec()
    root = Path(root).resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    expected_view = tmp / SPEC["runtime"]["view_name"]
    require(Path(view).absolute() == expected_view
            and expected_view.is_dir() and not expected_view.is_symlink(),
            "Selected evidence must be in the exact owned runtime view")
    actual = set()
    for path in expected_view.rglob("*"):
        require(not path.is_symlink(), "Symlink in selected evidence view")
        if path.is_file():
            actual.add(path.relative_to(expected_view).as_posix())
        else:
            require(path.is_dir(), "Special member in selected evidence view")
    wanted = {r["capsule_path"] for r in SPEC["minimum_raw_members"]}
    require(actual == wanted, "Selected raw evidence contains an extra or missing member")
    outer_raw = c.regular_bytes(expected_view, "authority/carrier-binding.json", MAX_RAW)
    old_raw = c.regular_bytes(expected_view, "authority/original239-binding.json", MAX_RAW)
    outer, old = validate_bindings(outer_raw, old_raw)
    resolved = selected_expected_records(outer, old)
    data = {}
    observed = {}
    for row in SPEC["minimum_raw_members"]:
        name = row["capsule_path"]
        raw = c.regular_bytes(expected_view, name, resolved[name]["bytes"])
        require(_identity_pin(c.record(raw), name) == _identity_pin(resolved[name], name),
                "Selected raw bytes differ from exact binding: " + name)
        observed[name] = _check_known(raw, row["expected"], name)
        data[name] = raw
    source_name = t.FOUNDATION_SOURCE["path"]
    require(data[source_name] == c.regular_bytes(root, source_name)
            and c.git_blob(data[source_name]) == t.FOUNDATION_SOURCE["git_blob"]
            and data["lean/lean-toolchain"] == c.regular_bytes(root, "lean/lean-toolchain")
            and data["lean/lean-toolchain"].decode("utf-8").strip() == t.TOOLCHAIN,
            "Current canonical Foundation source/toolchain must already equal original bytes")
    products = {name: data[name] for name in t.APPLICATION_RETAINED_PRODUCT_PATHS}
    require(len(products) == 7
            and sum(len(raw) for raw in products.values()) == 14676363,
            "Exact seven original products are incomplete")
    for pin in t.FOUNDATION_PRODUCTS:
        _check_known(products[pin["path"]], pin, pin["path"])
    stem = "lean/.lake/build/lib/lean/" + t.FOUNDATION.replace(".", "/")
    key = hashlib.sha256(t.TOOLCHAIN.encode("utf-8") + products[stem + ".olean"]
                         + products[stem + ".trace"]).hexdigest()
    require(key == t.FOUNDATION_KEY, "Exact original Foundation SAME-object key differs")
    foundation_report = c.parse_json(data["authority/foundation-original-verification.json"],
                                     "Original92af Foundation acceptance")
    accepted = _complete_report(foundation_report, "Original92af")
    require(accepted["accepted_module_keys"].get(t.FOUNDATION) == key
            and foundation_report["source_modules_sha256"].get(t.FOUNDATION)
                == t.FOUNDATION_SOURCE["sha256"],
            "Historical92af does not accept this exact Foundation source/object")
    context = c.parse_json(data["authority/original239-verification.json"], "Original239 context")
    context_replay = _complete_report(context, "Original239")
    require(context["source_commit"] == SPEC["original239"]["source_commit"]
            and context["base"] == SPEC["original239"]["base_commit"]
            and context_replay["module_count"] == context_replay["requested_replay_count"] == 18
            and context_replay["accepted_unchanged_count"] == 0
            and t.FOUNDATION not in context_replay["accepted_module_keys"]
            and context["source_modules_sha256"].get(t.FOUNDATION) == t.FOUNDATION_SOURCE["sha256"],
            "Original239 context differs or falsely promotes Foundation as a FIRST")
    full = c.parse_json(data["authority/original239-full-imported-audits.json"],
                        "Original239 full imported preservation")
    require(full["status"] == "ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"
            and full["source_commit"] == SPEC["original239"]["source_commit"]
            and full["full_example_count"] == 29
            and full["accepted_input_compilations"] == full["kernel_replay_invocations"] == 0,
            "Original239 imported receipt status/source differs")
    before = full["all441_product_fingerprints_before"]
    after = full["all441_product_fingerprints_after"]
    require(len(before) == len(after) == 441 and set(before) == set(after),
            "Original239 full imported snapshot inventory differs")
    preserved = {}
    for name, raw in products.items():
        require(before[name] == after[name], "Original239 Foundation stat epoch changed: " + name)
        pin = before[name]
        require(set(pin) == {"bytes", "sha256", "device", "inode", "size", "mtime_ns", "ctime_ns"}
                and all(type(pin[k]) is int for k in ("bytes", "device", "inode", "size", "mtime_ns", "ctime_ns"))
                and pin["size"] == len(raw) and _identity_pin(pin, name)
                    == _identity_pin(c.record(raw), name),
                "Original239 selected product record differs: " + name)
        preserved[name] = pin
    ledger_raw = data[t.LEDGER]
    _check_known(ledger_raw, t.ORIGINAL239_LEDGER, "Genuine original239 raw ledger")
    ledger = c.parse_json(ledger_raw, "Genuine original239 ledger")
    require(isinstance(ledger, dict)
            and all(isinstance(m, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", m)
                    and isinstance(k, str) and re.fullmatch(r"[0-9a-f]{64}", k)
                    for m, k in ledger.items())
            and t.FOUNDATION not in ledger
            and not set(t.APPLICATION_MODULES) & set(ledger),
            "Original ledger absence or complete entry integrity differs")
    require(full["ledger_before"] == full["ledger_after"]
            and _identity_pin(full["ledger_before"], "Original239 ledger preservation")
                == _identity_pin(c.record(ledger_raw), "Genuine raw ledger"),
            "Original239 imported receipt changed the genuine ledger")
    compact = {
        "scope": "ONE_SELECTED_ACCEPTED_FOUNDATION_ONLY",
        "parent": SPEC["parent"], "original239_source": SPEC["original239"]["source_commit"],
        "original239_prefix": SPEC["original239_prefix"],
        "raw_selected_records": observed, "source_member_map": {
            r["capsule_path"]: r["carrier_member"] for r in SPEC["minimum_raw_members"]},
        "foundation_report_source": foundation_report["source_commit"],
        "foundation_report_mode": foundation_report.get("mode"),
        "foundation_report_run_id": foundation_report.get("run_id"),
        "foundation_report_run_id_absence_is_not_filled": "run_id" not in foundation_report,
        "accepted_foundation_key": key, "foundation_absent_from_genuine_ledger": True,
        "original239_preserved_seven_fingerprints": preserved,
        "original239_whole63_readmission_claimed": False,
        "current251_native_success_required": False,
        "source_overwrites": 0, "accepted_compilations": 0, "accepted_replays": 0,
        "synthetic_ledger_entries": 0,
    }
    return {"products": products, "ledger_raw": ledger_raw, "ledger": ledger, "key": key,
            "records": observed, "compact_authority": compact, "resolved_member_records": resolved,
            "selected_data": data}


if __name__ == "__main__":
    raise RuntimeError("Read-only authority library; use the pinned native2 host")
