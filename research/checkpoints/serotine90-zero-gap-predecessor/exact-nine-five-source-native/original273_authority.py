#!/usr/bin/env python3
"""Authenticate failed original273 as transport for the unchanged complete267 authority.

No failed273 product is admitted. The original267 provider is never contacted.
"""
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import stat
import sys
import zipfile

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
INNER_AUTHORITY_BLOB = "8761b7459a2359a030798d0d3154e41edcfea74c"
CARRIER273_BLOB = "bfdf00ad6faa9e1b91588f997f631de448797e18"
_path = _PACKET / "original267_authority.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode() + b"\0" + _raw).hexdigest() == INNER_AUTHORITY_BLOB
_loader = importlib.util.spec_from_file_location("exact_nine_retained267_authority", _path)
assert _loader is not None and _loader.loader is not None
p267 = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(p267)
c, n, a, f, require = p267.c, p267.n, p267.a, p267.f, p267.require
SPEC, SPEC_RAW = p267.SPEC, p267.SPEC_RAW
regular_bytes, git_blob, record, parse_json = p267.regular_bytes, c.git_blob, c.record, c.parse_json
require_spec, runtime_paths = p267.require_spec, p267.runtime_paths
CARRIER273_RAW = c.regular_bytes(_PACKET, "original273-carrier-spec.json")
require(git_blob(CARRIER273_RAW) == CARRIER273_BLOB, "Exact original273 carrier spec changed")
CARRIER273 = parse_json(CARRIER273_RAW, "Bound original273 transport")
CHUNK = 1024 * 1024
_LIVE273 = object()


def require_current_carrier():
    retained = p267.require_spec()
    p = CARRIER273["parent"]
    require(CARRIER273["schema"] == "p196-exact-nine-original273-retained267-carrier-v1"
            and CARRIER273["repository"] == "taco-jpg/p196-algorithm"
            and p["source_commit"] == "ef611e2872c02e4f0a7676bc9c1a396a7e11adeb"
            and p["base_commit"] == "81e263b9eb97c6466420c17e96be8c9ab5c8a818"
            and p["run_id"] == 51982401479 and p["job_id"] == 160721664950
            and p["run_attempt"] == 1 and p["terminal_conclusion"] == "failure",
            "Exact failed273 transport identity differs")
    art = p["artifact"]
    require(art["id"] == 17925770736 and art["bytes"] == 2323165684
            and art["sha256"] == "8fa4b40cdc67a7ce0e6151d492cab932233dc42728c1166e0584730be2c21a5d"
            and art["api_url"] == "https://api.github.com/repos/" + CARRIER273["repository"]
                + "/actions/artifacts/" + str(art["id"])
            and art["archive_download_url"] == art["api_url"] + "/zip",
            "Sole current273 endpoint or complete archive identity differs")
    a.old_a._identity_pin(p["binding"], "Original273 exact binding", full=True)
    require(p["expected_payloads"] == 122 and p["expected_total_files"] == 123
            and len(p["expected_missing"]) == len(set(p["expected_missing"])) == 118
            and p["custody_errors"] == [] and p["expected_unverified_diagnostic_files"] == {},
            "Original273 complete inventory differs")
    donor = CARRIER273["retained267"]
    require(donor["member"] == "original/original267.zip" and donor["parent"] == retained
            and donor["historical_authority_spec_git_blob"] == p267.SPEC_BLOB
            and donor["exact_record"] == {
                "bytes": 2319119255,
                "computed_git_blob": "6c2e4c75849b74c38a080afc752817aaf770bf1d",
                "sha256": "b223f26d4f8bd881f06de58dc951aa29db336739b45a9849c6cc6505467fb9ad"},
            "Retained267 is not the unchanged original authority")
    failed = CARRIER273["historical_failed_fresh_scope"]
    require(failed == {"source_commit": p["source_commit"], "new_builds": 0,
                      "first_replays": 0, "full_audits": 0, "complete_fresh_sets": 0,
                      "reusable_fresh_products": [], "rejected_partial_products": []}
            and set(n.APPLICATION_FRESH_PRODUCT_PATHS) <= set(p["expected_missing"])
            and len(CARRIER273["historical_fixed_file_records"]) == 33,
            "Failed273 has no fresh proof output to admit")
    require(CARRIER273["scope"] == {
                "retained_modules": 10, "retained_products": 70, "genuine_ledger_bytes": 11217,
                "installed_files_including_ledger": 71, "actual_imported_accepted_modules": 8,
                "fresh_modules": 5, "new_builds": 5, "first_replays": 5,
                "full_endpoints": 5, "explicit_arguments": 53, "fresh_products": 35, "final_products": 105}
            and all(CARRIER273["limits"][name] == value for name, value in SPEC["limits"].items())
            and CARRIER273["limits"]["outer_small_members_total_bytes"] == 256 * 1024 * 1024
            and CARRIER273["custody"]["current_baseline_ledger"] == n.ORIGINAL267_LEDGER
            and CARRIER273["selected_repair"]["current_source"] == INNER_AUTHORITY_BLOB
            and CARRIER273["selected_repair"]["ledger_mutations"] == 0
            and CARRIER273["current_native5"] == {
                "source_commit": None, "base_commit": None, "run_id": None, "job_id": None,
                "run_attempt": None, "artifact": None, "receipt": None, "keys": None, "ready": False},
            "Current273 transport changed exact scope, guards or future authority")
    return p


def current_carrier_paths():
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    paths = {key: tmp / value for key, value in CARRIER273["runtime"].items()}
    require(set(paths) == {"zip_name", "view_name", "binding_name", "download_receipt"}
            and all(path.parent == tmp for path in paths.values())
            and len(set(paths.values())) == 4
            and not set(paths.values()) & set(p267.runtime_paths().values()),
            "Current273 and retained267 owned paths collide")
    return paths


def current_archive_identity(path, remaining=None):
    """Hash the complete owned current273 archive; no failed product becomes an input."""
    path = Path(path)
    pin = require_current_carrier()["artifact"]
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode)
            and before.st_size == pin["bytes"], "Complete original273 ZIP is absent")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    count = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "273 changed before hashing")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                if remaining is not None:
                    remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                count += len(block)
                require(count <= pin["bytes"], "273 exceeds its exact size")
                sha.update(block)
                git.update(block)
        require(count == pin["bytes"] and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before), "273 changed while hashing")
    finally:
        os.close(fd)
    require(sha.hexdigest() == pin["sha256"], "Complete original273 SHA256 differs")
    return {"bytes": count, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}



def validate_current_binding(raw):
    p = require_current_carrier()
    c.check_record(raw, p["binding"], "Exact original273 binding")
    b = parse_json(raw, "Complete failed273 member authority")
    files = a.old_a._binding_file_records(b, "Original273", 122)
    require(b["schema"] == p["binding_schema"] and b["source_commit"] == p["source_commit"]
            and str(b["run_id"]) == str(p["run_id"]) and str(b["run_attempt"]) == "1"
            and b["copied_files"] == len(files) == 122
            and b["missing"] == p["expected_missing"] and b["custody_errors"] == []
            and b["unverified_diagnostic_files"] == {} and b["unverified_diagnostic_count"] == 0
            and b["original267_complete_zip_retained"] is True
            and b["all_nested_originals_retained_inside_unchanged_zip"] is True
            and b["original267_artifact"] == SPEC["parent"]["artifact"]
            and b["retained_original263_record"] == SPEC["historical"]["retained_original263_record"]
            and b["retained_original263_member_in_outer"] == "original/original263.zip"
            and b["preserved_original_zip"] == "original/original267.zip"
            and b["selected_raw_views"] == ["selected-five-two/"]
            and b["selected_original239_prefix_in_251"] == SPEC["five_two"]["original239_prefix"]
            and b["old_original_provider_acquisitions"] == b["separate_capsule_acquisitions"] == 0
            and b["current_parent_acquisitions"] == 1
            and b["current_parent_acquisition_count_known"] is True
            and b["current_parent_acquisition_upper_bound"] == 1
            and b["retained_products"] == 70 and b["fresh_products"] == 35
            and b["final_products_if_native_succeeds"] == 105
            and b["genuine_baseline_ledger"] == n.ORIGINAL267_LEDGER
            and b["five_two_existing_key_must_be_authenticated"] == n.FIVE_TWO_KEY
            and b["synthetic_ledger_entries"] == 0
            and b["native_acceptance_claimed_by_collector"] is False
            and b["raw_json_reserialized"] is False,
            "Original273 complete custody or historical accounting differs")
    require(files["original/original267.zip"] == CARRIER273["retained267"]["exact_record"]
            and not set(p["expected_missing"]) & set(files)
            and not set(n.APPLICATION_FRESH_PRODUCT_PATHS) & set(files)
            and not set(n.APPLICATION_RETAINED_PRODUCT_PATHS) & set(files)
            and n.LEDGER not in files,
            "Failed273 cannot supply current product or ledger authority")
    return b


def validate_historical_observations(data):
    """Check pinned historical observations without rewriting their old acquisition epoch."""
    p, observations = CARRIER273["parent"], CARRIER273["historical_observations"]
    stem = n.APPLICATION_RUNTIME
    compiler_raw = data[stem + "-compiler-before-acquisition.json"]
    c.check_record(compiler_raw, observations["compiler"]["observation"], "Actual273 compiler")
    compiler = parse_json(compiler_raw, "Historical273 compiler observation")
    stdout_raw = data[stem + "-compiler-before-acquisition.stdout"]
    stderr_raw = data[stem + "-compiler-before-acquisition.stderr"]
    require(compiler["schema"] == "p196-exact-nine-compiler-observation-v1"
            and compiler["status"] == "EXACT_COMPILER_VERSION_PASSED"
            and compiler["source_commit"] == p["source_commit"]
            and compiler["phase"] == "before-acquisition"
            and compiler["command"] == ["lake", "env", "lean", "--version"]
            and compiler["timeout_seconds"] == 30 and compiler["returncode"] == 0
            and compiler["timed_out"] is False and compiler["stderr_used_for_version"] is False
            and compiler["expected_version"] == n.COMPILER_VERSION
            and compiler["stdout"] == {"path": stem + "-compiler-before-acquisition.stdout",
                                       "record": record(stdout_raw)}
            and compiler["stderr"] == {"path": stem + "-compiler-before-acquisition.stderr",
                                       "record": record(stderr_raw)}
            and compiler["acceptance_claimed"] is False
            and stdout_raw.decode("utf-8", errors="strict").strip() == n.COMPILER_VERSION,
            "Actual273 preacquisition compiler evidence differs")
    download_raw = data[SPEC["runtime"]["download_receipt"]]
    selection_raw = data[SPEC["runtime"]["selection_receipt"]]
    c.check_record(download_raw, observations["acquisition"]["receipt"], "Actual273 original267 intake")
    c.check_record(selection_raw, observations["acquisition"]["selection"], "Actual273 selected raw views")
    download = parse_json(download_raw, "Historical original267 acquisition performed by273")
    selection = parse_json(selection_raw, "Historical273 local raw views")
    require(download["schema"] == "p196-exact-nine-original267-download-v1"
            and selection["schema"] == "p196-exact-nine-original267-raw-selection-v1"
            and download["status"] == selection["status"] ==
                "COMPLETE267_AND_RETAINED263_257_255_251_239_VIEWS_AUTHENTICATED"
            and download["source_commit"] == selection["source_commit"] == p["source_commit"]
            and download["parent"] == selection["parent"] == SPEC["parent"]
            and download["archive"] == selection["outer267"]["archive"] ==
                CARRIER273["retained267"]["exact_record"]
            and download["selection"] == record(selection_raw)
            and all(download[name] == selection[name]
                    for name in ("outer267", "outer263", "outer257", "retained255"))
            and download["compiler_before_acquisition"] == {
                "receipt": record(compiler_raw), "stdout": record(stdout_raw),
                "stderr": record(stderr_raw), "returncode": 0, "timeout_seconds": 30}
            and download["archive_endpoint_request_count"] == download["archive_transfer_count"]
                == download["current_parent_acquisitions"] == selection["current_parent_acquisitions"] == 1
            and download["old_provider_acquisitions"] == selection["old_provider_acquisitions"]
                == download["fresh_provider_metadata_request_count"] == download["separate_capsule_acquisitions"]
                == selection["separate_capsule_acquisitions"] == download["accepted_input_compilations"]
                == selection["accepted_input_compilations"] == download["accepted_input_replays"]
                == selection["accepted_input_replays"] == download["ledger_entries_synthesized"]
                == selection["ledger_entries_synthesized"] == 0
            and download["acceptance_claimed"] is False and selection["acceptance_claimed"] is False
            and 0 <= download["elapsed_seconds"] <= 300,
            "Pinned historical273 observation or original267 acquisition changed")
    preparation = parse_json(data[stem + "-preparation.json"], "Actual273 failed restoration")
    require(preparation["schema"] == "p196-exact-nine-preparation-v1"
            and preparation["status"] == "FAILED_CLOSED_NO_NATIVE_ACCEPTANCE"
            and preparation["failed_at"] == "STARTED"
            and preparation["source_commit"] == p["source_commit"]
            and preparation["base_commit"] == p["base_commit"]
            and preparation["manifest"] == record(data[n.APPLICATION_PACKET + "/candidate-inputs.json"])
            and preparation["error"] == {"type": "RuntimeError",
                "message": "Original239 full preservation or genuine ledger identity differs"}
            and preparation["acceptance_claimed"] is False,
            "Actual273 diagnostic differs from the pre-native failure")
    return selection


def inspect_current_carrier(archive, remaining, materialize=False):
    """Authenticate all123 files; only the retained267 ZIP reaches old input admission."""
    paths, old_paths = current_carrier_paths(), p267.runtime_paths()
    archive = Path(archive)
    require(archive.absolute() == paths["zip_name"], "Original273 archive escaped its exact owned path")
    identity = current_archive_identity(archive, remaining)
    before = archive.lstat()
    fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
    data = {}
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "273 changed before ZIP read")
        with os.fdopen(fd, "rb", closefd=False) as stream, zipfile.ZipFile(stream, "r") as z:
            members = a.zip_members(z, 123, remaining)
            data["artifact-bindings.json"] = a.read_small_member(
                z, members, "artifact-bindings.json", CARRIER273["parent"]["binding"], remaining)
            binding = validate_current_binding(data["artifact-bindings.json"])
            require(set(members) == set(binding["files"]) | {"artifact-bindings.json"},
                    "Complete273 binding/member set differs")
            for name, pin in binding["files"].items():
                require(members[name].file_size == pin["bytes"], "273 member length differs: " + name)
            nested_name = "original/original267.zip"
            small = set(binding["files"]) - {nested_name}
            require(len(small) == 121
                    and sum(binding["files"][name]["bytes"] for name in small) <=
                        CARRIER273["limits"]["outer_small_members_total_bytes"],
                    "Complete273 small-member scope exceeds the fixed bound")
            for name in sorted(small):
                require(binding["files"][name]["bytes"] <=
                            CARRIER273["limits"]["individual_small_member_bytes"],
                        "Original273 member exceeds its explicit32MiB bound")
                data[name] = a.read_small_member(z, members, name, binding["files"][name], remaining)
            for name, pin in CARRIER273["historical_fixed_file_records"].items():
                c.check_record(data[name], pin, "Historical273 exact source: " + name)
            manifest_name = n.APPLICATION_PACKET + "/candidate-inputs.json"
            manifest = parse_json(data[manifest_name], "Original273 exact bound manifest")
            require(manifest == CARRIER273["historical_bound_manifest"]
                    and manifest["base_commit"] == CARRIER273["parent"]["base_commit"],
                    "Original273 bound source contract changed")
            manifest["base_commit"] = None
            require(manifest == CARRIER273["historical_null_manifest"],
                    "Original273 source contract differs from its frozen NULL template")
            historical_selection = validate_historical_observations(data)
            nested_pin = binding["files"][nested_name]
            if materialize:
                nested = a.extract_nested(z, members[nested_name],
                                          old_paths["zip_name"], nested_pin, remaining)
            else:
                nested = p267.archive_identity(old_paths["zip_name"], remaining)
                require(nested == nested_pin, "Live retained267 bytes differ")
                sha = hashlib.sha256()
                git = hashlib.sha1(b"blob " + str(nested["bytes"]).encode("ascii") + b"\0")
                size = 0
                with z.open(members[nested_name]) as raw_stream:
                    while True:
                        remaining()
                        block = raw_stream.read(CHUNK)
                        if not block:
                            break
                        size += len(block)
                        require(size <= nested["bytes"], "Nested267 length overflow")
                        sha.update(block)
                        git.update(block)
                require({"bytes": size, "sha256": sha.hexdigest(),
                         "computed_git_blob": git.hexdigest()} == nested,
                        "The actual nested267 member differs from its retained ZIP")
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(archive.lstat()) == c._stable(before), "273 changed during inspection")
    finally:
        os.close(fd)
    view = paths["view_name"]
    if materialize:
        require(not view.exists() and not view.is_symlink(), "Original273 raw view already exists")
        view.mkdir()
        for name, raw in data.items():
            remaining()
            f._owned_file_write(view, name, raw)
        f._owned_file_write(archive.parent, paths["binding_name"].name, data["artifact-bindings.json"])
    else:
        require(view.is_dir() and not view.is_symlink(), "Original273 raw view is absent")
        for name, raw in data.items():
            remaining()
            require(regular_bytes(view, name, len(raw)) == raw,
                    "Preserved original273 raw member differs: " + name)
        require(regular_bytes(archive.parent, paths["binding_name"].name) ==
                data["artifact-bindings.json"], "Saved original273 binding differs")
    actual = set()
    for path in view.rglob("*"):
        require(not path.is_symlink(), "Redirected original273 raw view")
        if path.is_file():
            actual.add(path.relative_to(view).as_posix())
        else:
            require(path.is_dir(), "Special original273 raw view member")
    require(actual == set(data) and len(data) == 122, "Original273 raw view has extras or omissions")
    return {"view": view, "historical_selection": historical_selection, "transport": {
        "archive": identity, "binding": record(data["artifact-bindings.json"]),
        "archive_payload_files": 122, "archive_total_files": 123, "raw_view_files": 122,
        "retained_original267_archive": nested, "retained_original267_member": "original/original267.zip",
        "all123_file_names_sizes_and_raw_identities_authenticated": True,
        "complete_outer_archive_retained": True,
        "historical_failed_fresh_complete_sets": 0, "historical_failed_fresh_products_admitted": 0,
        "historical_missing": list(CARRIER273["parent"]["expected_missing"]),
        "historical_fixed_sources_authenticated": 33,
        "historical_compiler_and_acquisition_records_preserved": True,
        "original267_provider_acquisitions": 0, "old_provider_acquisitions": 0}}


def prepare_raw_views(root, archive, remaining):
    """One273 acquisition; all older archives are local retained views without old receipts."""
    outer = inspect_current_carrier(archive, remaining, materialize=True)
    selection = p267.prepare_raw_views(root, p267.runtime_paths()["zip_name"], remaining)
    require(selection["outer267"]["archive"] == outer["transport"]["retained_original267_archive"],
            "Old267 view is detached from the actual273 nested member")
    selection["schema"] = "p196-exact-nine-original273-retained267-raw-selection-v1"
    selection["status"] = "COMPLETE273_AND_RETAINED267_263_257_255_251_239_VIEWS_AUTHENTICATED"
    selection["parent"] = CARRIER273["parent"]
    selection["retained267_parent"] = SPEC["parent"]
    selection["outer273"] = outer["transport"]
    selection["original273_acquisitions"] = 1
    selection["original267_provider_acquisitions"] = 0
    return selection


def authenticate_inputs(root, remaining):
    """Fresh complete273 transport plus the unchanged complete267/FiveTwoG authority."""
    outer = inspect_current_carrier(current_carrier_paths()["zip_name"], remaining, materialize=False)
    authority = p267.authenticate_inputs(root, remaining)
    p267.require_live_authority(authority)
    require(authority["outer267"]["archive"] == outer["transport"]["retained_original267_archive"],
            "Complete live267 authority is detached from its actual273 carrier")
    old_selection = outer["historical_selection"]
    require(all(old_selection[name] == authority[name]
                for name in ("outer267", "outer263", "outer257", "retained255"))
            and old_selection["foundation_raw_records"] == authority["foundation_records"]
            and old_selection["foundation_binding_derived_records"] == authority["foundation_resolved_records"]
            and old_selection["clock_raw_records"] == authority["clock_records"]
            and old_selection["five_two_raw_records"] == authority["five_two_records"],
            "Historical273 raw selection differs from current complete historical authentication")
    authority["_live273"] = _LIVE273
    authority["outer273"] = outer["transport"]
    authority["summary"]["physical_carrier273"] = outer["transport"]
    authority["summary"]["original273_acquisitions"] = 1
    authority["summary"]["original267_provider_acquisitions"] = 0
    return authority


def require_live_authority(authority):
    p267.require_live_authority(authority)
    require(authority.get("_live273") is _LIVE273
            and authority["outer273"]["retained_original267_archive"] == authority["outer267"]["archive"],
            "Only the complete current live273/267 authority may install")
    return authority


if __name__ == "__main__":
    raise RuntimeError("Read-only original273 bridge; use the pinned exact-nine host")
