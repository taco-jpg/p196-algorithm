#!/usr/bin/env python3
"""Inspect exactly six bounded JSON members of the already-held Fifth intake04 ZIP; no archive or input admission."""
from pathlib import PurePosixPath, Path
import base64, hashlib, io, json, os, resource, signal, stat, time
import urllib.request, urllib.error, urllib.parse, zipfile, zlib

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-fifth-after-sixth625-intake04-held-json-diagnostic01"
WORKFLOW = ".github/workflows/research-e8-fifth-after-sixth625-intake04-held-json-diagnostic01.yml"
ORIGINAL_RUN = 52379632528
ORIGINAL_JOB = 162016529694
ORIGINAL_HEAD = "db8e286ebb9034e56d25cfb0571cd47477229762"
EXPECTED = {
    18088394529: (444, "775f0e478d3242b2c4eaf488186932ffb6ec39a3c297bf1521dcf5779739d0f5", "original_upload_receipt"),
    18091001353: (420172595, "1113344ffa8872e275780d044abd3dc14621a1ceabb2d8d3377194a8523254ad", "original_output"),
}
PREFIX = "reports/research/EightFifthAfterSixth625Intake04/52379632528/held_json_diagnostic01"
PART = 4 * 1024**2
MAX_EXPANDED = 512 * 1024**2
MAX_MEMBER = 64 * 1024**2
PACKED_ARTIFACT = 18091001353
PACKED_MEMBER = "packed/intake_delta_content.zip"
PACK_RECEIPT_MEMBER = "packed/PACK_RECEIPT.json"
JOURNAL_MEMBER = "prefix_intake/storage_journal.jsonl"
PACKER_SHA = "8115334d41f2148bd22c8e7b61bc05b727839a74563b5d83980cf6b6d2419ace"
INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_fifth_after_sixth625_v1.py"
INTAKE_SHA = "7ec603f61cbe71ba2242de7486f138d79ecf78faa3c03f0f5e1bd2051947d359"
INTAKE_STATUS = "EXACT_FIFTH_ON_SIXTH626_FIXED_APPEND_RESTORED_NO_PROOF_EXECUTION"
INTAKE_PLAN_SHA = "7a06f0d84fe3ef7758f35739480be456921d1425c7498d9cfd90b26d6dc225ad"
BASE_ARCHIVE = {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
BASE_MANIFEST_SHA = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
SELECTED_PRIMARY_MEMBERS = frozenset((
    PACKED_MEMBER, PACK_RECEIPT_MEMBER,
    "prefix_intake/source_pins.json", "prefix_intake/intake_receipt.json",
    "prefix_intake/modules.json", "evidence/ACTUAL_INTAKE_BINDINGS.json",
    "evidence/SUCCESSOR_TRANSPORT_BINDINGS.json",
))
CONFIG_BINDING = {
    "path": "research/ci/e8_fifth_after_sixth625_intake04_held_json_diagnostic01_v1/CONFIG.json",
    "git_blob": "d030c75baaf0f7a7374b9fa6b9cf42b4a265690e",
    "sha256": "2c4fba39342e74fda5de3d2c698fea17a3a01c1c728a3672627e00cdf15cb067",
    "bytes": 8274
}
DIAGNOSTIC_SLUG = "e8-fifth-after-sixth625-intake04-held-json-diagnostic01"
SELECTED_JSON_NAMES = [
    "evidence/ACTUAL_INTAKE_BINDINGS.json",
    "evidence/SUCCESSOR_TRANSPORT_BINDINGS.json",
    "prefix_intake/intake_receipt.json",
    "prefix_intake/source_pins.json",
    "prefix_intake/modules.json",
    "packed/PACK_RECEIPT.json"
]
ALLOWED_GETS = set()
TOKEN = None
RECEIPT = None
STATE = {
    "status": "STARTED_HELD_JSON_DIAGNOSTIC",
    "original_run": 52379632528,
    "original_job": 162016529694,
    "original_head": "db8e286ebb9034e56d25cfb0571cd47477229762",
    "original_attempt": 1,
    "proof_calls": 0,
    "intake_calls": 0,
    "source_helper_calls": 0,
    "commit_writes": 0,
    "ref_writes": 0,
    "original_downloads": 0,
    "ownlog_requests": 0,
    "opaque_remote_GETs": 0,
    "LOCAL_GETs": 0,
    "uploads": [],
    "trees": [],
    "files": [],
    "metadata_only": True,
    "original_endpoints": "CONSUMED_FOREVER",
    "generic_archive_accepted": False,
    "nested_transport_payload_read": False,
    "nested_hash_verified": False,
    "storage_materialization_verified": False,
    "actual626": None,
    "semantic_admission_performed": False,
    "selected_payload_read_count": 0,
    "unselected_payload_read_count": 0
}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, hdrs, newurl):
        return None

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def save():
    if RECEIPT is not None:
        temp = RECEIPT.with_suffix(".tmp")
        temp.write_text(json.dumps(STATE, indent=2, sort_keys=True) + "\n")
        temp.replace(RECEIPT)

def stop(signum, frame):
    signal.setitimer(signal.ITIMER_REAL, 0)
    raise TimeoutError("bounded immutable artifact publication")

def request(path, method="GET", body=None, redirect=False):
    assert path.startswith("/") and not path.startswith("//")
    assert redirect is False
    if method == "POST":
        assert path in ("/git/blobs", "/git/trees")
    else:
        assert method == "GET" and body is None
        assert path in ALLOWED_GETS
    raw = None if body is None else json.dumps(body, separators=(",", ":")).encode()
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
        data=raw, method=method, headers={"Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json", "Content-Type": "application/json",
        "User-Agent": "e8-exact-foundation-artifact-publication",
        "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(req, timeout=45) as r:
            assert r.status in (200, 201)
            data = r.read(8 * 1024**2 + 1)
            assert len(data) <= 8 * 1024**2
            return json.loads(data)
    except urllib.error.HTTPError as err:
        STATE["failed_api_request"] = {"method": method, "path": path, "status": int(err.code)}
        save()
        raise RuntimeError("GitHub API returned status " + str(err.code)) from None

def upload_blob(data, label):
    expected = git_blob(data)
    record = {"label": label, "bytes": len(data), "sha256": sha(data),
              "expected_git_blob": expected, "status": "STARTED"}
    STATE["uploads"].append(record); save()
    response = request("/git/blobs", "POST",
        {"encoding": "base64", "content": base64.b64encode(data).decode("ascii")})
    assert response["sha"] == expected
    record.update(status="UPLOADED_EXACT", git_blob_sha=response["sha"]); save()
    return expected

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        assert key not in result, "duplicate JSON key"
        result[key] = value
    return result

def invalid_constant(value):
    raise ValueError("non-finite JSON constant is forbidden")

def strict_json(raw):
    value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                       parse_constant=invalid_constant)
    assert isinstance(value, dict)
    return value

def safe_relative(name):
    assert isinstance(name, str) and name and "\\" not in name and "\0" not in name
    assert not any(ord(c) < 32 for c in name)
    rel = PurePosixPath(name)
    assert not rel.is_absolute() and rel.parts
    assert "." not in rel.parts and ".." not in rel.parts
    assert rel.as_posix() == name.rstrip("/")
    return rel

def checked_local(root, binding):
    rel = safe_relative(binding["path"])
    assert not binding["path"].endswith("/")
    path = root
    for index, part in enumerate(rel.parts):
        path = path / part
        mode = path.lstat().st_mode
        assert not stat.S_ISLNK(mode)
        assert stat.S_ISREG(mode) if index == len(rel.parts) - 1 else stat.S_ISDIR(mode)
    size = binding["bytes"]
    assert type(size) is int and 0 < size <= PART
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(descriptor, "rb") as stream:
        before = os.fstat(stream.fileno())
        assert stat.S_ISREG(before.st_mode) and before.st_size == size
        data = stream.read(size + 1)
        assert len(data) == size and stream.read(1) == b""
        after = os.fstat(stream.fileno())
        assert (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) == (
            after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns)
    assert sha(data) == binding["sha256"]
    expected_git = binding.get("git_blob", binding.get("git_blob_sha"))
    assert git_blob(data) == expected_git
    return data

def load_inputs(root, config):
    raw = {name: checked_local(root, binding) for name, binding in config["inputs"].items()}
    docs = {name: strict_json(data) for name, data in raw.items()}
    guard = docs["consumed_guard"]
    assert guard["status"] == "BOTH_ORIGINALS_AND_BOTH_OWNLOGS_CONSUMED_FOREVER_NO_REPEAT"
    assert guard["producer"] == config["producer"]
    assert guard["collector"]["head"] == config["held_collector"]["head"]
    assert guard["collector"]["run"] == config["held_collector"]["run"]
    assert guard["collector"]["job"] == config["held_collector"]["job"]
    assert guard["saved_tree"] == config["held_collector"]["saved_tree"]
    assert guard["actual_native_or_map_admission"] is None
    failed = docs["failed_collector_receipt"]
    assert failed["status"] == config["held_collector"]["status"]
    assert failed["publisher_commit"] == config["held_collector"]["head"]
    assert failed["publisher_run"] == config["held_collector"]["run"]
    assert failed["publisher_source_sha256"] == config["baseline"]["publisher"]["sha256"]
    assert failed["original_head"] == config["producer"]["head"]
    assert failed["original_run"] == config["producer"]["run"]
    assert failed["original_job"] == config["producer"]["job"] and failed["original_attempt"] == 1
    assert failed["current_tree"] == guard["saved_tree"]
    assert failed["commit_writes"] == failed["ref_writes"] == failed["proof_calls"] == 0
    assert failed["intake_calls"] == failed["source_helper_calls"] == 0
    archived = [a for a in failed["artifacts"] if a["artifact_id"] == PACKED_ARTIFACT]
    assert len(archived) == 1
    assert archived[0]["status"] == "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"
    assert archived[0]["bytes"] == config["archive"]["bytes"]
    assert archived[0]["sha256"] == config["archive"]["sha256"]
    upload = failed["original_upload_receipt_binding"]["original_document"]
    assert upload["status"] == "ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS"
    assert all(upload[key] == "success" for key in
               ("RECONSTRUCT_OUTCOME", "RESTORE_OUTCOME", "INTAKE_OUTCOME", "PACK_OUTCOME", "ARCHIVE_OUTCOME"))
    assert upload["ACTUAL_ARTIFACT_ID"] == str(PACKED_ARTIFACT)
    assert upload["ACTUAL_ARTIFACT_DIGEST"] in (
        config["archive"]["sha256"], "sha256:" + config["archive"]["sha256"])
    assert upload["proof_actions"] == upload["runtime_downloads"] == 0
    assert upload["original_fifth_native_retried"] is False
    assert docs["parts"]["artifact_id"] == docs["directory"]["artifact_id"] == PACKED_ARTIFACT
    STATE["ordinary_inputs_verified"] = config["inputs"]
    STATE["consumed_guard"] = config["current_consumed_guard"]
    save()
    return raw, docs

def reconstruct_held_archive(root, out, config, manifest):
    archive = config["archive"]
    assert manifest["archive_bytes"] == archive["bytes"]
    assert manifest["archive_sha256"] == archive["sha256"]
    assert manifest["recompression"] is False
    pieces = manifest["parts"]
    assert len(pieces) == archive["parts"] == 101 and archive["part_bytes"] == PART
    destination = out / "held-original.zip"
    assert not destination.exists()
    digest = hashlib.sha256()
    offset = 0
    verified = []
    with destination.open("xb") as output:
        for index, piece in enumerate(pieces):
            expected_path = config["held_graft"]["path"] + "/original_archives/" + str(PACKED_ARTIFACT)
            expected_path += "/part-" + str(index).zfill(3) + ".bin"
            assert piece["path"] == expected_path and piece["offset"] == offset
            assert type(piece["bytes"]) is int
            assert piece["bytes"] == min(PART, archive["bytes"] - offset) > 0
            data = checked_local(root, piece)
            output.write(data)
            digest.update(data)
            offset += len(data)
            verified.append({key: piece[key] for key in ("path", "offset", "bytes", "sha256", "git_blob_sha")})
        output.flush()
        os.fsync(output.fileno())
    assert offset == archive["bytes"] == destination.stat().st_size
    assert digest.hexdigest() == archive["sha256"]
    STATE["held_archive_verification"] = {
        "artifact_id": PACKED_ARTIFACT, "bytes": offset, "sha256": digest.hexdigest(),
        "parts": verified, "new_original_downloads": 0, "recompression": False}
    save()
    return destination

def validate_directory(infos, config, frozen):
    rows = [{"name": i.filename, "bytes": i.file_size,
             "compressed_bytes": i.compress_size, "crc32": i.CRC,
             "directory": i.is_dir(), "original_zip_mode": oct(i.external_attr >> 16)} for i in infos]
    assert rows == frozen["members"]
    assert len(infos) == frozen["member_count"] == config["archive"]["member_count"] == 171
    assert len(infos) <= frozen["unchanged_member_count_cap"] == 10000
    names = set()
    for info in infos:
        safe_relative(info.filename)
        assert info.filename not in names
        names.add(info.filename)
        assert 0 <= info.file_size and 0 <= info.compress_size
        assert not info.flag_bits & 1
        kind = stat.S_IFMT(info.external_attr >> 16)
        assert kind in (0, stat.S_IFREG, stat.S_IFDIR)
        assert (kind != stat.S_IFREG) if info.is_dir() else (kind != stat.S_IFDIR)
    total = sum(i.file_size for i in infos)
    maximum = max(i.file_size for i in infos)
    assert total == frozen["expanded_bytes"] == config["archive"]["expanded_bytes"] == 604626651
    assert maximum == frozen["maximum_member_bytes"] == config["archive"]["maximum_member_bytes"] == 395451756
    assert frozen["size_guard_verdict"] == "FAIL"
    assert frozen["expanded_size_guard_passes"] is False
    assert frozen["regular_member_size_guard_passes"] is False
    assert frozen["unchanged_total_expanded_cap"] == MAX_EXPANDED == 536870912 < total
    assert frozen["unchanged_regular_member_cap"] == MAX_MEMBER == 67108864 < maximum
    STATE["complete_directory_equal"] = True
    STATE["member_path_mode_metadata_checked"] = True
    STATE["generic_archive_guard"] = {
        "status": "FAIL", "expanded_bytes": total, "expanded_cap": MAX_EXPANDED,
        "maximum_member_bytes": maximum, "ordinary_member_cap": MAX_MEMBER,
        "overridden": False, "generic_archive_accepted": False}
    save()

def read_six_jsons(z, infos, config):
    by_name = {info.filename: info for info in infos}
    selected = config["selected_members"]
    assert len(selected) == len({row["name"] for row in selected}) == 6
    assert {row["name"] for row in selected} == set(SELECTED_JSON_NAMES)
    raw = {}
    observations = []
    for row in selected:
        info = by_name[row["name"]]
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) == stat.S_IFREG
        assert oct(info.external_attr >> 16) == row["original_zip_mode"] == "0o100644"
        assert info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
        assert 0 < info.file_size == row["bytes"] <= config["selected_read_bounds"]["per_member_cap"] < MAX_MEMBER
        assert info.compress_size == row["compressed_bytes"] and info.CRC == row["crc32"]
        with z.open(info, "r") as stream:
            data = stream.read(row["bytes"] + 1)
            assert len(data) == row["bytes"] and stream.read(1) == b""
        assert zlib.crc32(data) & 0xffffffff == row["crc32"]
        raw[row["name"]] = data
        observations.append({"name": row["name"], "bytes": len(data),
            "compressed_bytes": info.compress_size, "crc32": info.CRC,
            "sha256": sha(data), "git_blob_sha": git_blob(data)})
    assert sum(len(data) for data in raw.values()) == config["selected_read_bounds"]["expanded_bytes"] == 1840406
    assert sum(row["compressed_bytes"] for row in selected) == config["selected_read_bounds"]["compressed_bytes"] == 184529
    STATE["selected_payload_reads"] = observations
    STATE["selected_payload_read_count"] = len(raw)
    STATE["unselected_payload_read_count"] = 0
    save()
    return raw

class SelectedJsonView:
    def __init__(self, raw):
        assert set(raw) == set(SELECTED_JSON_NAMES)
        self.__raw = {name: bytes(data) for name, data in raw.items()}
        self.read_names = []

    def read(self, info):
        name = info.filename
        assert name in SELECTED_JSON_NAMES
        self.read_names.append(name)
        return self.__raw[name]

def inspect_selected_transport(raw, infos):
    documents = {name: strict_json(data) for name, data in raw.items()}
    view = SelectedJsonView(raw)
    binding = inspect_packed_member(view, PACKED_ARTIFACT, infos)
    assert len(view.read_names) == 6 and set(view.read_names) == set(SELECTED_JSON_NAMES)
    observation = {
        "declared_input": binding["original_accepted_input_observed"],
        "verified_selected_metadata": binding["original_metadata_bindings"],
        "verified_pack_receipt": binding["pack_receipt"],
        "declared_unread_producer_files": {name: value for name, value in binding["producer_file_bindings"].items()
                                         if name != "PACK_RECEIPT.json"},
        "declared_nested_zip": {"name": binding["member"], "bytes": binding["bytes"],
                               "sha256": binding["sha256"], "content_hash_verified": False},
        "legacy_inspect_guards_executed_on_six_member_view": True,
        "nested_transport_payload_read": False, "inner_archive_expanded": False,
        "storage_materialization_verified": False, "actual626": None}
    return documents, observation

def diagnose_metadata(raw, documents, input_raw, inputs, config):
    profile = inputs["profile"]
    plan = inputs["append_plan"]
    parent = inputs["parent_map"]
    fifth = inputs["fifth_acceptance"]
    parent_root = inputs["parent_acceptance"]
    modules = documents["prefix_intake/modules.json"]
    intake = documents["prefix_intake/intake_receipt.json"]
    observed_plan = documents["prefix_intake/source_pins.json"]
    assert raw["prefix_intake/source_pins.json"] == input_raw["append_plan"]
    assert observed_plan == plan
    assert profile["parent"]["map"] == {key: config["inputs"]["parent_map"][key] for key in ("git_blob", "sha256", "bytes")}
    assert profile["parent"]["admission"] == {key: config["inputs"]["parent_acceptance"][key] for key in ("git_blob", "sha256", "bytes")}
    assert profile["fifth"]["admission"] == {key: config["inputs"]["fifth_acceptance"][key] for key in ("git_blob", "sha256", "bytes")}
    assert parent_root["status"] == "ACCEPTED_EXACT_ACTUAL625_INPUT_EXTENDING_ACTUAL_CARRY624_WITH_PREVIOUSLY_ACCEPTED_SIXTH03"
    assert parent_root["actual_input"]["pairs"] == profile["parent"]["pairs"] == 625
    assert parent_root["actual_input"]["map"] == profile["parent"]["map"]
    assert fifth["status"] == "ACCEPTED_STRICT_NATIVE_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT"
    module = config["metadata_comparison"]["new_module"]
    assert profile["module"] == fifth["module"] == module
    assert profile["fifth"]["source"] == fifth["source"]
    assert profile["fifth"]["object"] == fifth["object"]
    assert profile["fifth"]["public_types"] == fifth["public_types"]
    assert len(parent) == 625 and len(modules) == 626 and module not in parent
    assert set(modules) == set(parent) | {module}
    record_checks = []
    for name in sorted(parent):
        assert modules[name] == parent[name]
        record_checks.append({"module": name, "complete_record_equal": True})
    assert modules[module] == profile["fifth"]["expected_complete_record"]
    record = modules[module]
    assert record["source_sha256"] == fifth["source"]["sha256"]
    assert record["object_sha256"] == fifth["object"]["sha256"]
    assert record["endpoints"] == [value["name"] for value in fifth["public_types"]]
    assert intake["schema"] == "e8-fixed-fifth-on-sixth626-receipt-v1"
    assert intake["status"] == INTAKE_STATUS and intake["execution_mode"] == "metadata_only"
    assert intake["compilers_invoked"] == intake["checkers_invoked"] == intake["graph_queries_invoked"] == 0
    assert not any(key in intake for key in ("master", "chain_length", "completed_targets", "workflow_run"))
    assert intake["pairs"] == 626 and intake["reused_existing_pair_count"] == 625
    assert intake["accepted_target_count"] == 1 and intake["only_appended_module"] == module
    assert intake["source_plan_sha256"] == sha(raw["prefix_intake/source_pins.json"])
    assert intake["modules_sha256"] == sha(raw["prefix_intake/modules.json"])
    assert intake["base_forest_intake"] == plan["common_parent"]
    assert intake["composition_profile_sha256"] == config["inputs"]["profile"]["sha256"]
    assert intake["direct_input_validation_calls"] == len(plan["cohorts"]) + 1 == 2
    native = profile["original_native_input"]
    original_contract = {"pairs": 624, "source_plan_sha256": native["plan"]["sha256"],
                         "intake_receipt_sha256": native["receipt"]["sha256"],
                         "modules_sha256": native["map"]["sha256"]}
    assert intake["original_fifth_native_input"] == original_contract
    assert intake["unchanged_original_validator_sha256"] == "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8"
    assert intake["native_edge_above625"] is False
    assert intake["metadata_git_validation_performed"] is True
    assert intake["all_original_chains_preserved"] is True and intake["original_entries_unchanged"] is True
    assert intake["new_mathematical_results_in_this_intake"] == 0
    for name in ("source_pins.json", "modules.json"):
        data = raw["prefix_intake/" + name]
        assert intake["own_file_bindings"][name] == {"bytes": len(data), "sha256": sha(data)}
    return {
        "schema": "p196.e8.fifth-intake04-held-six-json-diagnostic.result.v1",
        "status": "HELD_SIX_JSON_METADATA_COMPARISON_PASS_NO_ADMISSION",
        "complete_parent_record_count": len(record_checks), "parent_records": record_checks,
        "exact_added_module": module, "complete_added_record_equal": True,
        "complete_record_provenance_preserved": True,
        "observed_input": documents["evidence/ACTUAL_INTAKE_BINDINGS.json"],
        "original_native_input": original_contract,
        "six_selected_file_bindings": STATE["selected_payload_reads"],
        "generic_archive_guard": STATE["generic_archive_guard"],
        "unread_materialization_receipt_claims_revalidated": False,
        "nested_transport_payload_read": False, "nested_hash_verified": False,
        "storage_materialization_verified": False, "full_recovered_validator_invoked": False,
        "actual626": None, "semantic_admission_performed": False, "new_mathematical_credit": 0}

def inspect_packed_member(z, aid, infos):
    if aid != PACKED_ARTIFACT:
        return None
    by_name = {info.filename: info for info in infos}
    assert len(by_name) == len(infos)
    receipt_info = by_name[PACK_RECEIPT_MEMBER]
    member = by_name[PACKED_MEMBER]
    for info in (receipt_info, member):
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
    assert 0 < receipt_info.file_size <= 64 * 1024
    raw = z.read(receipt_info)
    assert len(raw) == receipt_info.file_size
    receipt = json.loads(raw)
    assert receipt["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS"
    assert receipt["producer_sha256"] == PACKER_SHA
    assert receipt["delta_archive"] == "intake_delta_content.zip"
    assert receipt["original_source_unchanged"] is True
    assert receipt["original_receipts_rewritten"] is False
    assert receipt["base_archive_modified"] is False
    assert receipt["proof_or_intake_invocations"] == 0
    accepted = receipt["accepted_input"]
    assert type(accepted["pairs"]) is int and accepted["pairs"] == 626
    assert accepted["source_plan_sha256"] == INTAKE_PLAN_SHA
    for key in ("source_plan_sha256", "intake_receipt_sha256", "modules_sha256"):
        digest = accepted[key]
        assert isinstance(digest, str) and len(digest) == 64
        assert all(char in "0123456789abcdef" for char in digest)
    # Bind the observed pack contract to the exact original metadata members.
    # This preserves original transport custody only; the full admitted Sixth625
    # and distinct Fifth-on-Sixth625 successor admission still require independent semantic review.
    documents = {}
    metadata = []
    for name, key, cap in (
        ("source_pins.json", "source_plan_sha256", 1024**2),
        ("intake_receipt.json", "intake_receipt_sha256", 1024**2),
        ("modules.json", "modules_sha256", 8 * 1024**2),
    ):
        info = by_name["prefix_intake/" + name]
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
        assert 0 < info.file_size <= cap <= MAX_MEMBER
        content = z.read(info)
        assert len(content) == info.file_size and sha(content) == accepted[key]
        document = json.loads(content)
        assert isinstance(document, dict)
        documents[name] = document
        metadata.append({"member": info.filename, "bytes": len(content),
            "sha256": sha(content), "git_blob_sha": git_blob(content)})
    source_plan = documents["source_pins.json"]
    intake = documents["intake_receipt.json"]
    modules = documents["modules.json"]
    assert source_plan["intake_path"] == INTAKE_PATH
    assert source_plan["intake_sha256"] == INTAKE_SHA
    assert type(intake["pairs"]) is int and intake["pairs"] == len(modules) == 626
    assert intake["status"] == INTAKE_STATUS
    assert intake["source_plan_sha256"] == accepted["source_plan_sha256"]
    assert intake["modules_sha256"] == accepted["modules_sha256"]
    assert intake["compilers_invoked"] == intake["checkers_invoked"] == intake["graph_queries_invoked"] == 0
    # These small exact producer records bind the selected transport to the same intake.
    producer_documents = {}
    for member_name in ("evidence/ACTUAL_INTAKE_BINDINGS.json",
                        "evidence/SUCCESSOR_TRANSPORT_BINDINGS.json"):
        info = by_name[member_name]
        assert not info.is_dir() and not info.flag_bits & 1
        assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
        assert 0 < info.file_size <= 64 * 1024
        content = z.read(info)
        assert len(content) == info.file_size
        document = json.loads(content)
        assert isinstance(document, dict)
        producer_documents[member_name] = document
        metadata.append({"member": info.filename, "bytes": len(content),
            "sha256": sha(content), "git_blob_sha": git_blob(content)})
    assert producer_documents["evidence/ACTUAL_INTAKE_BINDINGS.json"] == accepted
    successor = producer_documents["evidence/SUCCESSOR_TRANSPORT_BINDINGS.json"]
    assert successor["status"] == "EXACT_SUCCESSOR_INTAKE_TRANSPORT_PASS"
    assert successor["actual_intake"] == accepted
    assert successor["base_archive"] == BASE_ARCHIVE
    assert successor["base_manifest_sha256"] == BASE_MANIFEST_SHA
    assert receipt["base_archive"] == dict(BASE_ARCHIVE, manifest_sha256=BASE_MANIFEST_SHA)
    assert successor["original_master_status"] == "passed"
    assert successor["compiler_invocations"] == successor["checker_invocations"] == successor["query_invocations"] == 0
    files = successor["files"]
    assert set(files) == {"PACK_STARTED.json", "INVENTORY.json", "MANIFEST.json",
                          "intake_delta_content.zip", "PACK_RECEIPT.json"}
    for filename, binding in files.items():
        assert set(binding) == {"bytes", "sha256"}
        assert type(binding["bytes"]) is int and binding["bytes"] > 0
        assert binding["bytes"] == by_name["packed/" + filename].file_size
        assert isinstance(binding["sha256"], str) and len(binding["sha256"]) == 64
        assert all(char in "0123456789abcdef" for char in binding["sha256"])
    assert files["PACK_RECEIPT.json"] == {"bytes": len(raw), "sha256": sha(raw)}
    assert files["intake_delta_content.zip"] == {
        "bytes": receipt["delta_archive_bytes"], "sha256": receipt["delta_archive_sha256"]}
    assert files["MANIFEST.json"] == {
        "bytes": receipt["delta_manifest_bytes"], "sha256": receipt["delta_manifest_sha256"]}
    assert files["INVENTORY.json"]["sha256"] == receipt["inventory_sha256"]
    size = receipt["delta_archive_bytes"]
    digest = receipt["delta_archive_sha256"]
    assert type(size) is int and 0 < size == member.file_size <= MAX_EXPANDED
    assert isinstance(digest, str) and len(digest) == 64
    assert all(char in "0123456789abcdef" for char in digest)
    return {"artifact_id": aid, "member": PACKED_MEMBER, "bytes": size,
        "sha256": digest, "compressed_bytes": member.compress_size,
        "original_zip_mode": oct(member.external_attr >> 16),
        "original_crc32": member.CRC,
        "pack_receipt": {"member": PACK_RECEIPT_MEMBER, "bytes": len(raw), "sha256": sha(raw)},
        "original_accepted_input_observed": accepted,
        "original_metadata_bindings": metadata,
        "producer_file_bindings": files,
        "standalone_manifest_and_inventory": "complete raw outer archive only; no individual content hash verification here",
        "restoration_authority": "packed ZIP internal MANIFEST.json and PACK_RECEIPT.json",
        "selected_primary_members": sorted(SELECTED_PRIMARY_MEMBERS),
        "original626_semantic_acceptance_claimed": False,
        "representation": "opaque_member_parts" if size > MAX_MEMBER else "original_member_file",
        "ordinary_member_cap": MAX_MEMBER, "unchanged_total_expanded_cap": MAX_EXPANDED,
        "inner_archive_expanded": False, "recompression": False,
        "acceptance_revalidation_performed": False}

def main():
    global TOKEN, RECEIPT
    if not __debug__: raise RuntimeError("Python optimization is forbidden")
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert os.environ["GITHUB_EVENT_NAME"] == "push"
    assert os.environ["GITHUB_JOB"] == "preserve"
    TOKEN = os.environ.pop("GH_TOKEN")
    assert TOKEN
    out = Path(os.environ["RUNNER_TEMP"]) / DIAGNOSTIC_SLUG
    assert not out.exists()
    out.mkdir(mode=0o700)
    RECEIPT = out / "PUBLICATION_RECEIPT.json"
    STATE["publisher_source_sha256"] = sha(Path(__file__).read_bytes())
    STATE["publisher_commit"] = os.environ["GITHUB_SHA"]
    STATE["publisher_run"] = int(os.environ["GITHUB_RUN_ID"])
    save()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
        signal.signal(s, stop)
    signal.setitimer(signal.ITIMER_REAL, 1200)
    started = time.monotonic()
    try:
        STATE["stage"] = "verify_fixed_metadata_inputs"; save()
        root = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
        config_raw = checked_local(root, CONFIG_BINDING)
        config = strict_json(config_raw)
        assert config["schema"] == "p196.e8.fifth-intake04-held-six-json-diagnostic.config.v1"
        assert (config["repository"], config["branch"], config["workflow"]) == (REPO, BRANCH, WORKFLOW)
        assert config["output_prefix"] == PREFIX
        assert config["resources"] == {"cpu_affinity_count": 1, "address_space_bytes": 1024**3,
            "cpu_seconds": 600, "internal_wall_seconds": 1200, "external_wall_seconds": 1260,
            "kill_after_seconds": 30, "job_minutes": 30}
        input_raw, inputs = load_inputs(root, config)
        ALLOWED_GETS.update(("/actions/runs/" + str(STATE["publisher_run"]),
                            "/git/commits/" + STATE["publisher_commit"]))
        current = request("/actions/runs/" + str(STATE["publisher_run"]))
        assert current["head_sha"] == STATE["publisher_commit"]
        assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW
        assert current["run_attempt"] == 1
        assert type(current["workflow_id"]) is int
        history_path = "/actions/workflows/" + str(current["workflow_id"]) + \
            "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100"
        ALLOWED_GETS.add(history_path)
        prior = request(history_path)
        assert prior["total_count"] == len(prior["workflow_runs"]) == 1
        assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]
        source = request("/git/commits/" + STATE["publisher_commit"])
        assert source["sha"] == STATE["publisher_commit"]
        assert [parent["sha"] for parent in source["parents"]] == [config["fixed_parent"]["commit"]]
        tree = source["tree"]["sha"]
        STATE["base_tree"] = tree
        STATE["current_tree"] = tree
        pending = []
        pending_bytes = 0
        blob_cache = {}
        seen_paths = set()
        def flush():
            nonlocal tree, pending, pending_bytes
            if not pending: return
            record = {"status": "STARTED", "base_tree": tree, "entries": len(pending)}
            STATE["trees"].append(record); save()
            result = request("/git/trees", "POST", {"base_tree": tree, "tree": pending})
            assert isinstance(result["sha"], str) and len(result["sha"]) == 40
            tree = result["sha"]; record.update(status="CREATED", tree=tree)
            pending = []; pending_bytes = 0; STATE["current_tree"] = tree; save()
        def add(path, data, origin):
            nonlocal pending_bytes
            assert path.startswith(PREFIX + "/") and path not in seen_paths
            seen_paths.add(path)
            h = sha(data); oid = git_blob(data)
            row = {"path": path, "bytes": len(data), "sha256": h, "git_blob_sha": oid, "origin": origin}
            entry = {"path": path, "mode": "100644", "type": "blob"}
            if origin.get("opaque_original_journal"):
                text = None
            else:
                try: text = data.decode("utf-8")
                except UnicodeDecodeError: text = None
            if origin.get("opaque_original_zip"): text = None
            if text is not None and len(data) <= 800000:
                entry["content"] = text; pending_bytes += len(data)
            else:
                if oid not in blob_cache:
                    blob_cache[oid] = upload_blob(data, path)
                entry["sha"] = blob_cache[oid]
            pending.append(entry); STATE["files"].append(row)
            if pending_bytes >= 1000000 or len(pending) >= 150: flush()
        STATE["stage"] = "reconstruct_exact_held_parts"; save()
        archive = reconstruct_held_archive(root, out, config, inputs["parts"])
        STATE["stage"] = "compare_complete_directory"; save()
        with zipfile.ZipFile(archive, "r") as z:
            infos = z.infolist()
            validate_directory(infos, config, inputs["directory"])
            STATE["stage"] = "read_only_six_bounded_json_members"; save()
            raw = read_six_jsons(z, infos, config)
        STATE["stage"] = "preserve_six_raw_json_members"; save()
        for name in SELECTED_JSON_NAMES:
            add(PREFIX + "/selected_json/" + name, raw[name],
                {"held_artifact_id": PACKED_ARTIFACT, "original_member": name,
                 "bounded_selected_json": True, "new_original_downloads": 0})
        flush()
        STATE["six_raw_json_publication_complete"] = True
        STATE["stage"] = "inspect_selected_transport_metadata"; save()
        documents, observation = inspect_selected_transport(raw, infos)
        add(PREFIX + "/TRANSPORT_METADATA_OBSERVATION.json",
            (json.dumps(observation, indent=2, sort_keys=True) + "\n").encode(),
            {"generated_selected_metadata_observation": True})
        flush()
        STATE["stage"] = "compare_all_625_parent_records_and_exact_fifth"; save()
        diagnostic = diagnose_metadata(raw, documents, input_raw, inputs, config)
        add(PREFIX + "/DIAGNOSTIC.json",
            (json.dumps(diagnostic, indent=2, sort_keys=True) + "\n").encode(),
            {"generated_bounded_metadata_diagnostic": True})
        flush()
        assert len(STATE["files"]) == 8
        STATE.update(status="HELD_SIX_JSON_PRESERVED_METADATA_DIAGNOSTIC_PASS_NO_ADMISSION",
            output_tree=tree, seconds=time.monotonic() - started,
            published_file_count=len(STATE["files"]), stage="complete",
            complete_parent_record_count=diagnostic["complete_parent_record_count"],
            complete_added_record_equal=diagnostic["complete_added_record_equal"],
            metadata_diagnostic=diagnostic["status"])
        signal.setitimer(signal.ITIMER_REAL, 0); save()
        print("BEGIN_E8_FIFTH_HELD_JSON_DIAGNOSTIC_RECEIPT")
        print(json.dumps(STATE, sort_keys=True))
        print("END_E8_FIFTH_HELD_JSON_DIAGNOSTIC_RECEIPT")
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        STATE.update(status="FAILED_HELD_JSON_DIAGNOSTIC_NO_ORIGINAL_RETRY",
                     error_type=type(error).__name__, error_message=str(error),
                     seconds=time.monotonic() - started)
        save()
        print("BEGIN_E8_FIFTH_HELD_JSON_DIAGNOSTIC_RECEIPT")
        print(json.dumps(STATE, sort_keys=True))
        print("END_E8_FIFTH_HELD_JSON_DIAGNOSTIC_RECEIPT")
        raise RuntimeError("Held-JSON diagnostic failed; preserved raw files and original guard remain authoritative") from None
    finally:
        TOKEN = None

if __name__ == "__main__":
    main()
