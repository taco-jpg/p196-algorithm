#!/usr/bin/env python3
"""Stage one exact free-center derived-input artifact plus original archive custody.
Data only: preserve the DERIVATION-bound receipts, all thirteen current input roles plus exact parent receipts,
and the exact separately retrieved original generation archive. No project calls.
"""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import re
import signal
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

def need(ok, message):
    if not ok:
        raise ValueError(message)

def pin_file(path):
    p = Path(path)
    before = p.stat()
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    size = 0
    with p.open("rb") as stream:
        while True:
            block = stream.read(1048576)
            if not block:
                break
            size += len(block)
            sha.update(block)
            git.update(block)
    after = p.stat()
    need(size == before.st_size and
         (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
         "file changed during exact readback")
    return {"git_blob": git.hexdigest(), "bytes": size, "sha256": sha.hexdigest()}

def equal_pin(actual, expected):
    return all(actual.get(key) == value for key, value in expected.items())

def save_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")
    with Path(path).open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return pin_file(path)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def api_request(opener, url, token):
    need(url.startswith("https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/"),
         "unexpected API destination")
    request = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "p196-n50-center12-head6-exact-artifact-intake",
    })
    try:
        return opener.open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code == 302:
            return error
        raise ValueError("GitHub artifact API failed with status " + str(error.code)) from None
    except Exception as error:
        raise ValueError("GitHub artifact API transport failed: " + type(error).__name__) from None

def bound_pin(value):
    return (isinstance(value, dict) and set(value) == {"git_blob", "bytes", "sha256"} and
            type(value["bytes"]) is int and value["bytes"] > 0 and
            isinstance(value["git_blob"], str) and
            re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]) is not None and
            isinstance(value["sha256"], str) and
            re.fullmatch(r"[0-9a-f]{64}", value["sha256"]) is not None)

def check_binding(control, cfg):
    need(control["schema"] == "p196.n50-free-center-head8.derived-input-staging-control.v1" and
         control["status"] == "QUALIFIED_EXACT_DERIVED_ARTIFACT_DATA_ONLY" and
         control["mode"] == "DATA_ONLY", "HELD: derived artifact control is unbound")
    need(control["attempt_id"] == cfg["attempt_id"] ==
         "n50-u0-three-lap-free-center-head8-cadical-original01" and
         cfg["maximum_solver_calls"] == 1, "wrong fresh native attempt")
    need(all(control[key] == 0 for key in
             ("encoder_calls", "solver_calls", "map_calls", "native_proof_calls")),
         "data staging must not grant project calls")
    fixed = cfg["fixed"]
    names = {
        "cnf": "instance.cnf", "preparation": "PREPARATION.json",
        "encoder": "encoder_center12_head6.js", "original_map": "original_compact_map.js",
        "encoder_base": "encoder_original.js", "encoder_inverse": "ENCODER_INVERSE.json",
        "ports": "PORTS.json", "renderer": "render_candidate.js",
        "input_readback": "INPUT_READBACK.json", "generation_result": "GENERATION_RESULT.json",
        "cnf_custody": "CNF_CUSTODY.json", "derivation": "DERIVATION.json",
        "parent_derivation": "PARENT_DERIVATION.json",
    }
    need(fixed["input_names"] == names and set(fixed["input_pins"]) == set(names) and
         all(bound_pin(p) for p in fixed["input_pins"].values()),
         "HELD: thirteen derived input roles are not completely bound")
    need((fixed["n"], fixed["u"], fixed["laps"]) == (50, 0, 3) and
         (fixed["variables"], fixed["clauses"], fixed["literals"]) ==
         (310572, 1066741, 2847243) and
         fixed["input_pins"]["cnf"]["bytes"] == 22554751 and
         fixed["center_filter"] is None and
         fixed["intermediate_distinct_required"] is False and
         fixed["selected_mass_filters"] == [] and
         fixed["positive_filters"] == [{"state_time":25,"coefficient_index":0,"value":8}],
         "fresh free-center scope differs")
    need(control["original_preparation_artifact"] == fixed["preparation_artifact"] and
         control["original_transport_pin"] == fixed["prerequisites"]["input_transport"] and
         control["original_view_pin"] == fixed["prerequisites"]["original_artifact_view"],
         "original archive/view/transport custody differs")
    receipt_pins = control["original_receipt_pins"]
    need(set(receipt_pins) == {"INPUT_TRANSPORT.json", "ARTIFACT_METADATA.json"} and
         all(bound_pin(p) for p in receipt_pins.values()),
         "HELD: original DERIVATION receipt identities are unbound")
    parent_receipt_pins = control["parent_receipt_pins"]
    need(set(parent_receipt_pins) == {"PARENT_INPUT_STAGING.json", "PARENT_ARTIFACT_METADATA.json"} and
         all(bound_pin(p) for p in parent_receipt_pins.values()) and
         control["parent_input_view_pin"] == fixed["prerequisites"]["input_data_view"] and
         control["parent_input_stager_pin"] == fixed["prerequisites"]["parent_input_stager"] and
         control["parent_derivation_artifact"] == fixed["parent_derivation"]["artifact"],
         "HELD: exact DERIVATION-bound parent receipt/source identities are unbound")
    binding = control["derived_artifact"]
    need(binding == cfg["derived_input_artifact"] and
         binding["status"] == "QUALIFIED_ORIGINAL_FREE_CENTER_HEAD8_INPUT_DERIVATION01_ARTIFACT" and
         binding["repository"] == "taco-jpg/p196-algorithm",
         "HELD: fresh derived artifact identity differs")
    need(type(binding["artifact_id"]) is int and binding["artifact_id"] > 0 and
         type(binding["run_id"]) is int and binding["run_id"] > 0 and
         isinstance(binding["head_sha"], str) and
         re.fullmatch(r"[0-9a-f]{40}", binding["head_sha"]) is not None and
         binding["artifact_name"] ==
             "root197-n50-free-center-head8-inputs-" + str(binding["run_id"]) + "-attempt-1",
         "HELD: derived artifact/run/head/name is unbound")
    archive = binding["archive_pin"]
    need(isinstance(archive, dict) and set(archive) == {"bytes", "sha256"} and
         type(archive["bytes"]) is int and
         0 < archive["bytes"] <= binding["maximum_archive_bytes"] <= 268435456 and
         isinstance(archive["sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", archive["sha256"]) is not None and
         0 < binding["maximum_extracted_bytes"] <= 268435456 and
         0 < binding["maximum_member_count"] <= 1024,
         "HELD: derived archive pin/bounds are unbound")
    wanted = {name: fixed["input_pins"][key] for key, name in names.items()}
    wanted.update(receipt_pins)
    wanted.update(parent_receipt_pins)
    members = binding["exact_members"]
    need(binding["member_match"] == "UNIQUE_EXACT_SUFFIX_COMMON_PREFIX" and
         isinstance(members, dict) and set(members) == set(wanted) and len(members) == 17,
         "derived artifact must select thirteen inputs plus two original and two parent receipts")
    suffixes = {name: "derived/" + name for name in names.values()}
    suffixes.update({name: "transport/" + name for name in receipt_pins})
    suffixes.update({name: "transport/" + name for name in parent_receipt_pins})
    for filename, expected in wanted.items():
        row = members[filename]
        member = row["member_suffix"]
        need(member == suffixes[filename], "selected member suffix differs")
        need(filename == Path(filename).name and filename not in ("", ".", "..") and
             row["pin"] == expected and bound_pin(expected) and
             isinstance(member, str) and bool(member),
             "HELD: exact selected derived member is unbound")
        path = PurePosixPath(member)
        need("\\" not in member and "\0" not in member and not path.is_absolute() and
             all(part not in ("", ".", "..") for part in path.parts) and
             path.as_posix() == member, "unsafe selected derived member")
    need(len({row["member_suffix"] for row in members.values()}) == 17,
         "duplicate selected derived artifact member")
    return binding

def resolve_exact_members(archive, binding):
    with zipfile.ZipFile(archive, "r") as packed:
        names = [row.filename for row in packed.infolist()]
    need(len(names) <= binding["maximum_member_count"] and len(names) == len(set(names)),
         "derived archive duplicate/member-count mismatch")
    resolved = {}
    common_prefix = None
    for filename, selected in binding["exact_members"].items():
        suffix = selected["member_suffix"]
        matches = [name for name in names if name == suffix or name.endswith("/" + suffix)]
        need(len(matches) == 1, "missing/ambiguous exact derived member suffix: " + filename)
        member = matches[0]
        prefix = member[:-len(suffix)]
        need(common_prefix is None or prefix == common_prefix,
             "selected derived members do not share one archive prefix")
        common_prefix = prefix
        resolved[filename] = {"member": member, "pin": selected["pin"]}
    need(len({row["member"] for row in resolved.values()}) == 17,
         "resolved selected members are not distinct")
    result = dict(binding)
    result["exact_members"] = resolved
    return result, common_prefix

def copy_exact(source, target, expected):
    source = Path(source)
    need(source.is_file() and not source.is_symlink(), "nonregular data-copy source")
    before = pin_file(source)
    need(equal_pin(before, expected), "data-copy source identity differs")
    with source.open("rb") as incoming, Path(target).open("xb") as outgoing:
        while True:
            block = incoming.read(1048576)
            if not block:
                break
            outgoing.write(block)
        outgoing.flush()
        os.fsync(outgoing.fileno())
    after = pin_file(target)
    need(after == before and pin_file(source) == before, "exact data-copy readback differs")
    Path(target).chmod(0o444)
    return after

def verify_and_stage(members, evidence, inputs, original_evidence, control, cfg):
    fixed = cfg["fixed"]
    original = fixed["preparation_artifact"]
    receipt_path = members / "INPUT_TRANSPORT.json"
    metadata_path = members / "ARTIFACT_METADATA.json"
    need(receipt_path.stat().st_size <= 2097152 and metadata_path.stat().st_size <= 2097152,
         "oversized original data-job envelope")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
    derived = json.loads((members / "DERIVATION.json").read_text(encoding="utf-8"))
    need(derived["schema"] == "p196.n50-free-center-head8.derivation.v1" and
         derived["status"] == "EXACT_ORIGINAL_PREFIX_PLUS_HEAD5" and
         derived["cnf_pin"] == fixed["input_pins"]["cnf"] and
         derived["preparation_pin"] == fixed["input_pins"]["preparation"] and
         derived["original_cnf_pin"] == fixed["original_input_pins"]["cnf"] and
         derived["original_prefix_cnf_pin"] == fixed["original_prefix_cnf_pin"] and
         derived["original_preparation_artifact"] == original and
         derived["retained_files"] ==
             {name: fixed["input_pins"][key] for key, name in fixed["input_names"].items()
              if key != "derivation"},
         "DERIVATION current/original file joins differ")
    need(derived["original_transport_receipt_pin"] == pin_file(receipt_path) ==
             control["original_receipt_pins"]["INPUT_TRANSPORT.json"] and
         derived["original_artifact_metadata_pin"] == pin_file(metadata_path) ==
             control["original_receipt_pins"]["ARTIFACT_METADATA.json"] and
         derived["adapter_pin"] == fixed["prerequisites"]["input_adapter"] and
         derived["input_descriptor_pin"] == control["parent_input_view_pin"] and
         derived["renderer_pin"] == fixed["input_pins"]["renderer"] and
         derived["source_metadata_modified"] is False,
         "DERIVATION-bound original envelope/source identity differs")
    need(derived["variables"] == fixed["variables"] and
         derived["clauses"] == fixed["clauses"] and
         derived["literals"] == fixed["literals"] and
         derived["clause_length_histogram"] == fixed["clause_length_histogram"] and
         derived["application_clauses"] == fixed["application_clauses"] and
         derived["head_binding"] == fixed["head_binding"] and
         derived["positive_filters"] == fixed["positive_filters"] and
         derived["center_filter"] is None and
         derived["intermediate_distinct_required"] is False and
         derived["all_state_count"] == 241 and derived["checkpoint_count"] == 4 and
         derived["original_flag_count"] == 240 and
         derived["signed_state_checkpoint_joins_verified"] is True and
         derived["whole_original_prefix_verified"] is True and
         derived["original_hard_return_verified"] is True and
         derived["original_hard_return_clause_count"] == 250 and
         derived["original_initial_clause_count"] == 76 and
         derived["removed_center_clause_count"] == 1690 and
         derived["added_variables"] == derived["added_nodes"] ==
             derived["encoder_calls"] == derived["solver_calls"] ==
             derived["native_proof_calls"] == derived["map_calls"] == 0,
         "DERIVATION scope/dimension/no-entry joins differ")
    parent_cfg = fixed["parent_derivation"]
    parent_path = members / "PARENT_DERIVATION.json"
    parent = json.loads(parent_path.read_text(encoding="utf-8"))
    parent_receipt_path = members / "PARENT_INPUT_STAGING.json"
    parent_metadata_path = members / "PARENT_ARTIFACT_METADATA.json"
    need(parent_receipt_path.stat().st_size <= 2097152 and parent_metadata_path.stat().st_size <= 2097152,
         "oversized preserved parent envelope")
    parent_receipt = json.loads(parent_receipt_path.read_text(encoding="utf-8"))
    parent_metadata = json.loads(parent_metadata_path.read_text(encoding="utf-8"))
    need(pin_file(parent_path) == parent_cfg["pin"] == fixed["input_pins"]["parent_derivation"] and
         parent["schema"] == "p196.n50-free-center-head6.derivation.v1" and
         parent["status"] == "EXACT_ORIGINAL_PREFIX_PLUS_HEAD5" and
         parent["cnf_pin"] == parent_cfg["input_pins"]["cnf"] and
         parent["preparation_pin"] == fixed["input_pins"]["preparation"] and
         parent["original_cnf_pin"] == fixed["original_input_pins"]["cnf"] and
         parent["original_prefix_cnf_pin"] == fixed["original_prefix_cnf_pin"] and
         parent["original_preparation_artifact"] == original and
         parent["head_binding"] == parent_cfg["head_binding"] and
         parent["positive_filters"] == parent_cfg["positive_filters"] and
         parent["application_clauses"] == parent_cfg["application_clauses"] and
         parent["renderer_pin"] == parent_cfg["renderer_pin"] and
         parent["adapter_pin"] == parent_cfg["adapter_pin"] and
         parent["input_descriptor_pin"] == parent_cfg["input_descriptor_pin"] and
         parent["retained_files"] ==
             {name: parent_cfg["input_pins"][key] for key, name in parent_cfg["input_names"].items()
              if key != "derivation"},
         "preserved whole head6 parent DERIVATION joins differ")
    need(derived["parent_derivation_pin"] == parent_cfg["pin"] and
         derived["parent_cnf_pin"] == parent_cfg["input_pins"]["cnf"] and
         derived["parent_preparation_artifact"] == parent_cfg["artifact"] and
         derived["parent_input_descriptor_pin"] == control["parent_input_view_pin"] and
         derived["original_input_descriptor_pin"] == parent_cfg["input_descriptor_pin"] and
         derived["parent_head_binding"] == parent_cfg["head_binding"] and
         derived["replaced_head_clause_count"] == 5 and
         derived["this_derivation_removed_center_clause_count"] == 0 and
         derived["original_transport_receipt_pin"] == parent["original_transport_receipt_pin"] and
         derived["original_artifact_metadata_pin"] == parent["original_artifact_metadata_pin"] and
         derived["parent_staging_receipt_pin"] == pin_file(parent_receipt_path) ==
             control["parent_receipt_pins"]["PARENT_INPUT_STAGING.json"] and
         derived["parent_artifact_metadata_pin"] == pin_file(parent_metadata_path) ==
             control["parent_receipt_pins"]["PARENT_ARTIFACT_METADATA.json"],
         "fresh DERIVATION parent/current receipt lineage differs")
    need(derived["independent_readback"] == {
             "status":"EXACT_ORIGINAL_PREFIX_PLUS_HEAD8_READBACK",
             "cnf_pin":fixed["input_pins"]["cnf"],
             "original_prefix_cnf_pin":fixed["original_prefix_cnf_pin"],
             "clauses":fixed["clauses"],"literals":fixed["literals"],
             "maximum_variable":fixed["variables"],
             "clause_length_histogram":fixed["clause_length_histogram"],
             "head_units":fixed["application_clauses"],
             "initial_clauses_verified":76,"hard_return_clauses_verified":250,"all_state_count":241},
         "fresh head8 full DIMACS readback metadata differs")
    parent_binding = parent_cfg["artifact"]
    need(parent_receipt["schema"] == "p196.n50-free-center-head8.parent-input-staging.v1" and
         parent_receipt["status"] == "VERIFIED_EXACT_HEAD6_PARENT_INPUTS" and
         parent_receipt["binding"] == parent_binding and
         parent_receipt["descriptor_pin"] == control["parent_input_view_pin"] and
         parent_receipt["transport_source_pin"] == control["parent_input_stager_pin"] and
         parent_receipt["metadata_pin"] == pin_file(parent_metadata_path) and
         equal_pin(parent_receipt["archive_pin"], parent_binding["archive_pin"]) and
         parent_receipt["staged_input_pins"] == parent_cfg["input_pins"] and
         parent_receipt["parent_derivation_pin"] == parent_cfg["pin"] and
         parent_receipt["parent_cnf_pin"] == parent_cfg["input_pins"]["cnf"] and
         parent_receipt["parent_archive_downloads"] == 1 and
         parent_receipt["original_archive_downloads"] == 0 and
         parent_receipt["original_PREPARATION_modified"] is False and
         parent_receipt["original_receipt_bytes_replaced"] is False and
         parent_receipt["data_transformations"] == 0 and
         parent_receipt["encoder_calls"] == parent_receipt["solver_calls"] ==
             parent_receipt["map_calls"] == parent_receipt["native_proof_calls"] == 0,
         "preserved parent transport envelope differs")
    need(parent_metadata["id"] == parent_binding["artifact_id"] and
         parent_metadata["name"] == parent_binding["artifact_name"] and parent_metadata["expired"] is False and
         parent_metadata["size_in_bytes"] == parent_binding["archive_pin"]["bytes"] and
         parent_metadata["digest"] == "sha256:" + parent_binding["archive_pin"]["sha256"] and
         parent_metadata["workflow_run"]["id"] == parent_binding["run_id"] and
         parent_metadata["workflow_run"]["head_sha"] == parent_binding["head_sha"],
         "preserved parent artifact metadata differs")
    original_manifest = {name: row["pin"] for name, row in original["exact_members"].items()}
    need(receipt["status"] == "VERIFIED_EXACT_PREPARATION_ARTIFACT" and
         receipt["binding"] == original and
         receipt["descriptor_pin"] == control["original_view_pin"] and
         receipt["transport_source_pin"] == control["original_transport_pin"] and
         receipt["metadata_pin"] == pin_file(metadata_path) and
         receipt["extracted_files"] == original_manifest and
         equal_pin(receipt["archive_pin"], original["archive_pin"]) and
         receipt["solver_calls"] == receipt["encoder_calls"] == 0,
         "original DERIVATION transport envelope differs")
    need(metadata["id"] == original["artifact_id"] and
         metadata["name"] == original["artifact_name"] and metadata["expired"] is False and
         metadata["size_in_bytes"] == original["archive_pin"]["bytes"] and
         metadata["digest"] == "sha256:" + original["archive_pin"]["sha256"] and
         metadata["workflow_run"]["id"] == original["run_id"] and
         metadata["workflow_run"]["head_sha"] == original["head_sha"],
         "original DERIVATION artifact metadata differs")
    retrieved_receipt_path = original_evidence / "INPUT_TRANSPORT.json"
    retrieved_metadata_path = original_evidence / "ARTIFACT_METADATA.json"
    need(retrieved_receipt_path.is_file() and not retrieved_receipt_path.is_symlink() and
         retrieved_metadata_path.is_file() and not retrieved_metadata_path.is_symlink() and
         retrieved_receipt_path.stat().st_size <= 2097152 and
         retrieved_metadata_path.stat().st_size <= 2097152,
         "invalid separate original archive retrieval envelope")
    retrieved = json.loads(retrieved_receipt_path.read_text(encoding="utf-8"))
    need(retrieved["status"] == "VERIFIED_EXACT_PREPARATION_ARTIFACT" and
         retrieved["binding"] == original and
         retrieved["descriptor_pin"] == control["original_view_pin"] and
         retrieved["transport_source_pin"] == control["original_transport_pin"] and
         retrieved["metadata_pin"] == pin_file(retrieved_metadata_path) and
         retrieved["extracted_files"] == original_manifest and
         equal_pin(retrieved["archive_pin"], original["archive_pin"]) and
         retrieved["solver_calls"] == retrieved["encoder_calls"] == 0,
         "separate original archive retrieval did not qualify")
    archive_pin = copy_exact(original_evidence / "input-artifact.zip",
                             evidence / "input-artifact.zip", original["archive_pin"])
    need(archive_pin == retrieved["archive_pin"], "separate original archive pin differs")
    staged = {}
    for role, filename in fixed["input_names"].items():
        staged[role] = copy_exact(members / filename, inputs / filename, fixed["input_pins"][role])
    selected_receipts = {}
    for filename, expected in control["original_receipt_pins"].items():
        selected_receipts[filename] = copy_exact(members / filename, evidence / filename, expected)
    parent_copies = {}
    for filename, expected in control["parent_receipt_pins"].items():
        parent_copies[filename] = copy_exact(members / filename, evidence / filename, expected)
    retrieval_copies = {}
    for source, target in ((retrieved_receipt_path, "ARCHIVE_RETRIEVAL_TRANSPORT.json"),
                           (retrieved_metadata_path, "ARCHIVE_RETRIEVAL_METADATA.json")):
        retrieval_copies[target] = copy_exact(source, evidence / target, pin_file(source))
    return {"staged_input_pins": staged, "original_bound_receipt_pins": selected_receipts,
            "parent_bound_receipt_pins": parent_copies,
            "parent_derivation_pin": fixed["input_pins"]["parent_derivation"],
            "original_archive_pin": archive_pin, "archive_retrieval_receipts": retrieval_copies,
            "derivation_pin": fixed["input_pins"]["derivation"],
            "original_receipt_bytes_replaced": False, "original_PREPARATION_modified": False,
            "data_transformations": 0}

def extract_exact(archive, binding, inputs):
    with zipfile.ZipFile(archive, "r") as packed:
        rows = packed.infolist()
        need(len(rows) <= binding["maximum_member_count"], "archive member count limit")
        names = [row.filename for row in rows]
        need(len(names) == len(set(names)), "duplicate ZIP member")
        need(sum(row.file_size for row in rows) <= binding["maximum_extracted_bytes"],
             "archive expanded-size limit")
        by_name = {}
        for row in rows:
            name = row.filename
            path = PurePosixPath(name)
            need("\\" not in name and "\0" not in name and not path.is_absolute() and
                 all(part not in ("", ".", "..") for part in path.parts) and
                 path.as_posix() == name.rstrip("/"), "unsafe ZIP member path")
            mode = row.external_attr >> 16
            kind = stat.S_IFMT(mode)
            need(kind in (0, stat.S_IFREG, stat.S_IFDIR) and not (row.flag_bits & 1),
                 "special/encrypted ZIP member")
            by_name[name] = row
        extracted = {}
        for filename, selected in binding["exact_members"].items():
            need(selected["member"] in by_name, "selected original member absent: " + filename)
            row = by_name[selected["member"]]
            need(not row.is_dir() and row.file_size == selected["pin"]["bytes"],
                 "selected member size/type differs")
            target = inputs / filename
            count = 0
            with packed.open(row, "r") as incoming, target.open("xb") as outgoing:
                while True:
                    block = incoming.read(1048576)
                    if not block:
                        break
                    count += len(block)
                    need(count <= selected["pin"]["bytes"], "selected member exceeds exact size")
                    outgoing.write(block)
                outgoing.flush()
                os.fsync(outgoing.fileno())
            need(count == selected["pin"]["bytes"], "short selected member")
            actual = pin_file(target)
            need(actual == selected["pin"], "selected original member identity differs: " + filename)
            target.chmod(0o444)
            extracted[filename] = actual
    return extracted

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--descriptor", required=True)
    parser.add_argument("--control", required=True)
    parser.add_argument("--original-archive-evidence", required=True)
    parser.add_argument("--evidence-dir", required=True)
    parser.add_argument("--inputs-dir", required=True)
    args = parser.parse_args()
    evidence, inputs = Path(args.evidence_dir).resolve(), Path(args.inputs_dir).resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    inputs.mkdir(parents=True, exist_ok=False)
    receipt = {"schema": "p196.n50-free-center-head8.derived-input-staging.v1",
               "status": "PRECHECK_NO_DOWNLOAD", "encoder_calls": 0, "solver_calls": 0,
               "map_calls": 0, "native_proof_calls": 0,
               "started_utc": datetime.now(timezone.utc).isoformat()}
    code = 2
    def interrupted(signum, _frame):
        raise InterruptedError("transport interrupted by signal " + str(signum))
    signal.signal(signal.SIGTERM, interrupted)
    try:
        descriptor = Path(args.descriptor).resolve()
        need(descriptor.stat().st_size <= 2097152, "oversized descriptor")
        cfg = json.loads(descriptor.read_text(encoding="utf-8"))
        control_path = Path(args.control).resolve()
        need(control_path.is_file() and not control_path.is_symlink() and
             control_path.stat().st_size <= 2097152, "invalid staging control")
        control = json.loads(control_path.read_text(encoding="utf-8"))
        own_pin = pin_file(Path(__file__).resolve())
        need(own_pin == control["source_pin"], "staging source identity differs")
        need(pin_file(descriptor) == control["descriptor_pin"], "staging descriptor identity differs")
        binding = check_binding(control, cfg)
        receipt["control_pin"] = pin_file(control_path)
        receipt["binding"] = binding
        receipt["descriptor_pin"] = pin_file(descriptor)
        receipt["transport_source_pin"] = own_pin
        token = os.environ.pop("GH_TOKEN", "")
        need(bool(token), "read-only GitHub artifact token absent")
        opener = urllib.request.build_opener(NoRedirect())
        api = "https://api.github.com/repos/" + binding["repository"] + "/actions/artifacts/" + str(binding["artifact_id"])
        with api_request(opener, api, token) as response:
            need(response.status == 200, "artifact metadata HTTP status")
            metadata_raw = response.read(2097153)
        need(len(metadata_raw) <= 2097152, "oversized artifact metadata")
        metadata = json.loads(metadata_raw)
        need(metadata["id"] == binding["artifact_id"] and
             metadata["name"] == binding["artifact_name"] and metadata["expired"] is False and
             metadata["size_in_bytes"] == binding["archive_pin"]["bytes"] and
             metadata["digest"] == "sha256:" + binding["archive_pin"]["sha256"] and
             metadata["workflow_run"]["id"] == binding["run_id"] and
             metadata["workflow_run"]["head_sha"] == binding["head_sha"],
             "original artifact API identity differs")
        with (evidence / "DERIVED_ARTIFACT_METADATA.json").open("xb") as stream:
            stream.write(metadata_raw)
            stream.flush()
            os.fsync(stream.fileno())
        receipt["metadata_pin"] = pin_file(evidence / "DERIVED_ARTIFACT_METADATA.json")
        with api_request(opener, api + "/zip", token) as response:
            need(response.status == 302, "archive API did not return original redirect")
            storage_url = response.headers.get("Location", "")
        token = ""
        url = urllib.parse.urlsplit(storage_url)
        need(url.scheme == "https" and url.hostname and not url.username and not url.password and
             not url.fragment, "invalid authenticated artifact redirect")
        archive = evidence / "derived-input-artifact.zip"
        request = urllib.request.Request(storage_url, headers={
            "User-Agent": "p196-n50-center12-head6-exact-artifact-intake"})
        try:
            response = opener.open(request, timeout=60)
        except Exception as error:
            raise ValueError("artifact storage transport failed: " + type(error).__name__) from None
        count = 0
        with response, archive.open("xb") as stream:
            need(response.status == 200, "artifact storage HTTP status")
            while True:
                try:
                    block = response.read(1048576)
                except Exception as error:
                    raise ValueError("artifact storage read failed: " + type(error).__name__) from None
                if not block:
                    break
                count += len(block)
                need(count <= binding["archive_pin"]["bytes"], "archive exceeds exact byte count")
                stream.write(block)
            stream.flush()
            os.fsync(stream.fileno())
        need(count == binding["archive_pin"]["bytes"], "short original archive download")
        archive_pin = pin_file(archive)
        need(equal_pin(archive_pin, binding["archive_pin"]), "original archive digest differs")
        archive.chmod(0o444)
        receipt["archive_pin"] = archive_pin
        members = evidence / "derived-members"
        members.mkdir(exist_ok=False)
        resolved_binding, common_prefix = resolve_exact_members(archive, binding)
        receipt["resolved_exact_members"] = resolved_binding["exact_members"]
        receipt["resolved_common_prefix"] = common_prefix
        receipt["extracted_files"] = extract_exact(archive, resolved_binding, members)
        joins = verify_and_stage(members, evidence, inputs,
                                 Path(args.original_archive_evidence).resolve(), control, cfg)
        receipt.update(joins)
        receipt.update(status="VERIFIED_EXACT_FREE_CENTER_DERIVED_INPUTS",
                       storage_request_authorization_header=False,
                       source_archive_retained=True, archive_path=str(archive),
                       token_removed_from_transport_environment=True)
        code = 0
    except BaseException as error:
        receipt.update(status="UNKNOWN_DERIVED_INPUT_STAGING_NO_SOLVER",
                       error_type=type(error).__name__, error=str(error))
    finally:
        receipt["ended_utc"] = datetime.now(timezone.utc).isoformat()
        try:
            pin = save_json(evidence / "DERIVED_INPUT_STAGING.json", receipt)
            print(json.dumps({"status": receipt["status"], "receipt": pin,
                              "encoder_calls": 0, "solver_calls": 0}), flush=True)
        except BaseException as error:
            print(json.dumps({"status": "UNKNOWN_TRANSPORT_EXPORT_FAILURE_NO_SOLVER",
                              "error_type": type(error).__name__}), flush=True)
            code = 2
    return code

if __name__ == "__main__":
    sys.exit(main())
