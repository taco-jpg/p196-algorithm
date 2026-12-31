#!/usr/bin/env python3
"""Read one fixed diagnostic artifact once and preserve complete original bytes."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import resource
import re
import signal
import stat
import urllib.error
import urllib.parse
import urllib.request
import zipfile

ARTIFACT = 18353514321
RUN = 53026176308
HEAD = "8fa7f402fce222017ee81f864a615f4fb343e2df"
NAME = "p196-public-shared-evidence-53026176308-1-common00"
EXPECTED_BYTES = 1390219
EXPECTED_SHA256 = "3d3e3384e0f10b9c57ee48e37f727364d67e0185b0e454d646e672d431be01db"
API = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(ARTIFACT)
OUT = Path(os.environ["RUNNER_TEMP"]) / "p196-shared-common00-original-data-recovery"
OUT.mkdir(mode=0o700, exist_ok=False)

for kind, value in ((resource.RLIMIT_AS, 536870912), (resource.RLIMIT_CPU, 90),
                    (resource.RLIMIT_FSIZE, 4194304), (resource.RLIMIT_CORE, 0)):
    resource.setrlimit(kind, (value, value))
signal.alarm(120)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def emit(kind, value):
    print("P196_ORIGINAL_" + kind + " " + json.dumps(value, separators=(",", ":")), flush=True)

CHUNK_BYTES = 30720
SELECTED_MEMBER_LIMIT = 2097152
SELECTED_TOTAL_LIMIT = 4194304
# Export every regular diagnostic member under the same per-member and total bounds.
# Any bounded-out payload remains preserved in the complete original ZIP.

def emit_payload(role, raw):
    identity = pin(raw)
    parts = (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES
    emit("PAYLOAD_BEGIN", {"role": role, "identity": identity, "parts": parts,
                           "chunk_bytes": CHUNK_BYTES})
    for index in range(parts):
        offset = index * CHUNK_BYTES
        chunk = raw[offset:offset + CHUNK_BYTES]
        emit("PAYLOAD_PART", {"role": role, "index": index, "offset": offset,
                              "identity": pin(chunk),
                              "base64": base64.b64encode(chunk).decode()})
    emit("PAYLOAD_END", {"role": role, "identity": identity, "parts": parts})


TARGET = json.loads("{\"artifact_id\":18353514321,\"run_id\":53026176308,\"job_id\":164191116800,\"head\":\"8fa7f402fce222017ee81f864a615f4fb343e2df\",\"name\":\"p196-public-shared-evidence-53026176308-1-common00\",\"bytes\":1390219,\"sha256\":\"3d3e3384e0f10b9c57ee48e37f727364d67e0185b0e454d646e672d431be01db\",\"regular_members\":33,\"repository\":\"taco-jpg/p196-algorithm\",\"repository_id\":1417407400,\"execution\":{\"bytes\":3485,\"sha256\":\"6a1cdc6d49a9392c6df37e8ce5c86087f2360326ff54d67a5c78c4d498e2078f\",\"git_blob\":\"8931a902861902b21399bae3bd8b7ca86c2603b2\"},\"snapshot\":{\"commit\":\"012e41c729fff648f3c922a527fa4a77b5ccb566\",\"lean_tree\":\"c7d8536cafbeb601ecd2b040feb0df7685ab0e61\",\"tree\":\"62783e60f38403311622e8fba2c663379c1333db\"},\"controls\":{\"public_common.py\":{\"bytes\":19386,\"sha256\":\"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67\",\"git_blob\":\"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9\"},\"public_products.py\":{\"bytes\":12038,\"sha256\":\"72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a\",\"git_blob\":\"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e\"},\"public_report.py\":{\"bytes\":6718,\"sha256\":\"5807557e384cf7783830a2be629f6591e0720617cf8b3cc8efb1503060e10a96\",\"git_blob\":\"45b0a1654722ff8edaa3aa7e568f8402997fceaf\"},\"test_public_full.py\":{\"bytes\":13566,\"sha256\":\"f7a7ce1481a0b0a9c19d99eb936af246696b4d3a0f48fb2ac2e96387c9efc306\",\"git_blob\":\"fdb5b902e3651a1b1eb87575b1710eebd64424d4\"},\"public_full_verify.py\":{\"bytes\":44755,\"sha256\":\"7db3c0749e2e3aa8fd1a2a69d3729f271e49119df636c6a9af50a83686797279\",\"git_blob\":\"30db7dffca0453519f73a395ff29130db77a096c\"},\"public_native_call.py\":{\"bytes\":8752,\"sha256\":\"1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579\",\"git_blob\":\"c76f7d9f8a2179b2f32b7c829447b1892487c65a\"},\"public_input.json\":{\"bytes\":22243,\"sha256\":\"2bc08ee302fac6af86d03fa9e3990c92f5145d3bd89cfb5eea16af3aef121325\",\"git_blob\":\"c80de319706a186a8a6a5ad19f9de0521ef9a3bd\"},\"public_schedule.py\":{\"bytes\":19988,\"sha256\":\"68935d4317446116e077b6f34363079ed33e60f2ba604eb99c9377249aee48f6\",\"git_blob\":\"6a19215153583de096230e270489ca82c6d2795b\"},\"test_public_schedule.py\":{\"bytes\":22879,\"sha256\":\"3156a6d3657011d991d979456248097e9a5fc993d2f99a8fcead8c56056ac394\",\"git_blob\":\"7cae6f23e4ee8d5513b1a174d9c09a6c24497efd\"},\"public_shared_delivery.py\":{\"bytes\":3155,\"sha256\":\"35bce0cf8a6f728eb0824b12f2ba84663f12eff63178c86d74c59a092d6957ca\",\"git_blob\":\"a0b91f6d79659a54f6452b18f8e9b3f528143cd7\"}},\"manifest\":{\"bytes\":2100,\"sha256\":\"d8ba9c9f1bf4eb9f71608142fbef27a5e91be2a11be8250a0cbb79c1680230fb\",\"git_blob\":\"0cdb05034a51da8500aa6608a65fddeae0484632\"},\"old_methods\":[\"test01_complete_disjoint_dependency_closures\",\"test02_cycle_rejected\",\"test03_missing_dependency_rejected\",\"test04_boolean_weight_rejected\",\"test05_parent_path_rejected\",\"test06_protected_ledger_rejected\",\"test07_symlink_payload_rejected\",\"test08_missing_trace_rejected\",\"test09_complete_same_run_union_and_inverse\",\"test10_prior_run_rejected\",\"test11_missing_partition_rejected\",\"test12_corrupt_payload_rejected\",\"test13_duplicate_object_difference_rejected\",\"test14_closure_omission_rejected\",\"test15_inherited_replay_credit_rejected\",\"test16_changed_public_source_rejected\",\"test17_exact_literal_j1_effective_flags\",\"test18_literal_j2_substitution_rejected\",\"test19_complete_full_report_model\",\"test20_unchanged_replay_credit_refused\",\"test21_boolean_exit_zero_refused\",\"test22_missing_current_module_replay_refused\",\"test23_changed_same_object_refused\",\"test24_real_owned_process_complete_streams\",\"test25_partial_public_progress_preserved_but_refused\"],\"shared_methods\":[\"test01_common_set_is_closed_and_all_compilation_is_disjoint\",\"test02_cycle_refused\",\"test03_missing_supplier_refused\",\"test04_boolean_and_negative_weights_refused\",\"test05_noncanonical_module_refused\",\"test06_common_order_is_topological_and_every_prefix_closed\",\"test07_deterministic_plan_ignores_dictionary_insertion_order\",\"test08_zero_weights_and_empty_batches_still_cover_every_source\",\"test09_full_same_run_delta_union_is_exact_and_has_no_replay_credit\",\"test10_strict_prerequisite_prefix_is_restored_before_downstream\",\"test11_prior_run_product_refused\",\"test12_prior_attempt_product_refused\",\"test13_wrong_repository_head_or_workflow_refused\",\"test14_wrong_producer_job_refused\",\"test15_other_source_and_runtime_refused\",\"test16_different_schedule_refused\",\"test17_missing_or_additional_artifact_folder_refused\",\"test18_symlink_product_refused\",\"test19_wrong_complete_target_domain_refused\",\"test20_missing_trace_refused\",\"test21_tampered_product_byte_refused\",\"test22_wrong_predecessor_manifest_lineage_refused\",\"test23_changed_prerequisite_inventory_refused\",\"test24_wrong_or_float_current_source_pin_refused\",\"test25_missing_duplicate_or_wrong_compilation_call_refused\",\"test26_nonzero_boolean_replay_credit_and_false_exit_refused\",\"test27_partial_product_schema_is_never_admitted\",\"test28_changed_imported_prefix_cannot_be_emitted\",\"test29_unknown_control_or_ledger_is_not_a_compilation_product\",\"test30_artifact_provider_selection_is_exact_and_typed\",\"test31_duplicate_ids_and_wrong_artifact_name_refused\",\"test32_current_source_domain_recognizes_exact_regular_module\",\"test33_prior_or_unknown_module_is_refused_before_native_execution\",\"test34_symlink_source_substitution_refused\",\"test35_final_full_verifier_domain_cannot_recompile_current_modules\",\"test36_setup_version_and_nonmodule_audits_keep_their_original_routes\",\"test37_multiple_current_source_arguments_are_refused\",\"test38_partial_preservation_keeps_incomplete_bytes_without_acceptance\",\"test39_original_per_module_and_product_caps_remain_literal\",\"test40_invalid_stage_indices_and_missing_current_source_domain_refused\"],\"source_log\":{\"bytes\":39914,\"sha256\":\"943876aaae32aa459196ca593a0db7de55bf0126d487f46de1077e014e637884\",\"git_blob\":\"388f57add75b972cd581adae27bc2261f3ba67a3\"},\"Root_original_request_state\":\"ZIP0; Root owns the single prospective CI acquisition\",\"native_execution\":false,\"authority\":null}")
PREFIX = "p196-public-evidence/"
REQUIRED_SMALL = [PREFIX + n for n in (
    "execution.json", "driver-error.txt", "owned-cases.json", "shared-owned-cases.json",
    "controls-before.json", "calls.json", "calls.lock")]
def exact_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            if key in out:
                raise ValueError("duplicate original JSON key")
            out[key] = value
        return out
    def no_constant(_):
        raise ValueError("nonfinite original JSON")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=no_constant)

def want_member(name):
    if name in REQUIRED_SMALL or name == PREFIX + "source-rules.json":
        return True
    return bool(re.fullmatch(re.escape(PREFIX) + r"phases/[0-9]{3}-[a-z0-9-]+/(?:receipt\.json|stdout\.log|stderr\.log)", name))

def order_member(info):
    name = info.filename
    if name in REQUIRED_SMALL:
        return (0, REQUIRED_SMALL.index(name))
    if name.startswith(PREFIX + "phases/007-literal-source-rules/"):
        return (1, name)
    if want_member(name) and name != PREFIX + "source-rules.json":
        return (2, name)
    if name == PREFIX + "source-rules.json":
        return (3, name)
    return (4, name)

def display_body(name, raw):
    limit = 65536
    take = raw[:limit]
    emit("FAILURE_BODY", {"path": name, "whole": pin(raw), "displayed_bytes": len(take),
                         "complete_display": len(take) == len(raw),
                         "utf8": take.decode("utf-8", "replace"),
                         "qualification": "The exact whole body is preserved in PAYLOAD frames and the original ZIP; this human display is bounded."})

def diagnostic_scope(payloads, rows):
    by_path = {row["path"]: row for row in rows if not row["directory"]}
    if len(by_path) != TARGET["regular_members"]:
        raise ValueError("exact33 original regular members")
    for name in REQUIRED_SMALL:
        if name not in payloads:
            raise ValueError("required complete diagnostic absent: " + name)
    for name, raw in payloads.items():
        if pin(raw) != by_path[name]["identity"]:
            raise ValueError("whole selected diagnostic identity")
    for name in (PREFIX + "driver-error.txt", PREFIX + "phases/007-literal-source-rules/stdout.log",
                 PREFIX + "phases/007-literal-source-rules/stderr.log"):
        if name in payloads:
            display_body(name, payloads[name])
    raw = payloads[PREFIX + "execution.json"]
    if pin(raw) != TARGET["execution"]:
        raise ValueError("exact whole original execution")
    execution = exact_json(raw)
    if (execution.get("schema") != "p196.public-full.execution.v1"
            or execution.get("status") != "FAILED_OR_INCOMPLETE"
            or execution.get("mode") != "compile" or type(execution.get("partition")) is not int
            or execution["partition"] != 0 or execution.get("snapshot") != TARGET["snapshot"]):
        raise ValueError("exact original common00 failure")
    expected_provider = {"GITHUB_REPOSITORY": TARGET["repository"], "GITHUB_SHA": HEAD,
                         "GITHUB_RUN_ID": str(RUN), "GITHUB_RUN_ATTEMPT": "1",
                         "GITHUB_JOB": "common00", "GITHUB_EVENT_NAME": "push",
                         "GITHUB_REF": "refs/heads/organization/synthetic-migration-fixtures-01"}
    provider = execution.get("provider", {})
    if any(type(provider.get(key)) is not str or provider[key] != value for key, value in expected_provider.items()):
        raise ValueError("exact original provider and job")
    for key in ("private_restore", "protected_cache_selected", "Serotine_ownership_granted",
                "remote_ref_writes", "final_repository_acceptance"):
        if execution.get(key) is not False:
            raise ValueError("no original failure acceptance: " + key)
    if execution.get("Root_acceptance") is not None:
        raise ValueError("no original Root native acceptance")
    controls = exact_json(payloads[PREFIX + "controls-before.json"])
    if controls.get("files") != TARGET["controls"] or controls.get("manifest") != TARGET["manifest"]:
        raise ValueError("all exact original control bytes")
    cases = []
    for name, schema, count, methods in (
            ("owned-cases.json", "p196.public-full.owned-fixtures.v1", 25, TARGET["old_methods"]),
            ("shared-owned-cases.json", "p196.public-full.shared-owned-fixtures.v1", 40, TARGET["shared_methods"])):
        original_raw = payloads[PREFIX + name]
        body = exact_json(original_raw)
        if (body.get("schema") != schema or body.get("status") != "PASSED"
                or type(body.get("expected")) is not int or type(body.get("ran")) is not int
                or body["expected"] != count or body["ran"] != count
                or body.get("methods") != methods or body.get("failures") != []
                or body.get("errors") != [] or body.get("skipped") != []
                or body.get("native_execution") is not False or body.get("production_authority") is not None):
            raise ValueError("exact original owned case report: " + name)
        cases.append({"path": PREFIX + name, "identity": pin(original_raw), "ran": count, "status": "PASSED"})
    phases = execution.get("phases")
    if type(phases) is not list or len(phases) != 7:
        raise ValueError("exact two fixture plus four Git plus source-rule phases")
    expected_names = ["owned-cases", "shared-owned-cases", "git", "git", "git", "git", "literal-source-rules"]
    receipts = []
    for number, (phase, label) in enumerate(zip(phases, expected_names), 1):
        expected_path = "phases/%03d-%s/receipt.json" % (number, label)
        if (type(phase) is not dict or set(phase) != {"name", "receipt", "identity", "status"}
                or phase["name"] != label or phase["receipt"] != expected_path):
            raise ValueError("exact original phase path")
        path = PREFIX + expected_path
        if path not in payloads or pin(payloads[path]) != phase["identity"]:
            raise ValueError("complete original phase identity")
        body = exact_json(payloads[path])
        if body.get("schema") != "p196.public-full.command.v1" or body.get("status") != phase["status"]:
            raise ValueError("exact original command status")
        streams = body.get("streams", {})
        if set(streams) != {"stdout", "stderr"} or body.get("complete_streams") is not True:
            raise ValueError("complete original phase streams")
        for stream_name, stream in streams.items():
            member = path.rsplit("/", 1)[0] + "/" + stream_name + ".log"
            wanted = {key: stream.get(key) for key in ("bytes", "sha256", "git_blob")}
            if (stream.get("path") != stream_name + ".log" or type(wanted["bytes"]) is not int
                    or member not in payloads or pin(payloads[member]) != wanted):
                raise ValueError("whole original child stream join")
        if number <= 6 and (body.get("status") != "PASSED" or type(body.get("returncode")) is not int or body["returncode"] != 0):
            raise ValueError("complete earlier successful phase")
        if number == 7:
            argv = body.get("argv", [])
            if (len(argv) != 6 or argv[1] != "-B" or not argv[2].endswith("/tools/verify.py")
                    or argv[3:5] != ["--rules-only", "--report-json"] or not argv[5].endswith("/source-rules.json")):
                raise ValueError("literal original source-rule invocation")
        receipts.append({"name": label, "path": path, "identity": pin(payloads[path]),
                         "status": body.get("status"), "returncode": body.get("returncode"),
                         "cleanup": body.get("cleanup"), "complete_streams": True})
    counters = exact_json(payloads[PREFIX + "calls.json"])
    if any(type(counters.get(key)) is not int or counters[key] != 0 for key in ("count", "bytes", "reserved")):
        raise ValueError("original native calls were not zero")
    if payloads[PREFIX + "calls.lock"] != b"" or any(name.startswith(PREFIX + "calls/call-") for name in by_path):
        raise ValueError("no original native call receipt before setup")
    rules_name = PREFIX + "source-rules.json"
    source_rules = None
    if rules_name in payloads:
        rules = exact_json(payloads[rules_name])
        source_rules = {"identity": pin(payloads[rules_name]), "status": rules.get("status"),
                        "mode": rules.get("mode"), "errors": rules.get("errors")}
        encoded_display = json.dumps(source_rules, sort_keys=True).encode()
        display_body(rules_name + ":selected-status-errors", encoded_display)
    result = {"schema": "p196.public-full.shared-first-failure-diagnostic.v1",
              "original_execution": pin(raw), "original_status": execution["status"],
              "original_error": execution.get("error"), "original_cleanup": execution.get("final_cleanup"),
              "original_case_reports": cases, "original_cases": 65, "phases": receipts,
              "original_native_call_counters": counters, "source_rules": source_rules,
              "source_rules_present_in_archive": rules_name in by_path,
              "source_rules_wholly_exported": rules_name in payloads,
              "compiler_setup_executed": False, "recovery_native_execution": False,
              "native_acceptance": False, "ref_writes": 0, "original_failure_preserved": True}
    (OUT / "diagnostic.json").write_text(json.dumps(result, indent=2) + "\n")
    emit("DIAGNOSTIC", result)
    return result

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

opener = urllib.request.build_opener(NoRedirect)
headers = {"Authorization": "Bearer " + os.environ["P196_GITHUB_TOKEN"],
           "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
           "User-Agent": "p196-fixed-diagnostic-artifact-reader"}
state = {"schema": "p196.organization.shared-common00-original-data-recovery.v1", "status": "FAILED",
         "artifact_id": ARTIFACT, "run_id": RUN, "head_sha": HEAD,
         "metadata_requests": 0, "original_archive_requests": 0, "storage_requests": 0,
         "native_execution": False, "production_authority": None, "ref_writes": 0}
try:
    state["metadata_requests"] += 1
    with opener.open(urllib.request.Request(API, headers=headers), timeout=30) as response:
        metadata_raw = response.read(65537)
    if len(metadata_raw) > 65536:
        raise ValueError("metadata size bound")
    metadata = json.loads(metadata_raw)
    if not (metadata["id"] == ARTIFACT and metadata["name"] == NAME
            and metadata["size_in_bytes"] == EXPECTED_BYTES and metadata["expired"] is False
            and metadata["digest"] == "sha256:" + EXPECTED_SHA256
            and metadata["workflow_run"]["id"] == RUN
            and metadata["workflow_run"]["head_sha"] == HEAD
            and metadata["workflow_run"]["repository_id"] == 1417407400):
        raise ValueError("original artifact metadata mismatch")
    emit("METADATA", {"identity": pin(metadata_raw), "base64": base64.b64encode(metadata_raw).decode()})
    state["original_archive_requests"] += 1
    try:
        response = opener.open(urllib.request.Request(API + "/zip", headers=headers), timeout=30)
    except urllib.error.HTTPError as redirect:
        if redirect.code not in (301, 302, 303, 307, 308):
            raise
        location = redirect.headers.get("Location", "")
        target = urllib.parse.urlsplit(location)
        host = target.hostname or ""
        if (target.scheme != "https" or target.username or target.password or target.port not in (None, 443)
                or not (host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com")
                        or host.endswith(".actions.githubusercontent.com"))):
            raise ValueError("unexpected artifact storage host")
        state["storage_requests"] += 1
        response = opener.open(urllib.request.Request(location, headers={"User-Agent": headers["User-Agent"]}), timeout=30)
    with response:
        raw = response.read(EXPECTED_BYTES + 1)
    if len(raw) != EXPECTED_BYTES or hashlib.sha256(raw).hexdigest() != EXPECTED_SHA256:
        raise ValueError("complete original ZIP identity mismatch")
    (OUT / "original.zip").write_bytes(raw)
    emit_payload("original-zip", raw)
    rows = []
    total = 0
    selected_bytes = 0
    selected_payloads = []
    payloads = {}
    archive_only_selected = []
    seen = set()
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        if len(entries) > 128:
            raise ValueError("archive member count bound")
        for entry in sorted(entries, key=order_member):
            path = PurePosixPath(entry.filename)
            if (entry.filename in seen or not entry.filename or path.is_absolute()
                    or ".." in path.parts or "\\" in entry.filename or "\0" in entry.filename or entry.flag_bits & 1
                    or entry.compress_type not in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)):
                raise ValueError("invalid archive member")
            seen.add(entry.filename)
            mode = entry.external_attr >> 16
            if stat.S_ISLNK(mode) or (stat.S_IFMT(mode) not in (0, stat.S_IFREG, stat.S_IFDIR)):
                raise ValueError("archive special file")
            total += entry.file_size
            if entry.file_size > 67108864 or total > 268435456:
                raise ValueError("uncompressed original bound")
            member = archive.read(entry)
            if len(member) != entry.file_size:
                raise ValueError("complete member length")
            row = {"path": entry.filename, "identity": pin(member), "crc32": entry.CRC,
                   "compressed_bytes": entry.compress_size, "compression": entry.compress_type,
                   "header_offset": entry.header_offset, "mode": mode, "directory": entry.is_dir()}
            rows.append(row)
            emit("MEMBER_DESCRIPTOR", row)
            if not entry.is_dir():
                if want_member(entry.filename) and len(member) <= SELECTED_MEMBER_LIMIT and selected_bytes + len(member) <= SELECTED_TOTAL_LIMIT:
                    emit_payload("member:" + entry.filename, member)
                    payloads[entry.filename] = member
                    selected_payloads.append({"path": entry.filename, "identity": pin(member)})
                    selected_bytes += len(member)
                else:
                    archive_only_selected.append({"path": entry.filename, "identity": pin(member),
                                                  "reason": "Whole payload retained in the complete original archive; bounded diagnostic export omitted."})
    diagnostic = diagnostic_scope(payloads, rows)
    state["diagnostic"] = pin((OUT / "diagnostic.json").read_bytes())
    state.update(status="RECOVERED_COMPLETE_ORIGINAL_DATA_ONLY", archive=pin(raw),
                 whole_archive_emitted=True, complete_member_CRC_reads=len(rows),
                 selected_payloads=selected_payloads, selected_payload_bytes=selected_bytes,
                 selected_members_only_in_archive=archive_only_selected,
                 native_acceptance=False, original_attempt_status="FAILED",
                 members=len(rows), uncompressed_bytes=total,
                 member_identities=[{"path": row["path"], "identity": row["identity"], "crc32": row["crc32"], "directory": row["directory"]} for row in rows])
except BaseException as exc:
    state["failure"] = {"type": type(exc).__name__, "message": str(exc)}
finally:
    (OUT / "receipt.json").write_text(json.dumps(state, indent=2) + "\n")
    emit("RECEIPT", state)
signal.alarm(0)
raise SystemExit(0 if state["status"] == "RECOVERED_COMPLETE_ORIGINAL_DATA_ONLY" else 1)
