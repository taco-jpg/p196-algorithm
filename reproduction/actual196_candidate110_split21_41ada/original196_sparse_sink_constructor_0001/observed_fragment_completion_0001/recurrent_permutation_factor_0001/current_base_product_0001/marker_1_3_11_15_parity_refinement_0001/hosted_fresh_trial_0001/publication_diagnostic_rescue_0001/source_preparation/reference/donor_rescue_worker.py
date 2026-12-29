#!/usr/bin/env python3
"""Distinct saved-artifact rescue. No subject, Lean, old publisher, or ref entry."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import time
import urllib.error
import urllib.request
import zipfile
from cohort_common import (CohortError, HEX40, need, parse, encode, pin, file_pin,
                           compare, read, regular, write_new, save, at)
from snapshot_rescue_bytes import (ORIGINAL_BINDING, checked_original_binding,
    absolute_plain, new_directory, NoRedirect, validate_artifact_selector,
    fetch_metadata_once, download_once, zip_inventory, validate_manifest, copy_member)

REPO = "taco-jpg/p196-algorithm"
SCOPE = "original196_finite_data_snapshot_rescue0001"
PACKAGE_PREFIX = "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/depth_four_tail_obstruction_0001/finite_coordinate_certificate_0001/data_long_compile_0001/hosted_cohort_0001/snapshot_rescue_0001/source_preparation"
RESULT_PREFIX = PACKAGE_PREFIX + "/result_publication_0001"
OUTPUT = Path("/tmp/p196_original196_finite_data_snapshot_rescue0001")
ARTIFACT = {
    "id": 18119061643,
    "name": "p196-original196-finite-data-long-compile0001-snapshot-52459575873-1",
    "bytes": 9496749,
    "sha256": "11497128f4e806a221e6b1306b675d71e406219cec5f2d4e538dc3a4c53c8de1",
    "snapshot_manifest": {
        "bytes": 42895,
        "sha256": "bdc371c03145bccdb90e69921ea8907b4611a36f9ee250b30a748e3cf1e6c200",
        "computed_git_blob": "77efc34e28212d85650231fbeb820631b5caa32b"
    }
}
PART_BYTES = 1048576
MAX_BLOB_POSTS = 128
MAX_API_RESPONSE = 4194304
MAX_METADATA = 2097152
MAX_SECONDS = 1800
MAX_DIAGNOSTIC_FILES = 64
MAX_DIAGNOSTIC_FILE_BYTES = 2097152
MAX_DIAGNOSTIC_BYTES = 8388608
MAXIMA = {"worker": 1, "artifact_metadata_GET": 1, "archive_API_GET": 1,
          "signed_redirect_GET": 1, "git_metadata_GET": 16,
          "git_blob_POST": 128, "git_tree_POST": 1, "git_commit_POST": 1,
          "subject": 0, "compiler": 0, "ref_mutation": 0, "retry": 0}
PROGRAM_PATHS = ("programs/recover_snapshot.py", "programs/snapshot_rescue_bytes.py",
                 "programs/cohort_common.py")
AUTHORITY_PATHS = {"independent": "activation/independent_source.json",
                  "Root": "activation/Root_source.json",
                  "reservation": "activation/Root_reservation.json"}

def safe_error(error):
    value = str(error) if isinstance(error, CohortError) else type(error).__name__
    return value if re.fullmatch(r"[A-Za-z0-9_]{1,160}", value) else "UNSAFE_ERROR_TEXT_OMITTED"

def timeout(_signum, _frame):
    raise TimeoutError("RESCUE_TOTAL_DEADLINE")

def limits():
    return {"seconds": MAX_SECONDS, "part_bytes": PART_BYTES,
            "diagnostic_files": MAX_DIAGNOSTIC_FILES,
            "diagnostic_file_bytes": MAX_DIAGNOSTIC_FILE_BYTES,
            "diagnostic_total_bytes": MAX_DIAGNOSTIC_BYTES,
            "metadata_bytes": MAX_METADATA, "maximum_blob_posts": MAX_BLOB_POSTS,
            "retry_budget": 0}

def strict_equal(actual, expected):
    return encode(actual) == encode(expected)

class Rescue:
    def phase(self, value):
        self.context["phase"] = value
        save(self.evidence / "phases" / ("%03d.json" % self.context["phase_sequence"]),
             {"phase": value, "elapsed_seconds": time.monotonic() - self.context["monotonic_start"],
              "git_calls": dict(self.calls), "archive_calls": dict(self.context["archive_calls"])})
        self.context["phase_sequence"] += 1

    def __init__(self, args, context):
        self.context, self.evidence = context, OUTPUT
        self.calls, self.sequence, self.commit = context["git_calls"], 0, None
        self.deadline = context["monotonic_start"] + MAX_SECONDS
        self.opener = urllib.request.build_opener(NoRedirect())
        self.phase("SOURCE_AND_AUTHORITY_ADMISSION")
        self.package = absolute_plain(args.package)
        need(self.package == Path(os.environ["GITHUB_WORKSPACE"]) / PACKAGE_PREFIX,
             "EXACT_RESCUE_PACKAGE_PATH")
        plan_pin = parse(args.plan_pin.encode("utf-8"))
        self.plan_raw = read(self.package / "rescue_plan.json", plan_pin, 65536)
        self.plan = p = parse(self.plan_raw)
        need(encode(p) == self.plan_raw and
             p["schema"] == "p196.original196_finite_data_snapshot_rescue0001.plan.v1" and
             p["scope_id"] == SCOPE and p["source_only"] is True and p["execution_authorized"] is False and
             strict_equal(p["original_binding"], ORIGINAL_BINDING) and strict_equal(p["artifact"], ARTIFACT) and
             p["result_prefix"] == RESULT_PREFIX and p["output_root"] == str(OUTPUT) and
             strict_equal(p["limits"], limits()) and strict_equal(p["maxima"], MAXIMA),
             "EXACT_FROZEN_RESCUE_PLAN")
        need([x["path"] for x in p["programs"]] == list(PROGRAM_PATHS), "EXACT_THREE_PROGRAMS")
        for record in p["programs"]:
            compare(file_pin(at(self.package, record["path"])), record)
        contract_raw = read(self.package / "source_contract.json", p["source_contract"], 65536)
        contract = parse(contract_raw)
        need(encode(contract) == contract_raw and
             contract["schema"] == "p196.original196_finite_data_snapshot_rescue0001.source_contract.v1" and
             strict_equal(contract["original_binding"], ORIGINAL_BINDING) and
             strict_equal(contract["artifact"], ARTIFACT) and strict_equal(contract["maxima"], MAXIMA),
             "EXACT_SOURCE_CONTRACT")
        activation_pin = parse(args.activation_pin.encode("utf-8"))
        activation_raw = read(self.package / "activation/activation.json", activation_pin, 65536)
        self.activation = a = parse(activation_raw)
        need(encode(a) == activation_raw and set(a) ==
             {"schema", "scope_id", "status", "source_publication", "original_binding", "artifact",
              "plan", "result_prefix", "branch", "workflow_path", "job_key", "attempt",
              "authorities", "Root_reservation_commit"}, "CANONICAL_ACTIVATION_FIELDS")
        need(a["schema"] == "p196.original196_finite_data_snapshot_rescue0001.activation.v1" and
             a["scope_id"] == SCOPE and a["status"] == "ROOT_RESERVED_NEW_RESCUE_WORKER_ONCE" and
             strict_equal(a["plan"], plan_pin) and strict_equal(a["original_binding"], ORIGINAL_BINDING) and
             strict_equal(a["artifact"], ARTIFACT) and a["result_prefix"] == RESULT_PREFIX and
             a["branch"] == ORIGINAL_BINDING["branch"] and a["workflow_path"] == ORIGINAL_BINDING["workflow_path"] and
             a["job_key"] == "recover-snapshot" and type(a["attempt"]) is int and a["attempt"] == 1,
             "EXACT_CURRENT_ACTIVATION")
        publication = a["source_publication"]
        need(type(publication) is dict and set(publication) == {"commit", "tree"} and
             all(type(v) is str and HEX40.fullmatch(v) for v in publication.values()) and
             type(a["Root_reservation_commit"]) is str and HEX40.fullmatch(a["Root_reservation_commit"]),
             "CURRENT_SOURCE_AND_RESERVATION_COMMITS")
        need(set(a["authorities"]) == set(AUTHORITY_PATHS), "AUTHORITY_ROLES")
        authorities = {}
        for role, path in AUTHORITY_PATHS.items():
            record = a["authorities"][role]
            need(set(record) == {"path", "bytes", "sha256", "git_blob"} and record["path"] == path,
                 "AUTHORITY_PATH_AND_WHOLE_PIN")
            raw = read(at(self.package, path), record, MAX_METADATA)
            authorities[role] = parse(raw)
            write_new(self.evidence / "authorities" / (role + ".json"), raw)
        shared = {"scope_id": SCOPE, "reviewed_commit": publication["commit"], "reviewed_tree": publication["tree"],
                  "source_only": True, "source_executed": False, "all_current_fields_pass": True,
                  "worker_sha256": p["programs"][0]["sha256"], "byte_library_sha256": p["programs"][1]["sha256"],
                  "common_sha256": p["programs"][2]["sha256"], "plan_sha256": plan_pin["sha256"],
                  "artifact_id": ARTIFACT["id"], "artifact_sha256": ARTIFACT["sha256"],
                  "original_candidate": ORIGINAL_BINDING["candidate_sha"], "worker_job_key": "recover-snapshot",
                  "original_scopes_reentered": False}
        roles = {
            "independent": ("p196.independent.original196_finite_data_snapshot_rescue0001.source_review.v1",
                            "PASS_CURRENT_SNAPSHOT_RESCUE_SOURCE"),
            "Root": ("p196.root.original196_finite_data_snapshot_rescue0001.source_adoption.v1",
                     "ROOT_ACCEPTED_CURRENT_SNAPSHOT_RESCUE_SOURCE_PENDING_EXECUTION")}
        for role, (schema, status) in roles.items():
            value = authorities[role]
            need(value.get("schema") == schema and value.get("status") == status and
                 all(k in value and strict_equal(value[k], v) for k, v in shared.items()) and
                 value.get("unresolved_source_findings") == [], "GENUINE_CURRENT_SOURCE_AUTHORITY")
        r = authorities["reservation"]
        needed = {"schema": "p196.root.original196_finite_data_snapshot_rescue0001.reservation.v1",
                  "status": "ROOT_RESERVED_UNENTERED", "scope_id": SCOPE,
                  "reviewed_commit": publication["commit"], "plan_sha256": plan_pin["sha256"],
                  "original_binding": ORIGINAL_BINDING, "artifact": ARTIFACT, "maxima": MAXIMA,
                  "used": {k: 0 for k in MAXIMA}, "original_scopes_closed": True, "result_prefix": RESULT_PREFIX}
        need(all(k in r and strict_equal(r[k], v) for k, v in needed.items()), "DISTINCT_ROOT_RESCUE_RESERVATION")
        self.candidate, run_id = os.environ.get("GITHUB_SHA", ""), os.environ.get("GITHUB_RUN_ID", "")
        need(HEX40.fullmatch(self.candidate) and self.candidate != ORIGINAL_BINDING["candidate_sha"] and
             run_id.isdigit() and int(run_id) > 0 and int(run_id) != ORIGINAL_BINDING["run_id"],
             "DISTINCT_REAL_WORKER_CANDIDATE_RUN")
        env = {"GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
               "GITHUB_JOB": "recover-snapshot", "GITHUB_REF": "refs/heads/" + a["branch"],
               "GITHUB_WORKFLOW_REF": REPO + "/" + a["workflow_path"] + "@refs/heads/" + a["branch"]}
        need(all(os.environ.get(k) == v for k, v in env.items()), "REAL_WORKER_ENVIRONMENT")
        self.worker = {"candidate": self.candidate, "run_id": int(run_id), "attempt": 1, "event": "push",
                       "branch": a["branch"], "workflow_path": a["workflow_path"], "job_key": "recover-snapshot",
                       "numeric_job_id": None, "numeric_job_binding_pending_Root_provider_metadata": True}
        self.token = os.environ.pop("GH_TOKEN", "")
        need(self.token and "\n" not in self.token and "\r" not in self.token, "TOKEN_REQUIRED")
        checked_original_binding(ORIGINAL_BINDING)
        validate_artifact_selector(ARTIFACT, ORIGINAL_BINDING)
        write_new(self.evidence / "rescue_plan.json", self.plan_raw)
        write_new(self.evidence / "activation.json", activation_raw)
        save(self.evidence / "preflight.json", {"status": "CURRENT_RESCUE_SOURCE_AND_AUTHORITY_PASS",
             "worker": self.worker, "original": ORIGINAL_BINDING, "artifact": ARTIFACT,
             "activation": activation_pin, "plan": plan_pin, "maxima": MAXIMA,
             "Root_reservation_commit": a["Root_reservation_commit"],
             "old_scopes_reentered": False, "subject_calls": 0, "Root_FULL": False})

    def api(self, method, suffix, payload=None):
        need(time.monotonic() < self.deadline, "PUBLISHER_TIME_BOUND")
        if method == "GET":
            need(suffix.startswith("/git/commits/") or suffix.startswith("/git/trees/"),
                 "GET_ENDPOINT_SCOPE")
            identifier = suffix.rsplit("/", 1)[1]
            need(HEX40.fullmatch(identifier), "GET_EXACT_OBJECT_ID")
            category, cap = "GET", 16
        else:
            need(method == "POST" and suffix in ("/git/blobs", "/git/trees", "/git/commits"),
                 "MUTATION_ENDPOINT_SCOPE")
            category = {"/git/blobs": "blob", "/git/trees": "tree",
                        "/git/commits": "commit"}[suffix]
            cap = MAX_BLOB_POSTS if category == "blob" else 1
        need(self.calls[category] < cap, "PUBLISHER_CALL_CAP")
        self.calls[category] += 1
        self.sequence += 1
        directory = self.evidence / "requests" / ("%04d" % self.sequence)
        directory.mkdir(parents=True, exist_ok=False)
        body = None if payload is None else json.dumps(payload, separators=(",", ":")).encode("utf-8")
        save(directory / "intent.json", {
            "method": method, "endpoint": suffix, "category": category,
            "request_body_identity": None if body is None else pin(body),
            "allowance_closed": True, "retry_budget": 0, "ordinal": self.sequence})
        request = urllib.request.Request(
            "https://api.github.com/repos/" + REPO + suffix, data=body, method=method,
            headers={"Authorization": "Bearer " + self.token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "Content-Type": "application/json"})
        response_raw = None
        code = None
        try:
            with self.opener.open(request, timeout=min(30, max(1, self.deadline-time.monotonic()))) as response:
                code = response.status
                response_raw = response.read(MAX_API_RESPONSE + 1)
        except urllib.error.HTTPError as error:
            code = error.code
            response_raw = error.read(MAX_API_RESPONSE + 1)
        except BaseException as error:
            save(directory / "unknown_closed.json", {
                "error_class": type(error).__name__, "retry_authorized": False,
                "outcome": "UNKNOWN_CLOSED", "calls": self.calls})
            raise
        write_new(directory / "response.raw", response_raw)
        save(directory / "response_receipt.json", {
            "http_status": code, "response": pin(response_raw), "retry_authorized": False})
        need(code in (200, 201) and len(response_raw) <= MAX_API_RESPONSE,
             "PUBLISHER_HTTP_FAILURE_OR_OVERSIZE_CLOSED")
        return parse(response_raw)

    def target_absent(self, tree):
        current = tree
        for name in RESULT_PREFIX.split("/"):
            data = self.api("GET", "/git/trees/" + current)
            need(data["sha"] == current and data.get("truncated") is not True, "TREE_IDENTITY")
            matches = [x for x in data["tree"] if x["path"] == name]
            if not matches:
                return
            need(len(matches) == 1 and matches[0]["type"] == "tree", "RESULT_PREFIX_COLLISION")
            current = matches[0]["sha"]
        raise RuntimeError("RESULT_PREFIX_ALREADY_EXISTS_NO_RETRY")

    def capture_parts(self, rows):
        cache = {}
        files = []
        for row in rows:
            path = regular(Path(row["absolute"]))
            before = file_pin(path)
            compare(before, row)
            chunks = []
            offset = 0
            h = hashlib.sha256()
            g = hashlib.sha1(("blob " + str(row["bytes"]) + "\0").encode("ascii"))
            fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
            with os.fdopen(fd, "rb") as stream:
                while True:
                    data = stream.read(PART_BYTES)
                    if not data and chunks:
                        break
                    item = pin(data)
                    h.update(data)
                    g.update(data)
                    git = item["git_blob"]
                    cached = self.evidence / "part_cache" / (git + ".raw")
                    if git not in cache:
                        write_new(cached, data)
                        cache[git] = {"local_path": str(cached), **item}
                    else:
                        compare(cache[git], item)
                    chunks.append({"ordinal": len(chunks) + 1, "offset": offset, **item,
                                   "path": "parts/" + git + ".raw"})
                    offset += len(data)
                    if len(data) < PART_BYTES:
                        break
            need(offset == row["bytes"] and h.hexdigest() == row["sha256"] and
                 g.hexdigest() == row["git_blob"], "CAPTURE_WHOLE_IDENTITY")
            compare(file_pin(path), before)
            files.append({
                "path": row["path"], "bytes": row["bytes"], "sha256": row["sha256"],
                "computed_git_blob": row["git_blob"],
                "git_blob": chunks[0]["git_blob"] if len(chunks) == 1 else None,
                "representation": "WHOLE_GIT_BLOB" if len(chunks) == 1 else "ORDERED_GIT_PARTS",
                "parts": chunks, "semantic_acceptance": False})
        need(len(cache) + 1 <= MAX_BLOB_POSTS, "PUBLISHER_UNIQUE_BLOB_BOUND")
        return files, cache

    def diagnostic_selection(self, files):
        priority = [
            "work/custody/cohort_result.json",
            "work/custody/stages/01/processes/compiler/receipt.json",
            "work/custody/stages/01/processes/compiler/output.log",
            "work/custody/stages/01/processes/compiler/intent.json",
            "work/custody/stages/01/failure_disposition.json",
            "work/custody/stages/01/failed_stage_custody_manifest.json",
            "work/custody/stages/01/processes/same_object_kernel/receipt.json",
            "work/custody/stages/01/processes/same_object_kernel/output.log",
            "work/custody/stages/01/processes/fresh_imported_axiom_audit/receipt.json",
            "work/custody/stages/01/processes/fresh_imported_axiom_audit/output.log",
            "wrapper/wrapper_failure.json", "wrapper/cohort_receipt.json",
            "wrapper/materializer_receipt.json"]
        def eligible(name):
            return (name.startswith(("work/custody/", "work/events/", "wrapper/", "restoration/")) and
                    name.endswith((".json", ".log", ".txt")))
        order = [x for x in priority if x in files]
        order += [x for x in sorted(files) if x not in order and eligible(x)]
        selected, total, reasons = [], 0, {}
        for name in order:
            row = files[name]
            if row["bytes"] > MAX_DIAGNOSTIC_FILE_BYTES:
                reasons[name] = "WHOLE_FILE_EXCEEDS_DIAGNOSTIC_FILE_CAP"
            elif len(selected) == MAX_DIAGNOSTIC_FILES or total + row["bytes"] > MAX_DIAGNOSTIC_BYTES:
                reasons[name] = "BOUNDED_DIAGNOSTIC_BUDGET_EXHAUSTED"
            else:
                selected.append(row)
                total += row["bytes"]
        selected_names = {x["member"] for x in selected}
        for name in files:
            if name not in reasons and name not in selected_names:
                reasons[name] = "NOT_SELECTED_COMPLETE_ZIP_RETAINS_FILE"
        return {"selected": selected, "selected_files": len(selected), "selected_bytes": total,
                "missing_priority_paths": [x for x in priority if x not in files],
                "not_selected": reasons, "diagnostic_contents_parsed": False,
                "whole_ZIP_retains_all_original_members": True}

    def run(self):
        self.phase("NEW_WORKER_COMMIT_AND_RESULT_PREFIX")
        source = self.api("GET", "/git/commits/" + self.candidate)
        need(source.get("sha") == self.candidate and
             [x["sha"] for x in source["parents"]] == [self.activation["source_publication"]["commit"]] and
             HEX40.fullmatch(source["tree"]["sha"]), "WORKER_DIRECT_CHILD_OF_REVIEWED_SOURCE")
        self.target_absent(source["tree"]["sha"])
        self.phase("DISTINCT_EXACT_ARTIFACT_DOWNLOAD")
        download = new_directory(self.evidence / "download")
        counters = self.context["archive_calls"]
        need(all(v == 0 for v in counters.values()), "ARCHIVE_SCOPE_ALREADY_CLOSED")
        selector = fetch_metadata_once(self.opener, ORIGINAL_BINDING, ARTIFACT,
                                       download, self.token, counters)
        need(strict_equal(selector, ARTIFACT), "FROZEN_ARTIFACT_SELECTOR")
        archive = download_once(self.opener, ORIGINAL_BINDING, selector,
                                download, self.token, counters)
        need(counters == {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1},
             "EXACT_THREE_ARCHIVE_TRANSPORT_CALLS")
        archive_pin = file_pin(archive)
        compare(archive_pin, ARTIFACT)
        rows = [{"path": "archive/artifact.zip", "absolute": str(archive), **archive_pin}]
        diagnostic_rows = []
        extraction = {"status": "NOT_ENTERED", "complete_selected_files": 0,
                      "subject_diagnostic_JSON_parses": 0, "Root_FULL": False}
        self.phase("WHOLE_PINNED_MANIFEST_AND_BOUNDED_DIAGNOSTICS")
        try:
            with zipfile.ZipFile(archive, "r") as zf:
                members, inventory = zip_inventory(zf)
                save(self.evidence / "ZIP_inventory.json", inventory)
                with zf.open(members["snapshot_manifest.json"], "r") as stream:
                    manifest_raw = stream.read(ARTIFACT["snapshot_manifest"]["bytes"] + 1)
                compare(pin(manifest_raw), ARTIFACT["snapshot_manifest"])
                write_new(self.evidence / "snapshot_manifest.json", manifest_raw)
                save(self.evidence / "manifest_whole_verified_before_parse.json",
                     {"pin": pin(manifest_raw), "whole_archive": archive_pin,
                      "metadata_parse_authorized_once": True, "subject_JSON_parses": 0})
                manifest = parse(manifest_raw)
                files = validate_manifest(manifest, manifest_raw, ORIGINAL_BINDING, ARTIFACT, members)
                selection = self.diagnostic_selection(files)
                save(self.evidence / "diagnostic_selection.json", selection)
                temporary = new_directory(self.evidence / "member_temporary")
                for ordinal, row in enumerate(selection["selected"], 1):
                    destination = self.evidence / "diagnostics" / row["member"]
                    observed = copy_member(zf, members[row["member"]], destination, row,
                                           temporary / ("%04d.partial" % ordinal))
                    diagnostic_rows.append({"path": "diagnostics/" + row["member"],
                                            "absolute": str(destination), **observed})
                    save(self.evidence / "diagnostic_receipts" / ("%04d.json" % ordinal),
                         {"ordinal": ordinal, "logical_member": row["member"],
                          "whole_file": observed, "content_interpreted": False})
                extraction = {"status": "ALL_SELECTED_DIAGNOSTIC_WHOLE_BYTES_VERIFIED",
                              "complete_selected_files": len(diagnostic_rows),
                              "complete_selected_bytes": sum(x["bytes"] for x in diagnostic_rows),
                              "snapshot_manifest": pin(manifest_raw), "archive": archive_pin,
                              "subject_diagnostic_JSON_parses": 0, "Root_FULL": False}
        except TimeoutError:
            raise
        except Exception as error:
            extraction = {"status": "ZIP_PRESERVED_DIAGNOSTIC_EXTRACTION_INCOMPLETE",
                          "error_class": type(error).__name__, "error_code": safe_error(error),
                          "complete_selected_files": len(diagnostic_rows),
                          "subject_diagnostic_JSON_parses": 0, "Root_FULL": False}
        save(self.evidence / "diagnostic_extraction.json", extraction)
        rows += diagnostic_rows
        metadata = ["preflight.json", "rescue_plan.json", "activation.json",
                    "authorities/independent.json", "authorities/Root.json",
                    "authorities/reservation.json", "download/artifact_metadata.raw.json",
                    "download/artifact_selector_frozen.json", "download/whole_archive_verified.json",
                    "ZIP_inventory.json", "snapshot_manifest.json",
                    "manifest_whole_verified_before_parse.json",
                    "diagnostic_selection.json", "diagnostic_extraction.json"]
        for name in metadata:
            path = self.evidence / name
            if path.is_file():
                identity = file_pin(path)
                need(identity["bytes"] <= MAX_METADATA, "RESCUE_METADATA_FILE_BOUND")
                rows.append({"path": "rescue_metadata/" + name, "absolute": str(path), **identity})
        need(len(rows) <= 1 + MAX_DIAGNOSTIC_FILES + len(metadata), "RESULT_FILE_COUNT_BOUND")
        self.phase("COMPLETE_ZIP_AND_DIAGNOSTIC_PART_PLAN")
        files, cache = self.capture_parts(rows)
        archive_file = files[0]
        need(archive_file["path"] == "archive/artifact.zip" and
             archive_file["bytes"] == ARTIFACT["bytes"] and
             archive_file["sha256"] == ARTIFACT["sha256"] and
             len(archive_file["parts"]) == 10, "EXACT_COMPLETE_ZIP_TEN_PART_PLAN")
        part_plan = {"schema": "p196.original196_finite_data_snapshot_rescue0001.part_plan.v1",
                     "worker": self.worker, "original": ORIGINAL_BINDING,
                     "artifact": ARTIFACT, "files": files,
                     "unique_parts": [{"path": "parts/" + k + ".raw",
                                      "bytes": v["bytes"], "sha256": v["sha256"], "git_blob": k}
                                     for k, v in sorted(cache.items())],
                     "part_bytes": PART_BYTES, "all_whole_bytes_verified_before_any_POST": True,
                     "Git_blob_POSTs_so_far": self.calls["blob"], "Root_FULL": False}
        need(self.calls["blob"] == self.calls["tree"] == self.calls["commit"] == 0,
             "NO_PUBLICATION_BEFORE_COMPLETE_PART_PLAN")
        part_plan_pin = save(self.evidence / "complete_part_plan.json", part_plan)
        need(len(cache) + 2 <= MAX_BLOB_POSTS, "PARTS_PLAN_AND_MANIFEST_BLOB_BOUND")
        self.phase("IMMUTABLE_PART_PUBLICATION_NO_RETRY")
        for git, item in sorted(cache.items()):
            raw = read(Path(item["local_path"]), item, PART_BYTES)
            result = self.api("POST", "/git/blobs",
                              {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")})
            need(result.get("sha") == git, "PUBLISHED_PART_GIT_IDENTITY")
        status = ("EXACT_ZIP_AND_BOUNDED_DIAGNOSTICS_PRESERVED_NO_SEMANTIC_ACCEPTANCE"
                  if extraction["status"] == "ALL_SELECTED_DIAGNOSTIC_WHOLE_BYTES_VERIFIED"
                  else "EXACT_ZIP_PRESERVED_DIAGNOSTIC_EXTRACTION_INCOMPLETE")
        plan_raw = read(self.evidence / "complete_part_plan.json", part_plan_pin, MAX_METADATA)
        plan_result = self.api("POST", "/git/blobs", {"encoding": "utf-8", "content": plan_raw.decode("utf-8")})
        need(plan_result.get("sha") == part_plan_pin["git_blob"], "PART_PLAN_GIT_IDENTITY")
        result_manifest = {
            "schema": "p196.original196_finite_data_snapshot_rescue0001.result_manifest.v1",
            "protocol": "p196-original196-finite-data-snapshot-rescue0001-v1",
            "status": status, "worker": self.worker, "original": ORIGINAL_BINDING,
            "artifact": ARTIFACT, "original_snapshot_manifest": ARTIFACT["snapshot_manifest"],
            "source_publication": self.activation["source_publication"],
            "Root_reservation_commit": self.activation["Root_reservation_commit"],
            "activation": pin(encode(self.activation)), "plan": pin(self.plan_raw),
            "result_prefix": RESULT_PREFIX, "part_bytes": PART_BYTES,
            "files": files, "file_count": len(files), "unique_part_blobs": len(cache),
            "total_file_bytes": sum(x["bytes"] for x in files),
            "archive_acquisition_counts": dict(counters), "extraction": extraction,
            "part_plan": {"path": "complete_part_plan.json", **part_plan_pin},
            "complete_original_ZIP": archive_file,
            "diagnostics_are_complete_selected_files_only": True,
            "whole_snapshot_payloads_not_all_individually_verified": True,
            "whole_ZIP_bytes_preserve_all_payloads": True,
            "subject_calls": 0, "compiler_calls": 0, "old_publisher_calls": 0,
            "old_scopes_reentered": False, "ref_mutations": 0,
            "Root_FULL": False, "mathematical_acceptance": False}
        raw = encode(result_manifest)
        need(len(raw) <= MAX_METADATA, "RESCUE_RESULT_MANIFEST_BOUND")
        identity = write_new(self.evidence / "result_manifest.json", raw)
        result = self.api("POST", "/git/blobs", {"encoding": "utf-8", "content": raw.decode("utf-8")})
        need(result.get("sha") == identity["git_blob"], "RESULT_MANIFEST_GIT_IDENTITY")
        entries = [{"path": RESULT_PREFIX + "/parts/" + git + ".raw", "type": "blob",
                    "mode": "100644", "sha": git} for git in sorted(cache)]
        entries.append({"path": RESULT_PREFIX + "/complete_part_plan.json",
                        "type": "blob", "mode": "100644", "sha": part_plan_pin["git_blob"]})
        entries.append({"path": RESULT_PREFIX + "/result_manifest.json",
                        "type": "blob", "mode": "100644", "sha": identity["git_blob"]})
        tree = self.api("POST", "/git/trees", {"base_tree": source["tree"]["sha"], "tree": entries})
        need(type(tree.get("sha")) is str and HEX40.fullmatch(tree["sha"]), "RESULT_TREE_IDENTITY")
        commit = self.api("POST", "/git/commits", {
            "message": "Preserve exact saved data600 ZIP and bounded diagnostics under distinct rescue scope",
            "tree": tree["sha"], "parents": [self.candidate]})
        need(type(commit.get("sha")) is str and HEX40.fullmatch(commit["sha"]) and
             commit["tree"]["sha"] == tree["sha"] and
             [x["sha"] for x in commit["parents"]] == [self.candidate], "RESULT_COMMIT_IDENTITY")
        self.commit = self.context["known_commit"] = commit["sha"]
        self.phase("NEW_RESULT_COMMIT_READBACK")
        observed = self.api("GET", "/git/commits/" + self.commit)
        need(observed["sha"] == self.commit and observed["tree"]["sha"] == tree["sha"] and
             [x["sha"] for x in observed["parents"]] == [self.candidate], "RESULT_COMMIT_READBACK")
        pointer = {"kind": "ORIGINAL196_FINITE_DATA_SNAPSHOT_RESCUE0001_RESULT_POINTER",
                   "protocol": result_manifest["protocol"], "status": status,
                   "commit": self.commit, "tree": tree["sha"], "parent": self.candidate,
                   "prefix": RESULT_PREFIX, "manifest": identity, "worker": self.worker,
                   "original": ORIGINAL_BINDING, "artifact": ARTIFACT,
                   "commit_readback_pass": True, "scoped_tree_readback_pending_Root": True,
                   "git_calls": dict(self.calls), "archive_calls": dict(counters),
                   "subject_calls": 0, "Root_FULL": False}
        save(self.evidence / "publication_receipt.json", pointer)
        line = json.dumps(pointer, separators=(",", ":"), ensure_ascii=True)
        need(len(line.encode("ascii")) <= 8192, "POINTER_BOUND")
        print(line, flush=True)
        return 0 if extraction["status"] == "ALL_SELECTED_DIAGNOSTIC_WHOLE_BYTES_VERIFIED" else 1

def main():
    context = {"phase": "BOOTSTRAP", "phase_sequence": 0, "monotonic_start": time.monotonic(),
               "git_calls": {"GET": 0, "blob": 0, "tree": 0, "commit": 0},
               "archive_calls": {"metadata_GET": 0, "archive_API_GET": 0, "signed_redirect_GET": 0},
               "known_commit": None, "worker_calls": 1}
    try:
        new_directory(OUTPUT)
        save(OUTPUT / "worker_entry.json", {"scope_id": SCOPE, "state": "CLOSED_ON_ENTRY",
             "worker_calls": 1, "retry_budget": 0, "original_scopes_reentered": False,
             "subject_calls": 0, "Root_FULL": False})
        signal.signal(signal.SIGALRM, timeout)
        signal.setitimer(signal.ITIMER_REAL, MAX_SECONDS)
        parser = argparse.ArgumentParser()
        parser.add_argument("--package", required=True)
        parser.add_argument("--plan-pin", required=True)
        parser.add_argument("--activation-pin", required=True)
        args = parser.parse_args()
        worker = Rescue(args, context)
        result = worker.run()
        signal.setitimer(signal.ITIMER_REAL, 0)
        return result
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        failure = {"kind": "ORIGINAL196_FINITE_DATA_SNAPSHOT_RESCUE0001_FAILURE",
                   "scope_id": SCOPE, "status": "INCOMPLETE_OR_UNKNOWN_CLOSED_NO_RETRY",
                   "phase": context["phase"], "error_class": type(error).__name__,
                   "error_code": safe_error(error), "known_commit": context["known_commit"],
                   "git_calls": context["git_calls"], "archive_calls": context["archive_calls"],
                   "worker_calls": 1, "subject_calls": 0, "compiler_calls": 0,
                   "old_publisher_calls": 0, "original_scopes_reentered": False,
                   "Root_FULL": False, "always_rescue_artifact_required": True}
        try:
            save(OUTPUT / "worker_failure.json", failure)
        except BaseException:
            pass
        print(json.dumps(failure, separators=(",", ":"), ensure_ascii=True), flush=True)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
