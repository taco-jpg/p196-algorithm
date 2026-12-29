#!/usr/bin/env python3
"""Copy existing cohort custody into one immutable result commit; never run a subject."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import sys
import signal
import time
import urllib.error
import urllib.request

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
COMMON_SHA = "6f9464dfed9793cdc98772ba259a7de023c6c1ffca90b8a104c1100be5461e1c"
if (HERE / "cohort_common.py").is_symlink() or hashlib.sha256(
        (HERE / "cohort_common.py").read_bytes()).hexdigest() != COMMON_SHA:
    raise SystemExit("PUBLISHER_COMMON_IDENTITY")
sys.path.insert(0, str(HERE))
from cohort_common import (need, parse, encode, pin, read, file_pin, compare, regular,
                           at, save, write_new, inventory, HEX40, HEX64)

REPO = "taco-jpg/p196-algorithm"
SCOPE = "original196_finite_data_resource_options_compile0003"
PROTOCOL = "p196-original196-finite-data-resource-options-compile0003-owned-result-v1"
PACKAGE = "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/depth_four_tail_obstruction_0001/finite_coordinate_certificate_0001/data_resource_options_compile_0003/hosted_cohort_0001"
RESULT_PREFIX = PACKAGE + "/result_publication_0001"
WORK = Path("/tmp/p196_original196_finite_data_resource_options_compile0003")
PART_BYTES = 1048576
MAX_FILES = 2048
MAX_TOTAL = 1140850688
MAX_MANIFEST = 4194304
MAX_API_RESPONSE = 4194304
MAX_BLOB_POSTS = 4096

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("REDIRECT_FORBIDDEN")

class Publisher:
    def __init__(self, package, dispatch_path, dispatch_sha, artifact):
        self.package = Path(package).resolve(strict=True)
        self.evidence = self.package / "execution_evidence/result_publication"
        self.sequence = 0
        self.calls = {"GET": 0, "blob": 0, "tree": 0, "commit": 0}
        self.commit = None
        self.deadline = None
        self.artifact = artifact
        self.import_receipt = None
        need(self.package == Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True) / PACKAGE,
             "PUBLISHER_PACKAGE")
        path = Path(dispatch_path).absolute()
        need(path == self.package / "activation/dispatch.json" and HEX64.fullmatch(dispatch_sha),
             "PUBLISHER_DISPATCH_PATH")
        observed = file_pin(path)
        need(observed["sha256"] == dispatch_sha, "PUBLISHER_DISPATCH_SHA")
        self.dispatch_raw = read(path, observed)
        self.dispatch = parse(self.dispatch_raw)
        d = self.dispatch
        need(d["schema"] == "p196.original196_finite_data_resource_options_compile0003.activation_dispatch.v1" and
             d["status"] == "ROOT_RESERVED_CURRENT_COHORT_ACTIVATION" and
             d["scope_id"] == SCOPE and d["source_only"] is False and
             d["external_inputs_frozen"] is True and d["pending_full_dependencies"] == [],
             "PUBLISHER_ACTIVATION_UNBOUND")
        need(os.environ.get("GITHUB_ACTIONS") == "true" and
             os.environ.get("GITHUB_REPOSITORY") == REPO and
             os.environ.get("GITHUB_EVENT_NAME") == "push" and
             os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
             os.environ.get("GITHUB_REF") == "refs/heads/" + d["branch"] and
             d["branch"] == "research/41ada-original196-finite-data-long-compile0001" and
             os.environ.get("GITHUB_JOB") == "publish-custody", "PUBLISHER_ACTUAL_CONTEXT")
        self.candidate = os.environ.get("GITHUB_SHA", "")
        self.run_id = os.environ.get("GITHUB_RUN_ID", "")
        need(HEX40.fullmatch(self.candidate) and self.run_id.isdigit(), "PUBLISHER_ACTUAL_IDS")
        index_raw = read(self.package / "control_index.json", d["control_index"])
        index = parse(index_raw)
        entries = {x["path"]: x for x in index["files"]}
        need(len(entries) == len(index["files"]) and
             index["status"] == "BOUND_EXACT_CURRENT_OPERATIONS", "PUBLISHER_INDEX")
        compare(file_pin(HERE / "publish_results.py"), entries["programs/publish_results.py"])
        self.plan_pin = entries["cohort_plan.json"]
        self.stages_pin = entries["stage_manifest.json"]
        plan = parse(read(self.package / "cohort_plan.json", self.plan_pin))
        need(plan["source_only"] is False and plan["pending"] == [] and
             plan["status"] == "BOUND_CURRENT_COHORT_PLAN", "PUBLISHER_PLAN")
        self.stage_manifest = parse(read(self.package / "stage_manifest.json", self.stages_pin))
        self.contract_pin = entries["result_publication_contract.json"]
        contract = parse(read(self.package / "result_publication_contract.json", self.contract_pin))
        need(contract["protocol"] == PROTOCOL and contract["result_prefix"] == RESULT_PREFIX and
             contract["part_bytes"] == PART_BYTES and contract["maximum_files"] == MAX_FILES and
             contract["maximum_total_bytes"] == MAX_TOTAL and
             contract["maximum_blob_posts"] == MAX_BLOB_POSTS, "PUBLISHER_CONTRACT")
        fields = parse(read(self.package / "review_fields.json", entries["review_fields.json"]))["required_fields"]
        authorities = {}
        for role, status in (("independent_operations", "PASS_ORIGINAL196_FINITE_DATA_RESOURCE_OPTIONS_COMPILE0003_CURRENT_OPERATIONS_AND_STAGED_CUSTODY_SOURCE"),
                             ("root_operations", "PASS_ROOT_ORIGINAL196_FINITE_DATA_RESOURCE_OPTIONS_COMPILE0003_CURRENT_OPERATIONS_AND_STAGED_CUSTODY_SOURCE")):
            record = parse(read(at(self.package, d[role]["path"]), d[role]))
            need(record["status"] == status and record["reviewed_commit"] == d["expected_source_parent"] and
                 record["reviewed_control_index_sha256"] == d["control_index"]["sha256"] and
                 record["all_current_fields_pass"] is True, "PUBLISHER_CURRENT_OPERATIONS_AUTHORITY")
            for key, expected in fields.items():
                need(key in record and record[key] == expected, "PUBLISHER_CURRENT_REVIEW_FIELD")
            authorities[role] = record
        need(authorities["root_operations"]["peer_review"] ==
             {k: d["independent_operations"][k] for k in ("bytes", "sha256", "git_blob")},
             "PUBLISHER_ROOT_ADOPTS_EXACT_PEER")
        reservation = parse(read(at(self.package, d["root_publication_reservation"]["path"]),
                                 d["root_publication_reservation"]))
        copy_reservation = parse(read(at(self.package, d["root_artifact_copy_reservation"]["path"]),
                                      d["root_artifact_copy_reservation"]))
        for record in (reservation, copy_reservation):
            need(record["reviewed_commit"] == d["expected_source_parent"] and
                 record["scope_id"] == SCOPE and record["control_index"] == d["control_index"] and
                 HEX40.fullmatch(record["Root_reservation_commit"]) and record["retry_budget"] == 0,
                 "EXACT_SEPARATE_EXPORT_RESERVATION_BINDING")
        need(reservation["status"] == "ROOT_RESERVED_SINGLE_ORIGINAL196_FINITE_DATA_RESOURCE_OPTIONS_COMPILE0003_IMMUTABLE_PUBLICATION" and
             reservation["result_publication"] == {
                 "mode": "ONE_IMMUTABLE_OWNED_RESULT_PUBLICATION_NO_REFS",
                 "result_prefix": RESULT_PREFIX, "blob_posts": MAX_BLOB_POSTS,
                 "tree_posts": 1, "commit_posts": 1, "metadata_gets": 16,
                 "retry_budget": 0} and reservation["maximum_seconds"] == 900,
             "PUBLISHER_SEPARATE_RESERVATION")
        need(copy_reservation["status"] == "ROOT_RESERVED_SINGLE_ORIGINAL196_FINITE_DATA_RESOURCE_OPTIONS_COMPILE0003_ARTIFACT_COPY" and
             copy_reservation["artifact_name_template"] == "p196-original196-finite-data-resource-options-compile0003-snapshot-{run_id}-{attempt}" and
             copy_reservation["attempts"] == {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1} and
             copy_reservation["ZIP_bytes"] == 1207959552 and copy_reservation["expanded_bytes"] == MAX_TOTAL and
             copy_reservation["regular_files_including_manifest"] == MAX_FILES and
             copy_reservation["ZIP_entries"] == 8192 and copy_reservation["manifest_bytes"] == MAX_MANIFEST and
             copy_reservation["maximum_seconds"] == 900, "SEPARATE_OPAQUE_COPY_RESERVATION")
        self.copy_reservation = d["root_artifact_copy_reservation"]
        self.publication_reservation = d["root_publication_reservation"]
        self.bridge_pin = entries["programs/snapshot_export.py"]
        need(self.bridge_pin == {"path": "programs/snapshot_export.py", "bytes": 32831,
             "sha256": "a04f0e99f7599bf5ff7d649f5bfc929c2fdacd6a71ad3b2f452908f2cae33d46", "git_blob": "c7a286fef509873f183bf4a30dd847d769a425b9"},
             "EXACT_REVIEWED_SNAPSHOT_BRIDGE")
        read(HERE / "snapshot_export.py", self.bridge_pin)
        self.snapshot_binding = {
            "schema": "p196.third.staged.snapshot_binding.v1", "scope": SCOPE, "repository": REPO,
            "candidate_sha": self.candidate, "source_parent_sha": d["expected_source_parent"],
            "run_id": int(self.run_id), "run_attempt": 1, "event": "push",
            "branch": d["branch"], "workflow_path": d["workflow_path"],
            "control_index_sha256": d["control_index"]["sha256"],
            "subject_job_key": "finite-stages", "export_job_key": "publish-custody"}
        need(not self.evidence.exists(), "PUBLISHER_ALREADY_ENTERED_NO_RETRY")
        self.evidence.mkdir(parents=True, exist_ok=False)
        save(self.evidence / "claim.json", {
            "status": "PUBLISHER_SCOPE_CLOSED_BEFORE_FIRST_REQUEST",
            "candidate": self.candidate, "run_id": int(self.run_id), "attempt": 1,
            "source_parent": d["expected_source_parent"], "retry_budget": 0,
            "protocol": PROTOCOL, "contract": self.contract_pin,
            "subject_calls": 0, "refs_allowed": False})
        self.token = os.environ.get("COHORT_RESULT_TOKEN", "")
        need(self.token and "\n" not in self.token and "\r" not in self.token,
             "PUBLISHER_TOKEN_REQUIRED")
        self.opener = urllib.request.build_opener(NoRedirect())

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

    def run(self):
        import_root = Path("/tmp/p196_original196_finite_data_resource_options_compile0003_snapshot_import")
        from snapshot_export import import_snapshot
        save(self.evidence / "snapshot_copy_intent.json", {
            "binding": self.snapshot_binding, "artifact": self.artifact,
            "Root_copy_reservation": self.copy_reservation, "attempts_closed_before_import": True,
            "retry_budget": 0, "subject_calls": 0})
        def copy_deadline(_signum, _frame):
            raise TimeoutError("SNAPSHOT_COPY_DEADLINE")
        previous_alarm = signal.signal(signal.SIGALRM, copy_deadline)
        signal.setitimer(signal.ITIMER_REAL, 900)
        try:
            self.import_receipt = import_snapshot(self.snapshot_binding, self.artifact, import_root, self.token)
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, previous_alarm)
        need(self.import_receipt["status"] == "COMPLETE_OPAQUE_BYTE_CUSTODY_NO_PROOF_ACCEPTANCE" and
             self.import_receipt["binding"] == self.snapshot_binding and
             self.import_receipt["attempted_GETs"] == {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1},
             "EXACT_COMPLETE_SNAPSHOT_IMPORT")
        raw_snapshot = read(import_root / "subject_snapshot_manifest.json",
                            self.import_receipt["snapshot_manifest"], MAX_MANIFEST)
        save(self.evidence / "snapshot_import_receipt.json", self.import_receipt)
        self.deadline = time.monotonic() + 900
        source = self.api("GET", "/git/commits/" + self.candidate)
        need(source["sha"] == self.candidate and
             [x["sha"] for x in source["parents"]] == [self.dispatch["expected_source_parent"]],
             "ACTUAL_RESULT_PARENT")
        self.target_absent(source["tree"]["sha"])
        original_roots = [("work", WORK),
                          ("wrapper", Path("/home/runner/work/p196-algorithm/p196-algorithm") / PACKAGE / "execution_evidence/subject"),
                          ("restoration", Path("/workspace/scratch/41adaf5a294f/original196_finite_data_resource_options_external_restore_0003/evidence"))]
        rows = []
        root_inventory = []
        for label, original in original_roots:
            root = import_root / "materialized" / label
            need(self.import_receipt["logical_roots"][label] == str(root), "EXACT_IMPORTED_LOGICAL_ROOT")
            present = root.exists()
            available = inventory(root) if present else []
            root_inventory.append({"label": label, "path": str(original), "present": present,
                                   "materialized_path": str(root), "file_count": len(available)})
            for row in available:
                rows.append({**row, "path": label + "/" + row["path"],
                             "absolute": str(at(root, row["path"]))})
        need(len(rows) == self.import_receipt["files"] and
             sum(r["bytes"] for r in rows) == self.import_receipt["payload_bytes"],
             "COMPLETE_IMPORTED_PAYLOAD_COUNTS")
        snapshot_rows = parse(raw_snapshot)["files"]
        expected_files = sorted(
            [{"path": r["member"], "bytes": r["bytes"], "sha256": r["sha256"],
              "git_blob": r["computed_git_blob"]} for r in snapshot_rows],
            key=lambda r: r["path"])
        observed_files = sorted(
            [{k: r[k] for k in ("path", "bytes", "sha256", "git_blob")} for r in rows],
            key=lambda r: r["path"])
        need(observed_files == expected_files, "EXACT_IMPORTED_FILE_MAP_BEFORE_GIT_PARTS")
        need(rows and len(rows) <= MAX_FILES and
             sum(x["bytes"] for x in rows) <= MAX_TOTAL, "AVAILABLE_CUSTODY_BOUND")
        files, cache = self.capture_parts(rows)
        save(self.evidence / "captured_file_map.json", {"files": files, "subject_calls": 0})
        for git in sorted(cache):
            item = cache[git]
            raw = read(Path(item["local_path"]), item, PART_BYTES)
            response = self.api("POST", "/git/blobs",
                                {"content": base64.b64encode(raw).decode("ascii"), "encoding": "base64"})
            need(response["sha"] == git, "PUBLISHED_PART_GIT_IDENTITY")
        actual = {"candidate": self.candidate, "run_id": int(self.run_id),
                  "attempt": 1, "event": "push", "branch": self.dispatch["branch"],
                  "workflow_path": self.dispatch["workflow_path"], "job_name": "finite-stages",
                  "numeric_job_id": None, "provider_metadata_binding_pending": True}
        manifest = {
            "schema": "p196.original196_finite_data_resource_options_compile0003.published_result_manifest.v1", "protocol": PROTOCOL,
            "status": "EXACT_AVAILABLE_CUSTODY_BYTES_COPIED_PENDING_INDEPENDENT_REVIEW",
            "scope_id": SCOPE, "actual": actual,
            "source_parent": self.dispatch["expected_source_parent"],
            "source_control_index": self.dispatch["control_index"],
            "source_plan": self.plan_pin, "stage_manifest": self.stages_pin,
            "publication_contract": self.contract_pin, "result_prefix": RESULT_PREFIX,
            "files": files, "file_count": len(files), "root_inventory": root_inventory,
            "complete_available_directory_inventory": True,
            "total_bytes": sum(x["bytes"] for x in rows), "unique_part_blobs": len(cache),
            "part_bytes": PART_BYTES, "maximum_files": MAX_FILES, "maximum_total_bytes": MAX_TOTAL,
            "stage_order": [{"ordinal": s["ordinal"], "module": s["module"], "source": s["source"]}
                            for s in self.stage_manifest["stages"]],
            "custody_root": str(WORK / "custody"),
            "whole_work_artifact_root": str(WORK),
            "complete_work_root_included": True,
            "snapshot_import": self.import_receipt,
            "snapshot_manifest_raw_utf8": raw_snapshot.decode("utf-8", errors="strict"),
            "subject_snapshot_manifest": self.import_receipt["snapshot_manifest"],
            "export_job_name": "publish-custody",
            "export_numeric_job_id": None,
            "Root_copy_reservation": self.copy_reservation,
            "Root_publication_reservation": self.publication_reservation,
            "oversize_or_missing_subject_outputs_never_accepted": True,
            "full_object_git_custody_only_when_single_actual_blob": True,
            "semantic_stage_result_inferred": False, "Root_FULL": False,
            "subject_calls_by_publisher": 0, "archive_acquisitions": 1,
            "artifact_metadata_GETs": 1, "signed_body_GETs": 1, "ref_mutations": 0,
            "old_scopes_reentered": False}
        raw = encode(manifest)
        need(len(raw) <= MAX_MANIFEST, "RESULT_MANIFEST_BOUND")
        identity = write_new(self.evidence / "result_manifest.json", raw)
        result = self.api("POST", "/git/blobs",
                          {"content": raw.decode("utf-8"), "encoding": "utf-8"})
        need(result["sha"] == identity["git_blob"], "MANIFEST_GIT_IDENTITY")
        entries = [{"path": RESULT_PREFIX + "/parts/" + git + ".raw",
                    "mode": "100644", "type": "blob", "sha": git} for git in sorted(cache)]
        entries.append({"path": RESULT_PREFIX + "/result_manifest.json",
                        "mode": "100644", "type": "blob", "sha": identity["git_blob"]})
        tree = self.api("POST", "/git/trees", {"base_tree": source["tree"]["sha"], "tree": entries})
        need(HEX40.fullmatch(tree["sha"]), "RESULT_TREE_IDENTITY")
        commit = self.api("POST", "/git/commits", {
            "message": "Preserve finite-tail cohort raw stage custody; independent acceptance pending",
            "tree": tree["sha"], "parents": [self.candidate]})
        need(HEX40.fullmatch(commit["sha"]) and commit["tree"]["sha"] == tree["sha"] and
             [x["sha"] for x in commit["parents"]] == [self.candidate], "RESULT_COMMIT_IDENTITY")
        self.commit = commit["sha"]
        receipt = {"kind": "ORIGINAL196_FINITE_DATA_RESOURCE_OPTIONS_COMPILE0003_RESULT_POINTER", "protocol": PROTOCOL,
                   "status": "IMMUTABLE_RESULT_CREATED_READBACK_PENDING",
                   "actual": actual, "commit": self.commit, "tree": tree["sha"],
                   "parent": self.candidate, "prefix": RESULT_PREFIX, "manifest": identity,
                   "calls": self.calls, "subject_calls": 0, "Root_FULL": False}
        save(self.evidence / "publication_receipt.json", receipt)
        line = json.dumps(receipt, separators=(",", ":"), ensure_ascii=True)
        need(len(line.encode()) <= 8192, "COMPACT_POINTER_BOUND")
        print(line, flush=True)
        return 0

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", required=True)
    parser.add_argument("--dispatch", required=True)
    parser.add_argument("--dispatch-sha256", required=True)
    parser.add_argument("--artifact-id", type=int, required=True)
    parser.add_argument("--artifact-name", required=True)
    parser.add_argument("--artifact-sha256", required=True)
    parser.add_argument("--manifest-bytes", type=int, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--manifest-computed-git", required=True)
    args = parser.parse_args()
    digest = args.artifact_sha256
    if digest.startswith("sha256:"):
        digest = digest[7:]
    artifact = {"id": args.artifact_id, "name": args.artifact_name, "bytes": None, "sha256": digest,
                "snapshot_manifest": {"bytes": args.manifest_bytes, "sha256": args.manifest_sha256,
                                      "computed_git_blob": args.manifest_computed_git}}
    publisher = None
    try:
        publisher = Publisher(args.package, args.dispatch, args.dispatch_sha256, artifact)
        return publisher.run()
    except BaseException as error:
        receipt = {"kind": "ORIGINAL196_FINITE_DATA_RESOURCE_OPTIONS_COMPILE0003_RESULT_POINTER", "protocol": PROTOCOL,
                   "status": "PUBLICATION_INCOMPLETE_OR_UNKNOWN_CLOSED_NO_RETRY",
                   "error_class": type(error).__name__,
                   "known_commit": None if publisher is None else publisher.commit,
                   "subject_calls": 0, "Root_FULL": False,
                   "always_artifact_required": True}
        if publisher is not None:
            try:
                save(publisher.evidence / "publication_failure.json", receipt)
            except BaseException:
                pass
        print(json.dumps(receipt, separators=(",", ":")), flush=True)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
