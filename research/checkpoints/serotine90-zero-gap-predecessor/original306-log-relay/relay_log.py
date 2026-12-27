#!/usr/bin/env python3
"""One completed-job log relay. No archive, native, cancellation, or Git-ref operation."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request

SPEC_GIT = "6ddc84562cf1c8231c3073d01a02f86b2239bb30"
REPOSITORY = "taco-jpg/p196-algorithm"


class Rejected(Exception):
    pass


def need(ok, message):
    if not ok:
        raise Rejected(message)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "computed_git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    need(type(row) is dict and type(row.get("bytes")) is int and row["bytes"] >= 0, "Invalid byte record")
    sha, git = row.get("sha256"), row.get("computed_git_blob", row.get("git_blob"))
    need(type(sha) is str and re.fullmatch("[0-9a-f]{64}", sha)
         and type(git) is str and re.fullmatch("[0-9a-f]{40}", git), "Incomplete byte identity")
    if "git_blob" in row and "computed_git_blob" in row:
        need(row["git_blob"] == row["computed_git_blob"], "Conflicting Git identities")
    return {"bytes": row["bytes"], "sha256": sha, "computed_git_blob": git}


def parse(raw):
    def pairs(items):
        answer = {}
        for key, value in items:
            need(key not in answer, "Duplicate JSON key")
            answer[key] = value
        return answer
    def bad(_):
        raise Rejected("Nonfinite JSON")
    return json.loads(raw.decode("utf-8", errors="strict"), object_pairs_hook=pairs, parse_constant=bad)


def rel(name):
    need(type(name) is str and name and "\0" not in name and "\\" not in name
         and ":" not in name and not name.startswith("/"), "Unsafe relative path")
    p = PurePosixPath(name)
    need(str(p) == name and all(x not in ("", ".", "..") for x in name.split("/")), "Unsafe path component")
    return p


def safe_error(error):
    return {"type": type(error).__name__,
            "message": str(error) if isinstance(error, Rejected) else "See retained raw receipts; external exception text withheld."}


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Relay:
    def __init__(self):
        self.started, self.finalizing, self.authorized = time.monotonic(), False, False
        self.out = Path(os.environ["RUNNER_TEMP"]).resolve() / "p196-original306-log-relay-evidence"
        self.out.mkdir(mode=0o700, exist_ok=False)
        self.workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
        self.counts = {"fresh_attempt_jobs": 0, "job_log_endpoint": 0, "log_storage_transfer": 0,
                       "blob_create": 0, "blob_readback": 0, "issue_comment": 0}
        self.publications, self.errors, self.member_results, self.summaries = {}, [], {}, {}
        self.log_complete, self.metadata_verified = False, False
        self.token = None
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.save_json("receipts/start.json", {"source_commit": os.environ.get("GITHUB_SHA"),
            "run_id": os.environ.get("GITHUB_RUN_ID"), "native_execution": False,
            "archive_requests": 0, "ref_mutations": 0})
        self.persist()

    def remaining(self):
        limit = 350 if self.finalizing else 320
        left = limit - (time.monotonic() - self.started)
        need(left > 0, "Relay wall-clock budget expired")
        return left

    def save(self, name, raw):
        path = self.out / rel(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        temporary = path.with_name(path.name + ".writing")
        with temporary.open("wb") as stream:
            stream.write(raw)
            stream.flush()
        os.replace(temporary, path)
        return identity(raw)

    def save_json(self, name, value):
        return self.save(name, (json.dumps(value, sort_keys=True, indent=2) + "\n").encode())

    def persist(self):
        self.save_json("receipts/request-counts.json", {"counts": self.counts,
            "prior_root_tool_calls": 2, "prior_root_received_bytes": 0,
            "prior_underlying_provider_attempts": "UNKNOWN",
            "archive_requests": 0, "cancellation_requests": 0, "native_processes": 0, "ref_mutations": 0})

    def preflight(self):
        raw = Path(__file__).with_name("relay-spec.json").read_bytes()
        need(identity(raw)["computed_git_blob"] == SPEC_GIT, "Wrong frozen relay spec")
        self.spec, self.limits = parse(raw), parse(raw)["limits"]
        need(self.spec["repository"] == REPOSITORY and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
             and os.environ.get("GITHUB_REF") == "refs/heads/" + self.spec["branch"]
             and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Wrong repository, branch or attempt")
        w = self.spec["workflow"]
        activation_raw = (self.workspace / rel(w["activation_path"])).read_bytes()
        activation, own = parse(activation_raw), Path(__file__).read_bytes()
        need(activation["state"] == "ROOT_BOUND_FOR_COMPLETED306_LOG_RELAY"
             and activation["allow_issue505_recovery_comment"] is True
             and activation["spec_git_blob"] == SPEC_GIT
             and activation["controller_git_blob"] == identity(own)["computed_git_blob"],
             "Inactive or mismatched relay activation")
        for key in ("base_commit", "root_review", "fresh_log_clearance"):
            need(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}", activation[key]),
                 "Missing exact Root activation authority")
        workflow = (self.workspace / rel(w["active_path"])).read_bytes()
        need(identity(workflow)["computed_git_blob"] == activation["workflow_git_blob"], "Wrong active workflow")
        def git(*args):
            result = subprocess.run(["git", "-C", str(self.workspace), *args], check=True,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=min(5, self.remaining()))
            need(len(result.stdout) <= 16384 and len(result.stderr) <= 16384, "Unbounded local Git output")
            return result.stdout.decode("utf-8", errors="strict").strip()
        need(git("rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
             and git("rev-parse", "HEAD^") == activation["base_commit"], "Wrong current source or immediate clean base")
        changed = set(filter(None, git("diff", "--name-only", "-z", activation["base_commit"], "HEAD").split("\0")))
        need(changed == {w["active_path"], w["activation_path"]}, "Activation changes more than its two exact paths")
        for name, body in (("relay-spec.json", raw), ("relay_log.py", own),
                           ("workflow.yml", workflow), ("run-activation.json", activation_raw)):
            self.save("source/" + name, body)
        self.token = os.environ.get("LOG_RELAY_TOKEN")
        need(type(self.token) is str and self.token, "Missing relay workflow token")
        self.authorized = True

    def api(self, kind, path, method="GET", body=None, cap=None):
        need(self.authorized, "Relay is not activated")
        self.remaining()
        old = self.spec["old_run"]
        fixed = {
            "fresh_attempt_jobs": ("GET", "/actions/runs/" + str(old["run_id"]) + "/attempts/1/jobs?per_page=100", 1),
            "job_log_endpoint": ("GET", "/actions/jobs/" + str(old["job_id"]) + "/logs", 1),
            "issue_comment": ("POST", "/issues/505/comments", 1)}
        if kind in fixed:
            expected_method, expected_path, limit = fixed[kind]
            need((method, path) == (expected_method, expected_path), "Unapproved fixed API route")
        elif kind == "blob_create":
            need((method, path) == ("POST", "/git/blobs"), "Unapproved Git write")
            limit = self.limits["blob_creates"]
        elif kind == "blob_readback":
            need(method == "GET" and re.fullmatch("/git/blobs/[0-9a-f]{40}", path), "Unapproved Git readback")
            limit = self.limits["blob_readbacks"]
        else:
            raise Rejected("Unapproved API operation")
        need(self.counts[kind] < limit, "API operation cap reached")
        if kind == "job_log_endpoint":
            need(self.metadata_verified, "Completed exact-job metadata must precede the one log request")
        self.counts[kind] += 1
        self.persist()
        stem = "receipts/api-" + kind + "-" + str(self.counts[kind])
        self.save_json(stem + ".intent.json", {"path": path, "method": method, "response_received": False})
        request = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + path,
            data=body, method=method, headers={"Authorization": "Bearer " + self.token,
            "Accept": "application/vnd.github+json", "Content-Type": "application/json",
            "Accept-Encoding": "identity", "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "p196-completed306-log-relay"})
        try:
            response = self.opener.open(request, timeout=min(self.limits["http_seconds"], self.remaining()))
        except urllib.error.HTTPError as error:
            response = error
        if kind == "job_log_endpoint":
            return response
        with response:
            status = response.code
            raw = response.read((cap or self.limits["metadata_bytes"]) + 1)
        need(len(raw) <= (cap or self.limits["metadata_bytes"]), "API response exceeds its bound")
        self.save_json(stem + ".result.json", {"status": status, "body_record": identity(raw)})
        return status, raw

    def fresh_job(self):
        old = self.spec["old_run"]
        code, raw = self.api("fresh_attempt_jobs",
            "/actions/runs/" + str(old["run_id"]) + "/attempts/1/jobs?per_page=100")
        self.save("metadata/attempt1-jobs.original.json", raw)
        need(code == 200, "Fresh exact-attempt jobs metadata unavailable")
        data = parse(raw)
        need(data["total_count"] == len(data["jobs"]) == 1, "Unexpected job count for the selected attempt")
        job = data["jobs"][0]
        expected = {"id": old["job_id"], "run_id": old["run_id"], "run_attempt": 1,
            "head_sha": old["head_sha"], "head_branch": self.spec["branch"],
            "workflow_name": old["workflow_name"], "name": old["job_name"],
            "status": "completed", "conclusion": "failure", "completed_at": old["completed_at"]}
        need(all(job.get(key) == value for key, value in expected.items()),
             "Fresh job is not the exact completed original306 attempt")
        self.metadata_verified = True
        self.save_json("receipts/terminal-job-verified.json", {"expected": expected, "raw_record": identity(raw)})

    def download_log(self):
        response = self.api("job_log_endpoint", "/actions/jobs/" + str(self.spec["old_run"]["job_id"]) + "/logs")
        code = response.code
        self.save_json("receipts/job-log-endpoint.json", {"status": code, "signed_url_saved": False})
        if code == 302:
            url = response.headers.get("Location")
            response.close()
            need(type(url) is str, "Job log redirect is missing")
            parts = urllib.parse.urlsplit(url)
            need(parts.scheme == "https" and parts.hostname is not None
                 and parts.username is None and parts.password is None and not parts.fragment
                 and parts.port in (None, 443)
                 and (parts.hostname.endswith(".blob.core.windows.net")
                      or parts.hostname.endswith(".githubusercontent.com")
                      or parts.hostname.endswith(".amazonaws.com")), "Unsafe log storage redirect")
            need(self.counts["log_storage_transfer"] == 0, "Log storage transfer was already attempted")
            self.counts["log_storage_transfer"] = 1
            self.persist()
            request = urllib.request.Request(url, headers={"Accept-Encoding": "identity",
                                                   "User-Agent": "p196-completed306-log-relay"})
            response = self.opener.open(request, timeout=min(self.limits["http_seconds"], self.remaining()))
        else:
            if code != 200:
                response.close()
                raise Rejected("One original-job log endpoint request failed")
        path = self.out / "original306-job.log.partial"
        length = 0
        with response:
            need(response.code == 200 and response.headers.get("Content-Encoding") in (None, "", "identity"),
                 "Unexpected log response status or encoding")
            header = response.headers.get("Content-Length")
            need(header is None or re.fullmatch("[0-9]+", header), "Malformed log content length")
            declared = None if header is None else int(header)
            cap = self.limits["log_bytes"]
            target = cap if declared is None else min(cap, declared)
            self.save_json("receipts/log-response.json", {"status": response.code,
                           "declared_bytes": declared, "cap_bytes": cap,
                           "authorization_forwarded_to_storage": False})
            with path.open("xb") as output:
                while length < target:
                    self.remaining()
                    block = response.read(min(65536, target - length))
                    if not block:
                        self.log_complete = declared is None or length == declared
                        break
                    output.write(block)
                    output.flush()
                    length += len(block)
                    self.save_json("receipts/log-progress.json", {"received_bytes": length,
                                   "declared_bytes": declared, "complete": False})
                else:
                    self.log_complete = declared is not None and declared <= cap and length == declared
        if self.log_complete:
            os.replace(path, self.out / "original306-job.log")
        self.save_json("receipts/log-completion.json", {"received_bytes": length,
                       "complete": self.log_complete, "declared_bytes": declared,
                       "status": "WHOLE_JOB_LOG_RECEIVED" if self.log_complete else "BOUNDED_PARTIAL_JOB_LOG"})
        need(self.log_complete, "Log response was truncated or exceeded the24MiB bound")

    def publish(self, name, raw):
        self.remaining()
        need(len(raw) <= self.limits["log_bytes"] and self.token.encode() not in raw,
             "Blob exceeds the bound or contains the current token")
        record = identity(raw)
        key = record["computed_git_blob"]
        result = {"record": record, "status": "NOT_CONFIRMED", "create_response": None, "readback": None}
        self.publications[name] = result
        self.save_json("receipts/publications.json", self.publications)
        try:
            body = json.dumps({"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}).encode()
            code, answer = self.api("blob_create", "/git/blobs", "POST", body)
            self.save("git/" + key + ".create-response.json", answer)
            parsed = parse(answer)
            need(code == 201 and parsed.get("sha") == key, "Git blob creation did not confirm the exact identity")
            result["create_response"] = {"status": code, "record": identity(answer), "sha": parsed["sha"]}
        except BaseException as error:
            result["create_error"] = safe_error(error)
        try:
            code, answer = self.api("blob_readback", "/git/blobs/" + key,
                                    cap=self.limits["readback_json_bytes"])
            parsed = parse(answer)
            need(code == 200 and parsed.get("sha") == key and parsed.get("encoding") == "base64"
                 and parsed.get("size") == len(raw), "Git blob readback metadata differs")
            encoded = parsed["content"].replace("\n", "").replace("\r", "")
            decoded = base64.b64decode(encoded, validate=True)
            need(decoded == raw and identity(decoded) == record, "Git blob complete readback differs")
            result["readback"] = {"response_record": identity(answer), "decoded_record": identity(decoded)}
            result["status"] = "EXACT_READBACK" if result["create_response"] else "EXACT_READBACK_CREATE_OUTCOME_UNCONFIRMED"
        except BaseException as error:
            result["readback_error"] = safe_error(error)
        self.save_json("receipts/publications.json", self.publications)
        return result

    def decode_log(self, log):
        groups, bad, decoded = {}, set(), {}
        markers = ["ORIGINAL302_RAW_CHUNK"] + self.spec["summary_markers"]
        for line in log.splitlines():
            self.remaining()
            for marker in markers:
                tag = (marker + " ").encode()
                at = line.find(tag)
                if at < 0:
                    continue
                prefix = line[:at].strip()
                if prefix.startswith(b"\xef\xbb\xbf"):
                    prefix = prefix[3:].strip()
                if prefix and not re.fullmatch(rb"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z", prefix):
                    continue
                raw = line[at+len(tag):]
                row = None
                try:
                    need(len(raw) <= (self.limits["chunk_line_bytes"] if marker == markers[0]
                                      else self.limits["summary_bytes"]), "Export line exceeds its bound")
                    row = parse(raw)
                    if marker != markers[0]:
                        entries = self.summaries.setdefault(marker, [])
                        need(len(entries) < self.limits["summary_instances_per_kind"], "Duplicate summary limit")
                        name = "summaries/" + marker + "-" + str(len(entries)+1) + ".original.json"
                        self.save(name, raw)
                        entries.append({"name": name, "record": identity(raw), "value": row})
                        continue
                    name = row["member"]
                    if name not in self.spec["selected_members"]:
                        continue
                    rel(name)
                    need(row["schema"] == self.spec["chunk_schema"], "Wrong raw chunk schema")
                    whole, chunk_record = pin(row["whole_record"]), pin(row["chunk_record"])
                    need(whole["bytes"] <= self.limits["selected_file_bytes"], "Selected exported member too large")
                    width = self.spec["chunk_raw_bytes"]
                    parts = max(1, (whole["bytes"] + width - 1) // width)
                    need(type(row["part"]) is int and type(row["parts"]) is int
                         and type(row["offset"]) is int and row["parts"] == parts
                         and 1 <= row["part"] <= parts and row["offset"] == (row["part"]-1)*width,
                         "Chunk part or offset differs")
                    encoded = row["base64"]
                    need(type(encoded) is str, "Chunk base64 is not a string")
                    block = base64.b64decode(encoded, validate=True)
                    need(base64.b64encode(block).decode("ascii") == encoded
                         and len(block) == min(width, whole["bytes"]-row["offset"])
                         and identity(block) == chunk_record, "Chunk bytes or identity differ")
                    group = groups.setdefault(name, {"record": whole, "parts": parts, "blocks": {}})
                    need(group["record"] == whole and group["parts"] == parts
                         and row["part"] not in group["blocks"], "Duplicate or inconsistent file chunk")
                    group["blocks"][row["part"]] = block
                except BaseException as error:
                    if marker == markers[0] and "row" in locals() and type(row) is dict:
                        if row.get("member") in self.spec["selected_members"]:
                            bad.add(row["member"])
                    self.errors.append({"phase": "raw_chunk_or_summary", "marker": marker, **safe_error(error)})
        total = 0
        for name in self.spec["selected_members"]:
            group = groups.get(name)
            if name in bad or not group or set(group["blocks"]) != set(range(1, group["parts"]+1)):
                self.member_results[name] = {"status": "MISSING_INCOMPLETE_OR_REJECTED", "source": "original306 job log"}
                continue
            raw = b"".join(group["blocks"][i] for i in range(1, group["parts"]+1))
            need(identity(raw) == group["record"], "Complete raw file identity differs")
            total += len(raw)
            need(total <= self.limits["selected_total_bytes"], "Selected reconstructed total exceeds its cap")
            if name in self.spec["fixed_member_pins"]:
                if identity(raw) != pin(self.spec["fixed_member_pins"][name]):
                    self.member_results[name] = {"status": "REJECTED_FIXED_PIN_MISMATCH", "record": identity(raw)}
                    continue
            self.save("decoded/" + name, raw)
            decoded[name] = raw
            self.member_results[name] = {"status": "COMPLETE_HASH_CHECKED_LOG_CHUNKS",
                                         "record": identity(raw), "authentication": "LOGGED_CHUNKS_ONLY"}
        binding_name = self.spec["original_binding"]["member"]
        binding = None
        if binding_name in decoded:
            candidate = parse(decoded[binding_name])
            need(identity(decoded[binding_name]) == pin(self.spec["original_binding"])
                 and candidate["schema"] == self.spec["original_binding"]["schema"]
                 and candidate["source_commit"] == self.spec["original_source"]
                 and str(candidate["run_id"]) == str(self.spec["original_run"])
                 and str(candidate["attempt"]) == "1", "Pinned original binding metadata differs")
            binding = candidate
        for name, raw in decoded.items():
            mode = "LOGGED_CHUNKS_ONLY"
            if name in self.spec["fixed_member_pins"]:
                mode = "INDEPENDENT_FIXED_PIN"
            if binding is not None and name != binding_name:
                need(name in binding["files"] and identity(raw) == pin(binding["files"][name]),
                     "Reconstructed member differs from the pinned original binding")
                mode = "PINNED_ORIGINAL_BINDING"
            self.member_results[name]["authentication"] = mode
            self.publish("selected/" + name, raw)
        for entries in self.summaries.values():
            for row in entries:
                self.publish(row["name"], (self.out / rel(row["name"])).read_bytes())

    def perform(self):
        try:
            self.fresh_job()
            self.download_log()
        except BaseException as error:
            self.errors.append({"phase": "fresh_metadata_or_log", **safe_error(error)})
        log_path = self.out / ("original306-job.log" if self.log_complete else "original306-job.log.partial")
        if log_path.is_file():
            raw = log_path.read_bytes()
            self.publish(log_path.name, raw)
            try:
                self.decode_log(raw)
            except BaseException as error:
                self.errors.append({"phase": "decode", **safe_error(error)})
        metadata = self.out / "metadata/attempt1-jobs.original.json"
        if metadata.is_file():
            self.publish("metadata/attempt1-jobs.original.json", metadata.read_bytes())

    def finish(self):
        self.finalizing = True
        selected_ok = all(self.member_results.get(name, {}).get("authentication")
                          in ("INDEPENDENT_FIXED_PIN", "PINNED_ORIGINAL_BINDING")
                          for name in self.spec["selected_members"])
        published_ok = all(self.publications.get("selected/" + name, {}).get("status", "").startswith("EXACT_READBACK")
                           for name in self.spec["selected_members"])
        whole_key = "original306-job.log" if self.log_complete else "original306-job.log.partial"
        whole_ok = self.publications.get(whole_key, {}).get("status", "").startswith("EXACT_READBACK")
        status = ("WHOLE_LOG_AND_ALL_SELECTED_RAW_BYTES_CONFIRMED"
                  if self.metadata_verified and self.log_complete and whole_ok and selected_ok and published_ok
                  else "HONEST_PARTIAL_LOG_OR_SELECTED_RAW_RECOVERY")
        result = {"schema": "p196-original306-log-relay-result-v1", "status": status,
            "original306": self.spec["old_run"], "fresh_metadata_verified": self.metadata_verified,
            "whole_log_complete": self.log_complete, "whole_log_publication": self.publications.get(whole_key),
            "members": self.member_results, "summaries": self.summaries,
            "publications": self.publications.copy(), "errors": self.errors,
            "counts": self.counts.copy(), "lineage": self.spec["lineage"],
            "native_execution": False, "runtime_intake": False, "archive_requests": 0,
            "mathematical_acceptance": False, "ref_mutations": 0}
        self.save_json("recovery-result.json", result)
        publication = self.publish("recovery-result.json", (self.out / "recovery-result.json").read_bytes())
        lines = ["## Original306 completed-job log recovery", "",
            "Source: 8445c9ee93a6a9a60a0f672fe8fac4637aade881; run 52030181685; job 160874489354; attempt 1.",
            "Classification: " + status + ".",
            "Only complete Git readbacks below are published identities. Missing or rejected raw members remain explicit.",
            "", "| Raw record | Git blob | Bytes |", "|---|---|---:|"]
        for name, row in self.publications.items():
            if row["status"].startswith("EXACT_READBACK"):
                rec = row["record"]
                lines.append("| " + name + " | " + rec["computed_git_blob"] + " | " + str(rec["bytes"]) + " |")
        lines += ["", "Actual captured summaries:"]
        for marker in self.spec["summary_markers"]:
            entries = self.summaries.get(marker, [])
            if not entries:
                lines.append("- " + marker + ": absent from the received log; no cause is inferred.")
            for entry in entries:
                value = entry["value"]
                keys = ("type", "message") if marker.endswith("FAILURE") else (
                    "status", "files", "unverified", "custody_errors", "whole_original302_verified",
                    "current_request_counts", "prior_connector_requests", "native_acceptance")
                summary = {k: value[k] for k in keys if k in value} if type(value) is dict else {}
                text = json.dumps(summary, sort_keys=True, separators=(",", ":"))
                if "https://" in text or "http://" in text or self.token in text or len(text) > 2500:
                    text = "Exact summary is retained in its raw Git blob; text omitted from this bounded comment."
                lines.append("- " + marker + ": " + text)
        missing = [name for name in self.spec["selected_members"]
                   if self.member_results.get(name, {}).get("authentication") not in
                      ("INDEPENDENT_FIXED_PIN", "PINNED_ORIGINAL_BINDING")]
        lines += ["", "Missing or not independently authenticated: " + (", ".join(missing) if missing else "none") + ".",
            "Prior Root log tools: two calls, zero delivered bytes; underlying provider attempts unknown.",
            "This relay: one new direct job-log endpoint at most; no original302/306 archive request, native execution, acceptance, cancellation, or ref mutation."]
        comment = "\n".join(lines) + "\n"
        need(len(comment.encode()) <= self.limits["comment_bytes"] and self.token not in comment,
             "Recovery comment exceeds its bound or contains a token")
        self.save("recovery-comment.md", comment.encode())
        code, raw = self.api("issue_comment", "/issues/505/comments", "POST",
                            json.dumps({"body": comment}).encode())
        self.save("receipts/issue505-comment-response.original.json", raw)
        row = parse(raw)
        need(code == 201 and row.get("body") == comment and type(row.get("id")) is int,
             "The sole recovery-comment attempt was not confirmed")
        self.save_json("receipts/relay-finished.json", {"status": status,
                       "recovery_result": publication, "issue_comment_id": row["id"], "counts": self.counts})
        print("ORIGINAL306_LOG_RELAY " + json.dumps({"status": status,
              "recovery_result_git": publication["record"]["computed_git_blob"],
              "recovery_result_readback": publication["status"],
              "issue505_comment_id": row["id"], "counts": self.counts}, sort_keys=True), flush=True)


def main():
    def interrupted(_signum, _frame):
        raise Rejected("Hard OS timeout termination received")
    signal.signal(signal.SIGTERM, interrupted)
    relay = Relay()
    try:
        relay.preflight()
        relay.perform()
    except BaseException as error:
        relay.errors.append({"phase": "relay", **safe_error(error)})
    finally:
        if relay.authorized:
            try:
                relay.finish()
            except BaseException as error:
                relay.errors.append({"phase": "final_publication_or_comment", **safe_error(error)})
        relay.save_json("receipts/final-local-status.json", {"errors": relay.errors,
            "counts": relay.counts, "whole_log_complete": relay.log_complete,
            "publications": relay.publications, "archive_requests": 0, "native_execution": False})
    if not relay.log_complete or relay.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
