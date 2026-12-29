#!/usr/bin/env python3
"""One-attempt immutable Git-blob publisher; no subprocess or ref operations."""
import argparse
import base64
import datetime as dt
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import resource
import signal
import ssl
import stat
import sys
import time

REPO = "taco-jpg/p196-algorithm"
BRANCH = "maintenance/subject-migration-chained-progress-fixtures301"
PARENT = "1f1939907a2da3fd91bcda1b6eea56559753484d"
FENCES = {"assembly": 29, "transport": 31, "organization": 35}
MIB = 1048576
ENDPOINT = "/repos/taco-jpg/p196-algorithm/git/blobs"
DEADLINE = None
LOG_BYTES = 0

def need(ok, message):
    if not ok:
        raise ValueError(message)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def triple(value):
    need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}, "Exact pin fields")
    need(type(value["bytes"]) is int and 0 <= value["bytes"] <= 64 * MIB, "Exact pin size")
    need(re.fullmatch("[0-9a-f]{64}", value["sha256"]) is not None, "SHA256")
    need(re.fullmatch("[0-9a-f]{40}", value["git_blob"]) is not None, "Git blob")
    return value

def pairs(items):
    out = {}
    for key, value in items:
        need(key not in out, "Duplicate JSON key")
        out[key] = value
    return out

def parsed(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))

def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()

def clean_path(path):
    path = Path(os.path.abspath(path))
    for item in (path, *path.parents):
        if item.exists() or item.is_symlink():
            need(not stat.S_ISLNK(item.lstat().st_mode), "Symlink path component")
    return path

def read_file(path, maximum, expected=None):
    path = clean_path(path)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1, "Single-link regular input")
        need(before.st_size <= maximum, "Input size bound")
        raw = bytearray()
        while True:
            block = os.read(fd, min(65536, maximum + 1 - len(raw)))
            if not block:
                break
            raw.extend(block)
            need(len(raw) <= maximum, "Input overflow")
        after = os.fstat(fd)
        fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns", "st_nlink", "st_mode")
        need(all(getattr(before, k) == getattr(after, k) for k in fields), "Input changed while read")
        need(len(raw) == before.st_size, "Complete input")
    finally:
        os.close(fd)
    raw = bytes(raw)
    if expected is not None:
        need(pin(raw) == triple(expected), "Whole input identity")
    return raw

def write_new(path, raw, maximum=MIB):
    need(len(raw) <= maximum, "Output size bound")
    path = clean_path(path)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as out:
            out.write(raw)
            out.flush()
            os.fsync(fd)
        need(os.fstat(fd).st_nlink == 1, "Exclusive output link")
    finally:
        os.close(fd)
    return pin(raw)

def clock():
    return dt.datetime.now(dt.timezone.utc).isoformat()



def emit(value):
    global LOG_BYTES
    raw = encoded(value)
    need(LOG_BYTES + len(raw) <= MIB, "Publisher complete stdout bound")
    sys.stdout.buffer.write(raw)
    sys.stdout.buffer.flush()
    LOG_BYTES += len(raw)

def expired(signum, frame):
    if DEADLINE is not None and time.monotonic() >= DEADLINE:
        raise SystemExit("Publisher wall bound")
    raise TimeoutError("One HTTP request wall bound")


def authenticate(controller, manifest):
    names = ("SOURCE", "INPUT", "AUTHORITY")
    pins, raw = {}, {}
    for name in names:
        literal = os.environ["P196_" + name + "_PIN"]
        pins[name] = triple(parsed(literal.encode()))
        need(json.dumps(pins[name], sort_keys=True, separators=(",", ":")) == literal,
             "Canonical current control pin")
        raw[name] = read_file(controller / ("control/Root-" + name + ".json"), 65536, pins[name])
    source, inputs, grant = (parsed(raw[n]) for n in names)
    mpin = pin(read_file(controller / "control/manifest.json", 131072))
    need(mpin == triple(parsed(os.environ["P196_MANIFEST_PIN"].encode())), "Publisher manifest")
    need(source["schema"] == "p196.chained-progress-source-fixtures.Root-SOURCE.v1" and
         inputs["schema"] == "p196.chained-progress-source-fixtures.Root-INPUT.v1" and
         grant["schema"] == "p196.chained-progress-source-fixtures.Root-AUTHORITY.v1", "Exact control schemas")
    need(all(v["issuer"] == "Root" and v["organizer_id"] == 301 and v["manifest"] == mpin
             for v in (source, inputs, grant)), "Genuine current control join")
    need(inputs["source_control"] == pins["SOURCE"] and grant["source_control"] == pins["SOURCE"] and
         grant["input_control"] == pins["INPUT"] and grant["ownership"] == FENCES and
         grant["repository"] == REPO and grant["branch"] == BRANCH and
         grant["controller_parent"] == PARENT and encoded(grant["uses"]) == encoded(manifest["uses"]),
         "Exact finite publication grant")
    need(source["approval"] == "APPROVE_FIXED_SOURCE_ONLY", "Current source approval")
    need(inputs["branch"] == BRANCH and inputs["controller_parent"] == PARENT and
         inputs["subject_selection"] == manifest["subject_selection"] and inputs["subjects"] == manifest["subjects"],
         "Exact fixed INPUT subject")
    for key in ("source_packet", "independent_review", "workflow_template"):
        triple(source[key])
    need(set(grant["ownership_evidence"]) == set(FENCES), "Complete original lease pins")
    for value in grant["ownership_evidence"].values():
        triple(value)
    for name in ("final11_current_source","final11_current_review","final11_bound_source","final11_bound_review","discovery_data","discovery_adoption","integration_source","integration_Root_review","integration_independent_review"):
        triple(source[name])
        need(source[name] == manifest[name], "Accepted source join")
    issued = dt.datetime.fromisoformat(grant["issued_at"].replace("Z", "+00:00"))
    deadline = dt.datetime.fromisoformat(grant["expires_at"].replace("Z", "+00:00"))
    need(issued.tzinfo is not None and deadline.tzinfo is not None and
         issued <= dt.datetime.now(dt.timezone.utc) < deadline and
         0 < (deadline - issued).total_seconds() <= 7200, "Finite current grant")
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Exact publication event")
    event = parsed(read_file(os.environ["GITHUB_EVENT_PATH"], MIB))
    need(event["before"] == "0" * 40 and event["after"] == os.environ["GITHUB_SHA"] and
         event["created"] is True and event["deleted"] is False and event["forced"] is False,
         "First-created fixed branch")
    return raw, pins


def post_blob(raw, token, calls, timeout):
    need(len(calls) < 21 and len(raw) <= MIB, "Finite publication count and body")
    expected = pin(raw)
    request = encoded({"encoding": "base64", "content": base64.b64encode(raw).decode()})
    need(len(request) <= 2 * MIB, "Bounded request JSON")
    record = {"sequence": len(calls) + 1, "method": "POST", "host": "api.github.com",
              "path": ENDPOINT, "body": expected, "request_bytes": len(request),
              "attempts": 1, "request_initiated": False, "redirect_followed": False, "status": "failed",
              "started_at": clock(), "wall_seconds": timeout}
    calls.append(record)
    emit({"publication_request": record["sequence"], "state": "intent", "expected": expected})
    connection = None
    started = time.monotonic()
    need(DEADLINE is not None and DEADLINE > started, "Publisher deadline")
    signal.setitimer(signal.ITIMER_REAL, min(timeout, DEADLINE - started))
    try:
        connection = http.client.HTTPSConnection("api.github.com", 443, timeout=timeout,
                                                context=ssl.create_default_context())
        record["request_initiated"] = True
        connection.request("POST", ENDPOINT, body=request, headers={
            "Authorization": "Bearer " + token, "Content-Type": "application/json",
            "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "p196-infrastructure-probe301"})
        response = connection.getresponse()
        record["http_status"] = response.status
        record["headers"] = {key: response.getheader(key) for key in
            ("Content-Type", "Content-Length", "X-RateLimit-Remaining", "X-RateLimit-Reset",
             "X-RateLimit-Resource", "Retry-After")}
        header_raw = encoded(record["headers"])
        if len(header_raw) > 2048:
            record["oversized_headers_identity"] = pin(header_raw)
            record["headers"] = None
            record["headers_complete"] = False
            raise ValueError("Complete selected response headers exceed2048 bytes")
        record["headers_complete"] = True
        body = response.read(8193)
        need(token.encode() not in body and not any(token in value for value in (record["headers"] or {}).values()
             if isinstance(value, str)), "Credential reflected in response")
        record["response_complete"] = len(body) <= 8192
        record["response_prefix_base64"] = base64.b64encode(body[:8192]).decode()
        need(len(body) <= 8192, "Response overflow")
        need(response.status == 201, "One exact Git blob POST did not return 201")
        result = parsed(body)
        need(result["sha"] == expected["git_blob"], "Created immutable blob identity")
        record["status"] = "created"
        record["created_sha"] = result["sha"]
    except Exception as exc:
        if any(token in value for value in (record.get("headers") or {}).values() if isinstance(value, str)):
            record["headers"] = None
        partial = getattr(exc, "partial", None)
        if isinstance(partial, bytes):
            record["response_complete"] = False
            record["partial_response_identity"] = pin(partial)
            if token.encode() not in partial:
                record["response_prefix_base64"] = base64.b64encode(partial[:8192]).decode()
        record["error_type"] = type(exc).__name__
    finally:
        if connection is not None:
            connection.close()
        record["elapsed_seconds"] = time.monotonic() - started
        remaining = DEADLINE - time.monotonic()
        if remaining <= 0:
            raise SystemExit("Publisher wall bound")
        signal.setitimer(signal.ITIMER_REAL, remaining)
    need(len(encoded(record)) <= 16384, "Complete HTTP observation bound")
    emit({"publication_request": record["sequence"], "observation": record})
    return record


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--controller", required=True)
    cli.add_argument("--run-root", required=True)
    args = cli.parse_args()
    need(re.fullmatch("[1-9][0-9]{0,19}", os.environ.get("GITHUB_RUN_ID", "")) is not None,
         "Exact run identity")
    controller, root = clean_path(args.controller), clean_path(args.run_root)
    need(controller == clean_path(os.environ["GITHUB_WORKSPACE"]) / "controller" and
         root == clean_path(os.environ["RUNNER_TEMP"]) /
             ("p196-chained-progress-source-fixtures-" + os.environ["GITHUB_RUN_ID"] + "-1"),
         "Exact publication directories")
    manifest = parsed(read_file(controller / "control/manifest.json", 131072))
    controls, pins = authenticate(controller, manifest)
    root.mkdir(mode=0o700, exist_ok=True)
    need(root.is_dir() and not root.is_symlink(), "Exclusive publication directory context")
    names = manifest["outputs"]
    need(len(names) == 15 and len(set(names)) == 15 and len(names) <= 20 and
         all(re.fullmatch("[A-Za-z0-9_.-]+", name) for name in names), "Fixed output whitelist")
    token = os.environ.pop("P196_GIT_TOKEN")
    need(isinstance(token, str) and len(token) >= 20 and "\n" not in token and "\r" not in token,
         "Publication token")
    calls, inventory, bodies, total = [], [], {}, 0
    evidence = clean_path(root / "evidence")
    extra = sorted(p.name for p in evidence.iterdir() if p.name not in names) if evidence.is_dir() else []
    for name in names:
        row = {"path": name, "status": "missing"}
        try:
            if name.startswith("Root-"):
                raw = controls[name[5:-5]]
            else:
                path = evidence / name
                if not path.exists() and not path.is_symlink():
                    inventory.append(row)
                    continue
                raw = read_file(path, MIB)
            total += len(raw)
            need(total <= 12 * MIB, "Complete aggregate publication bound")
            row.update(status="ready", identity=pin(raw))
            bodies[name] = raw
        except Exception as exc:
            row.update(status="invalid", error_type=type(exc).__name__)
        inventory.append(row)
    start = time.monotonic()
    for row in inventory:
        if row["status"] != "ready":
            continue
        if time.monotonic() >= DEADLINE - 20:
            row["status"] = "not_attempted_wall_reserve"
            continue
        sent = post_blob(bodies[row["path"]], token, calls, min(8.0, DEADLINE - time.monotonic()))
        row["publication"] = sent["sequence"]
        row["status"] = "created" if sent["status"] == "created" else "publication_failed"
        emit({"publication": row["path"], "status": row["status"], "expected": row["identity"]})
    optional = set()
    delivery = not extra and all(row["status"] == "created" or
        (row["path"] in optional and row["status"] == "missing") for row in inventory)
    run_passed = False
    try:
        state = parsed(bodies["run-summary.json"])
        run_passed = (state["status"] == "passed" and state["run_id"] == int(os.environ["GITHUB_RUN_ID"]) and
            state["attempt"] == 1 and set(state["phases"]) ==
            {"consumer-progress", "final11-fresh", "final11-progress"} and
            state["actual_fixture_methods"] == 50 and len(set(state["qualified_fixture_ids"])) == 50 and
            all(x["status"] == "passed" for x in state["phases"].values()))
    except Exception:
        pass
    receipt = {"schema": "p196.chained-progress-source-fixtures.delivery-custody.v1",
               "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1,
               "controller": os.environ["GITHUB_SHA"], "repository": REPO, "branch": BRANCH,
               "control_pins": pins, "manifest": pin(read_file(controller / "control/manifest.json", 131072)),
               "outputs": inventory, "unexpected_names": extra, "decoded_output_bytes": total,
               "output_posts": calls, "delivery_complete": delivery, "all_phases_passed": run_passed,
               "overall_status": "passed" if delivery and run_passed else "failed",
               "original_endpoint_requests": 0, "ref_or_commit_writes": 0,
               "native_or_worker_invocations": 0,
               "readback_qualification": "Exact Git create responses only; Root must independently fetch every created body.",
               "finished_at": clock()}
    raw = encoded(receipt)
    need(len(raw) <= 524288, "Complete custody receipt bound")
    write_new(root / "publication-custody.json", raw)
    final = post_blob(raw, token, calls, 8.0)
    token = None
    final_ok = final["status"] == "created"
    result = {"status": "passed" if delivery and run_passed and final_ok else "failed",
              "custody_receipt": pin(raw), "receipt_created": final_ok,
              "receipt_post": final, "HTTP_calls": len(calls)}
    emit(result)
    if not final_ok:
        emit({"complete_unpublished_custody": receipt})
    return 0 if delivery and run_passed and final_ok else 1


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_AS, (1024 * MIB, 1024 * MIB))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * MIB, 64 * MIB))
    resource.setrlimit(resource.RLIMIT_CPU, (60, 61))
    resource.setrlimit(resource.RLIMIT_FSIZE, (MIB, MIB))
    signal.signal(signal.SIGALRM, expired)
    DEADLINE = time.monotonic() + 180
    signal.setitimer(signal.ITIMER_REAL, 180)
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(json.dumps({"status": "failed", "stage": "publication",
                          "error_type": type(exc).__name__}, sort_keys=True), file=sys.stderr)
        raise SystemExit(1)
