#!/usr/bin/env python3
"""Bounded ordinary-Git source hydration. No Actions data or remote write."""
import ast
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import sys
import time
import urllib.error
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
CAP = 25165824
BUDGET = 67108864
MAX_GETS = 47
ROOT = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
WIRE = ROOT / "p196-ledger-integration-wire"
BUNDLE = WIRE / "bundle"
REQUESTS, TOTAL = 0, 0

def need(value, code):
    if not value:
        raise ValueError(code)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def parsed(raw):
    def pairs(items):
        obj = {}
        for key, value in items:
            need(key not in obj, "DUPLICATE_JSON")
            obj[key] = value
        return obj
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda _: (_ for _ in ()).throw(ValueError("NONFINITE_JSON")))

def encoded(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")

def write(path, data):
    need(len(data) <= CAP, "BOOTSTRAP_FILE_CAP")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data); stream.flush(); os.fsync(stream.fileno())

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise ValueError("REDIRECT_REFUSED")

def get(path):
    global REQUESTS, TOTAL
    need(re.fullmatch(r"/repos/taco-jpg/p196-algorithm/git/(?:blobs|commits)/[0-9a-f]{40}", path)
         and REQUESTS < MAX_GETS, "EXACT_ORDINARY_GIT_PATH")
    REQUESTS += 1
    status, raw, rid = None, b"", None
    request = urllib.request.Request("https://api.github.com" + path, method="GET", headers={
        "Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json",
        "Accept-Encoding": "identity", "X-GitHub-Api-Version": "2022-11-28"})
    try:
        response = urllib.request.build_opener(NoRedirect()).open(request, timeout=30)
        with response:
            status = response.status; rid = response.headers.get("x-github-request-id")
            need(status == 200 and response.headers.get("Content-Encoding", "identity").lower() == "identity",
                 "GIT_RESPONSE")
            raw = response.read(CAP + 1)
    except urllib.error.HTTPError as exc:
        status = exc.code; rid = exc.headers.get("x-github-request-id"); raw = exc.read(CAP + 1)
    finally:
        need(len(raw) <= CAP, "RESPONSE_CAP")
        TOTAL += len(raw); need(TOTAL <= BUDGET, "TOTAL_RESPONSE_CAP")
        label = "source-get-%02d" % REQUESTS
        write(WIRE / (label + ".body"), raw)
        write(WIRE / (label + ".json"), encoded({"path": path, "status": status,
              "request_id": rid, "identity": pin(raw), "retry": False, "original_endpoint": False}))
    need(status == 200, "GIT_READ_HTTP_STATUS")
    return parsed(raw)

def blob(expected):
    need(isinstance(expected, dict) and set(expected) == {"bytes", "sha256", "git_blob"}
         and type(expected["bytes"]) is int and 0 <= expected["bytes"] <= 16777216
         and re.fullmatch("[0-9a-f]{40}", expected["git_blob"])
         and re.fullmatch("[0-9a-f]{64}", expected["sha256"]), "WHOLE_PIN")
    result = get("/repos/" + REPOSITORY + "/git/blobs/" + expected["git_blob"])
    compact = "".join(result.get("content", "").split())
    raw = base64.b64decode(compact, validate=True)
    need(result.get("encoding") == "base64" and result.get("sha") == expected["git_blob"]
         and result.get("size") == expected["bytes"]
         and base64.b64encode(raw).decode("ascii") == compact and pin(raw) == expected, "COMPLETE_BLOB")
    return raw

def bundle_body(source,name,expected):
    """Three operative whole bodies already authenticated within the consumed SOURCE."""
    selected={"integration_controller.py","runtime-spec.json","test_integration_controller.py"}
    inline=source.get("inline_bundle")
    need(isinstance(inline,dict) and set(inline)==selected,"EXACT_THREE_INLINE_OPERATIVE_FILES")
    if name in selected:
        row=inline[name]
        need(isinstance(row,dict) and set(row)=={"identity","complete_utf8"}
             and row["identity"]==expected and isinstance(row["complete_utf8"],str),
             "INLINE_OPERATIVE_RECORD")
        raw=row["complete_utf8"].encode("utf-8")
        need(len(raw)<=16777216 and pin(raw)==expected,"INLINE_WHOLE_OPERATIVE_IDENTITY")
        return raw
    return blob(expected)

def main():
    result = {"schema": "p196.ledger-append.runtime.v1.bootstrap", "complete": False,
              "controls": None, "controller_source": None, "files": None,
              "current_commit": None, "before_commit": None, "failure": None}
    for key, value in ((resource.RLIMIT_CPU, 120), (resource.RLIMIT_AS, 1073741824),
                       (resource.RLIMIT_FSIZE, CAP), (resource.RLIMIT_CORE, 0)):
        resource.setrlimit(key, (value, value))
    def stop(signum, frame):
        raise ValueError("BOOTSTRAP_DEADLINE")
    signal.signal(signal.SIGALRM, stop); signal.setitimer(signal.ITIMER_REAL, 600)
    try:
        raw = (WIRE / "Root-controls.json").read_bytes()
        need(len(raw) <= 262144 and pin(raw) == parsed(os.environ["P196_INTEGRATION_CONTROL_PIN"].encode("ascii")),
             "CONTROL_WHOLE_IDENTITY")
        control = parsed(raw)
        need(control.get("status") == "GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW"
             and control.get("repository") == REPOSITORY and isinstance(control.get("authority"), dict)
             and control["authority"].get("enabled") is True, "NO_INERT_CONTROL_EXECUTION")
        need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
             and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
             and os.environ.get("GITHUB_EVENT_NAME") == "push"
             and os.environ.get("GITHUB_REF") == "refs/heads/main", "EXACT_SOURCE_EVENT")
        source_raw = blob(control["controller_source"]); source = parsed(source_raw)
        need(source.get("schema") == "p196.ledger-append.runtime.SOURCE.v1"
             and source.get("bundle_files") == control.get("bundle_files"), "CURRENT_COMPLETE_SOURCE_SELECTION")
        write(WIRE / "SOURCE.json", source_raw)
        for name in ("root_source_review", "independent_source_review", "root_input_review"):
            write(WIRE / (name + ".json"), blob(control[name]))
        sha = os.environ.get("GITHUB_SHA", "")
        need(re.fullmatch("[0-9a-f]{40}", sha), "CURRENT_CONTROLLER_SHA")
        current = get("/repos/" + REPOSITORY + "/git/commits/" + sha)
        before_sha = control["authority"]["main_before"]["commit"]
        before = get("/repos/" + REPOSITORY + "/git/commits/" + before_sha)
        need(current.get("sha") == sha and [x["sha"] for x in current["parents"]] == [before_sha]
             and before.get("sha") == before_sha
             and before["tree"]["sha"] == control["authority"]["main_before"]["tree"], "ACTUAL_CONTROLLER_PARENT")
        files = control["bundle_files"]
        need(isinstance(files, dict) and 0 < len(files) <= 44 and not BUNDLE.exists(), "BOUNDED_EXACT_BUNDLE")
        BUNDLE.mkdir(mode=0o700)
        for name, expected in sorted(files.items()):
            need(isinstance(name, str) and len(name) <= 512 and
                 all(re.fullmatch("[A-Za-z0-9_.-]+", part) and part not in (".", "..")
                     and part.lower() != ".git" for part in name.split("/"))
                 and name != "Root-controls.json", "BUNDLE_FILENAME")
            body = bundle_body(source,name,expected)
            if name.endswith(".py"):
                ast.parse(body.decode("utf-8"), filename=name)
            elif name.endswith(".json"):
                parsed(body)
            write(BUNDLE / name, body)
        write(BUNDLE / "Root-controls.json", raw)
        result.update(complete=True, controls=pin(raw), controller_source=control["controller_source"],
                      files=files, current_commit=current, before_commit=before)
    except BaseException as exc:
        result["failure"] = {"type": type(exc).__name__,
                             "code": str(exc) if type(exc) is ValueError and
                             re.fullmatch("[A-Z0-9_]{1,96}", str(exc)) else "BOOTSTRAP_FAILURE"}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    result["ordinary_Git_gets"] = REQUESTS; result["response_bytes"] = TOTAL
    write(WIRE / "bootstrap.json", encoded(result))
    print("P196_APPEND_BOOTSTRAP " + encoded(result).decode("ascii").strip(), flush=True)
    return 0 if result["complete"] else 1

if __name__ == "__main__":
    raise SystemExit(main())
