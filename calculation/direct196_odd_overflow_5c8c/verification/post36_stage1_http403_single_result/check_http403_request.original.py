#!/usr/bin/env python3
"""Read one exact failed run through the unchanged workflow reader, once."""
import hashlib, importlib.util, json, os, sys, urllib.error
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/direct196-a-suffix-outputs5-5c8c105226cc"
URL = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/51886614724"
EXPECTED_RUN = 51886614724
EXPECTED_SOURCE = "fe1df23fc1c8e52f677349b0738c7cf1c4165d88"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
HEADER_NAMES = ("Date", "Retry-After", "X-RateLimit-Limit", "X-RateLimit-Remaining",
                "X-RateLimit-Reset", "X-RateLimit-Resource", "X-GitHub-Request-Id",
                "Content-Type")

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    need(not sys.argv[1:] and os.environ["GITHUB_REPOSITORY"] == REPO and
         os.environ["GITHUB_REF_NAME"] == BRANCH and
         os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact owned one-request workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-http403-single-request"
    need(not out.exists(), "fresh bounded output")
    out.mkdir()
    record = {"status":"REQUEST_STARTED","source_commit":os.environ["GITHUB_SHA"],
        "run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":1,"url":URL,
        "application_requests":1,"automatic_retries":0,"permissions":"contents:read,actions:read",
        "Lean_invocations":0,"native_actions":0,"ledger_writes":0,"ref_updates":0}
    try:
        try:
            raw = reader.get(URL)
        except urllib.error.HTTPError as error:
            record.update(status="HTTP_ERROR_RETURNED",http_status=error.code)
            body = error.read(65537)
            truncated = len(body) > 65536
            body = body[:65536]
            filename = "http-error-body.original-prefix" if truncated else "http-error-body.original"
            (out / filename).write_bytes(body)
            headers, truncated_headers = {}, []
            for name in HEADER_NAMES:
                value = error.headers.get(name)
                if value is not None:
                    headers[name] = value[:4096]
                    if len(value) > 4096:
                        truncated_headers.append(name)
            (out / "http-error-headers.allowed.json").write_text(
                json.dumps(headers,indent=2,sort_keys=True)+"\n")
            record.update(headers=headers,truncated_headers=truncated_headers,error_body_bytes=len(body),
                error_body_sha256=sha(body),error_body_truncated=truncated)
            print("HTTP_ERROR_BODY " + json.dumps(
                body.decode("utf-8",errors="replace")),flush=True)
            raise SystemExit(1)
        need(len(raw) <= 1048576, "bounded successful metadata response")
        (out / "run.original.json").write_bytes(raw)
        value = json.loads(raw)
        need(value["id"] == EXPECTED_RUN and value["head_sha"] == EXPECTED_SOURCE and
             value["run_attempt"] == 1 and value["status"] == "completed" and
             value["conclusion"] == "failure", "exact original completed failed native run")
        record.update(status="EXACT_EXPECTED_RUN_RETURNED",response_bytes=len(raw),
            response_sha256=sha(raw),expected_run_id=EXPECTED_RUN,
            expected_source_commit=EXPECTED_SOURCE,
            original_HTTP403_cause="not inferred from a later successful request")
        print("BEGIN_ORIGINAL_DIAGNOSTIC " + json.dumps(
            {"member":"run.original.json","bytes":len(raw),"sha256":sha(raw)},
            sort_keys=True),flush=True)
        print(raw.decode("utf-8"),end="",flush=True)
        if not raw.endswith(b"\n"):
            print(flush=True)
        print("END_ORIGINAL_DIAGNOSTIC run.original.json",flush=True)
    except BaseException as error:
        if record["status"] == "REQUEST_STARTED":
            record.update(status="REQUEST_OR_VALIDATION_FAILED",
                          exception_type=type(error).__name__)
        raise
    finally:
        (out / "receipt.json").write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
        print(json.dumps(record,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()
