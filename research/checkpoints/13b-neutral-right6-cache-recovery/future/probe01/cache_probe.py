#!/usr/bin/env python3
"""Restore inspection only: hash pinned prior objects, traces, and replay ledger."""
from pathlib import Path
import base64, hashlib, json, os, re, sys
import urllib.request

REPO = "taco-jpg/p196-algorithm"
ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE = Path(__file__).resolve().parent
OUT = Path(os.environ["RUNNER_TEMP"]) / "13b-right6-cache-probe01"
def digest(data):
    return hashlib.sha256(data).hexdigest()
def encoded(value):
    return (json.dumps(value, indent=2) + "\n").encode()
raw_intent = (HERE / "INTENT.json").read_bytes()
if digest(raw_intent) != os.environ["EXPECTED_INTENT_SHA256"]:
    raise SystemExit("intent hash mismatch")
intent = json.loads(raw_intent)
if digest(Path(__file__).read_bytes()) != intent["script_sha256"]:
    raise SystemExit("script hash mismatch")
if os.environ.get("GITHUB_REPOSITORY") != REPO:
    raise SystemExit("repository mismatch")
if os.environ.get("GITHUB_REF") != "refs/heads/" + intent["branch"]:
    raise SystemExit("branch mismatch")
if os.environ.get("GITHUB_EVENT_NAME") != "push" or os.environ.get("GITHUB_RUN_ATTEMPT") != "1":
    raise SystemExit("only the first creation attempt is allowed")
event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
if event.get("created") is not True:
    raise SystemExit("only the branch-creation push is allowed")
raw_dependencies = (HERE / "DEPENDENCIES.json").read_bytes()
if digest(raw_dependencies) != intent["dependencies_sha256"]:
    raise SystemExit("dependency receipt mismatch")
dependencies = json.loads(raw_dependencies)
if len(dependencies) != 41:
    raise SystemExit("dependency count mismatch")
for module in dependencies:
    if not re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module):
        raise SystemExit("dependency module scope mismatch")
for path, expected in intent["unchanged_policy_sha256"].items():
    if digest((ROOT / path).read_bytes()) != expected:
        raise SystemExit("policy hash mismatch: " + path)
toolchain = (ROOT / "lean/lean-toolchain").read_text().strip()
if toolchain != intent["toolchain"]:
    raise SystemExit("toolchain mismatch")
mode = sys.argv[1] if len(sys.argv) == 2 else ""
if mode == "preflight":
    if (ROOT / "lean/.lake").exists():
        raise SystemExit("cache path must be absent before the original restore")
    OUT.mkdir(parents=True, exist_ok=False)
    precheck = {"status": "PINNED_DATA_ONLY_PREFLIGHT_PASS", "head": os.environ["GITHUB_SHA"],
                "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": 1,
                "intent_sha256": digest(raw_intent), "script_sha256": intent["script_sha256"],
                "dependency_count": 41, "cache_key": intent["cache"]["key"],
                "branch_creation": True, "cache_bytes_read": 0,
                "compiler": 0, "replay": 0, "mathematical_query": 0}
    (OUT / "PRECHECK.json").write_bytes(encoded(precheck))
    print("CACHE_PROBE_PREFLIGHT_PASS", flush=True)
    raise SystemExit(0)
if mode != "inspect" or not (OUT / "PRECHECK.json").is_file():
    raise SystemExit("missing exact first preflight")
precheck_raw = (OUT / "PRECHECK.json").read_bytes()
precheck = json.loads(precheck_raw)
if precheck["head"] != os.environ["GITHUB_SHA"] or precheck["intent_sha256"] != digest(raw_intent):
    raise SystemExit("preflight identity mismatch")
with (OUT / "INSPECTION_CLAIM.json").open("x") as stream:
    json.dump({"status": "FIRST_DATA_INSPECTION_CLAIMED", "run_id": int(os.environ["GITHUB_RUN_ID"])}, stream)
exact_restore = (os.environ.get("CACHE_RESTORE_OUTCOME") == "success"
                 and os.environ.get("CACHE_HIT") == "true"
                 and os.environ.get("CACHE_MATCHED_KEY") == intent["cache"]["key"])
payloads = {"PRECHECK.json": precheck_raw,
            "INSPECTION_CLAIM.json": (OUT / "INSPECTION_CLAIM.json").read_bytes()}
rows = []
ledger_error = None
cache_root = ROOT / "lean/.lake"
def read_cache(path, maximum):
    try:
        if path.is_symlink() or not path.resolve().is_relative_to(cache_root.resolve()):
            return None, "UNSAFE_PATH"
        if not path.is_file():
            return None, "ABSENT"
        if path.stat().st_size > maximum:
            return None, "EXCEEDS_FIXED_BYTE_BOUND"
        return path.read_bytes(), None
    except OSError as error:
        return None, type(error).__name__
if exact_restore:
    ledger_raw, ledger_error = read_cache(cache_root / "kernel-replay-ok.json", intent["max_ledger_bytes"])
    ledger = {}
    if ledger_raw is not None:
        try:
            value = json.loads(ledger_raw)
            if (not isinstance(value, dict) or len(value) > 20000
                or any(not isinstance(k, str) or not isinstance(v, str)
                       or not re.fullmatch(r"[0-9a-f]{64}", v) for k, v in value.items())):
                raise ValueError("ledger schema")
            ledger = value
            payloads["recovered/kernel-replay-ok.original.json"] = ledger_raw
        except (ValueError, UnicodeError):
            ledger_error = "INVALID_LEDGER_SCHEMA"
    for module, wanted in sorted(dependencies.items()):
        relative = "build/lib/lean/" + module.replace(".", "/")
        obj, obj_error = read_cache(cache_root / (relative + ".olean"), intent["max_object_bytes"])
        trace, trace_error = read_cache(cache_root / (relative + ".trace"), intent["max_trace_bytes"])
        object_ok = (obj is not None and len(obj) == wanted["object_bytes"]
                     and digest(obj) == wanted["object_sha256"])
        replay_key = None
        if obj is not None and trace is not None:
            h = hashlib.sha256(toolchain.encode())
            h.update(obj)
            h.update(trace)
            replay_key = h.hexdigest()
        trace_key_ok = trace is not None and replay_key == wanted["official_replay_key"]
        ledger_key_ok = ledger.get(module) == wanted["official_replay_key"] and ledger_error is None
        passed = object_ok and trace_key_ok and ledger_key_ok
        row = {"module": module, "expected": wanted,
               "object": {"error": obj_error, "bytes": len(obj) if obj is not None else None,
                          "sha256": digest(obj) if obj is not None else None, "exact": object_ok},
               "trace": {"error": trace_error, "bytes": len(trace) if trace is not None else None,
                         "sha256": digest(trace) if trace is not None else None,
                         "computed_original_replay_key": replay_key, "original_key_exact": trace_key_ok},
               "ledger_key": ledger.get(module), "ledger_key_exact": ledger_key_ok,
               "all_prior_acceptance_identities_exact": passed}
        rows.append(row)
        if passed:
            payloads["recovered/" + relative + ".olean"] = obj
            payloads["recovered/" + relative + ".trace"] = trace
matched = sum(row["all_prior_acceptance_identities_exact"] for row in rows)
status = ("EXACT_ACCEPTED_41_CACHE_IDENTITIES_RECOVERED" if matched == 41 else
          "EXACT_CACHE_RESTORED_REQUIRED_IDENTITIES_INCOMPLETE" if exact_restore else
          "EXACT_PINNED_CACHE_NOT_RESTORED")
result = {"schema": "p196-right6-authentic-cache-probe-result-v1", "status": status,
          "source_head": os.environ["GITHUB_SHA"], "run_id": int(os.environ["GITHUB_RUN_ID"]),
          "run_attempt": 1, "intent_sha256": digest(raw_intent), "inventory_cache_identity": intent["cache"],
          "restore_outcome": os.environ.get("CACHE_RESTORE_OUTCOME"),
          "cache_hit": os.environ.get("CACHE_HIT"), "matched_cache_key": os.environ.get("CACHE_MATCHED_KEY"),
          "action_observed_exact_key_restore": exact_restore,
          "cache_id_ref_version_runtime_verified": False,
          "cache_identity_provenance": "ID/ref/version are copied from the frozen inventory; the restore action observes outcome/cache-hit/key only.",
          "ledger_error": ledger_error,
          "required_modules": 41, "inspected_modules": len(rows), "exact_accepted_modules": matched,
          "module_results": rows, "new_proof_acceptance": False,
          "mathematical_coverage_unchanged": {"chunks": 50, "rows": 1594},
          "original_artifact_transfers": 0, "original_archive_member_passes": 0,
          "cache_restore_action_invocations": (1 if os.environ.get("CACHE_RESTORE_OUTCOME") in ("success", "failure") else None),
          "cache_saved_or_modified": False,
          "compiler": 0, "kernel_replay": 0, "mathematical_query": 0, "model": 0, "control": 0,
          "batch05_automatic_launch": False, "mathematical_source_or_policy_changed": False,
          "ref_updated": False, "automatic_retry": False}
payloads["RESULT.json"] = encoded(result)
payloads["MANIFEST.json"] = encoded({"schema": "p196-right6-cache-probe-payload-manifest-v1",
    "status": status, "files": [{"path": name, "bytes": len(data), "sha256": digest(data)}
                              for name, data in payloads.items()]})
if sum(len(data) for data in payloads.values()) > intent["max_export_bytes"]:
    raise SystemExit("export exceeds fixed byte bound")
for name, data in payloads.items():
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None
opener = urllib.request.build_opener(NoRedirect())
token = os.environ["GITHUB_TOKEN"]
for name, data in payloads.items():
    request_data = json.dumps({"encoding": "base64", "content": base64.b64encode(data).decode()}).encode()
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + "/git/blobs", data=request_data,
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28"}, method="POST")
    with opener.open(req, timeout=60) as response:
        raw_reply = response.read(1048577)
        if len(raw_reply) > 1048576:
            raise RuntimeError("blob API response exceeds fixed bound")
    reply = json.loads(raw_reply)
    expected_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if reply["sha"] != expected_blob:
        raise RuntimeError("published exact-cache data blob mismatch")
    print("CACHE_PROBE_BLOB " + json.dumps({"name": name, "git_blob_sha1": expected_blob,
          "sha256": digest(data), "bytes": len(data)}), flush=True)
print("CACHE_PROBE_STATUS " + json.dumps({"status": status, "matched": matched, "required": 41}), flush=True)
