#!/usr/bin/env python3
"""Read bounded GitHub cache metadata once. No cache restore or Lean execution."""
from pathlib import Path
import base64, hashlib, json, os, re, sys
import urllib.request, urllib.error, urllib.parse

REPO = "taco-jpg/p196-algorithm"
HERE = Path(__file__).resolve().parent
def digest(data): return hashlib.sha256(data).hexdigest()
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
    raise SystemExit("only the first push attempt is allowed")
event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
if event.get("created") is not True:
    raise SystemExit("only the branch-creation push is allowed")
raw_dependencies = (HERE / "DEPENDENCIES.json").read_bytes()
if digest(raw_dependencies) != intent["dependencies_sha256"]:
    raise SystemExit("dependency receipt hash mismatch")
if len(json.loads(raw_dependencies)) != 41:
    raise SystemExit("dependency receipt count mismatch")
token = os.environ["GITHUB_TOKEN"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl): return None
opener = urllib.request.build_opener(NoRedirect())
def request(method, suffix, data=None):
    if not suffix.startswith("/repos/" + REPO + "/"):
        raise RuntimeError("API scope mismatch")
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-cache-metadata-once"}
    if data is not None: headers["Content-Type"] = "application/json"
    req = urllib.request.Request("https://api.github.com" + suffix, data=data, headers=headers, method=method)
    with opener.open(req, timeout=60) as response:
        raw = response.read(intent["max_response_bytes"] + 1)
        if len(raw) > intent["max_response_bytes"]: raise RuntimeError("response exceeds fixed bound")
        return raw
out = Path(os.environ["RUNNER_TEMP"]) / "13b-right6-cache-inventory01"
out.mkdir(parents=True, exist_ok=False)
payloads = {}
rows = []
page_counts = []
failure = None
for page in range(1, intent["max_pages"] + 1):
    query = urllib.parse.urlencode({"key": intent["key_prefix"], "per_page": 100, "page": page,
                                   "sort": "created_at", "direction": "desc"})
    try:
        raw = request("GET", "/repos/" + REPO + "/actions/caches?" + query)
        payloads["CACHE_PAGE_%02d.json" % page] = raw
        value = json.loads(raw)
        items = value["actions_caches"]
        if not isinstance(items, list) or not isinstance(value["total_count"], int):
            raise RuntimeError("unexpected metadata schema")
        if any(not item["key"].startswith(intent["key_prefix"]) for item in items):
            raise RuntimeError("API returned a key outside the fixed prefix")
        rows.extend(items)
        page_counts.append({"page": page, "total_count": value["total_count"], "items": len(items)})
        if len(items) < 100: break
    except Exception as error:
        failure = {"page": page, "type": type(error).__name__}
        if isinstance(error, urllib.error.HTTPError):
            failure["http_status"] = error.code
            payloads["CACHE_HTTP_ERROR_%02d.txt" % page] = error.read(intent["max_response_bytes"])
        break
observed_ids = [row["id"] for row in rows]
complete = bool(page_counts) and len(rows) == page_counts[-1]["total_count"] and len(set(observed_ids)) == len(rows)
if page_counts and page_counts[-1]["items"] == 100 and len(page_counts) == intent["max_pages"]:
    complete = False
matched = [row for row in rows if any(pin["head"] in row["key"] and str(pin["run_id"]) in row["key"]
                                    for pin in intent["known_accepted_gates"])]
result = {"schema": "p196-right6-cache-metadata-result-v1",
          "status": "READ_ONLY_METADATA_COLLECTED" if failure is None else "READ_ONLY_METADATA_INCOMPLETE",
          "repository": REPO, "head": os.environ["GITHUB_SHA"], "run_id": int(os.environ["GITHUB_RUN_ID"]),
          "run_attempt": 1, "intent_sha256": digest(raw_intent), "page_counts": page_counts,
          "observed_cache_count": len(rows), "unique_cache_count": len(set(observed_ids)),
          "complete_at_observed_page_counts": complete, "non_atomic_snapshot": True,
          "known_accepted_key_matches": matched, "failure": failure,
          "cache_bytes_restored": 0, "cache_objects_verified": 0,
          "compiler": 0, "kernel_replay": 0, "mathematical_query": 0, "model": 0, "control": 0,
          "original_artifact_transfers": 0, "archive_member_passes": 0,
          "cache_deleted_or_modified": False, "ref_updated": False,
          "metadata_is_not_object_acceptance": True}
payloads["RESULT.json"] = (json.dumps(result, indent=2) + "\n").encode()
manifest = {"schema": "p196-right6-cache-metadata-manifest-v1", "status": result["status"],
            "files": [{"path": name, "bytes": len(raw), "sha256": digest(raw)} for name, raw in payloads.items()]}
payloads["MANIFEST.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
for name, raw in payloads.items():
    (out / name).write_bytes(raw)
for name, raw in payloads.items():
    body = json.dumps({"encoding": "base64", "content": base64.b64encode(raw).decode()}).encode()
    reply = json.loads(request("POST", "/repos/" + REPO + "/git/blobs", body))
    expected = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if reply["sha"] != expected: raise RuntimeError("published metadata blob mismatch")
    print("CACHE_METADATA_BLOB " + json.dumps({"name": name, "git_blob_sha1": expected,
          "sha256": digest(raw), "bytes": len(raw)}), flush=True)
print("CACHE_METADATA_STATUS " + json.dumps({"status": result["status"], "count": len(rows),
      "matched_known_accepted_keys": len(matched), "complete": complete}), flush=True)
if failure is not None: raise SystemExit(1)
