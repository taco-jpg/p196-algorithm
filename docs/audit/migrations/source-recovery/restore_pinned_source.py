#!/usr/bin/env python3
"""Recover pinned source objects in a fresh private repository. No native acceptance."""
from __future__ import annotations
import argparse
import base64
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
ORIGIN = "https://github.com/" + REPOSITORY + ".git"
API = "https://api.github.com/repos/" + REPOSITORY + "/git/"
BRANCH = "refs/heads/maintenance/subject-migration-source-recovery-20261225"
BASE_COMMIT = "f1456b7c541ac609c61e2124121ae82f9aeb8712"
BASE_TREE = "442a418d6d6c27117a04800db6d00dfcf32f2279"
CARRIER_COMMIT = "f88005f85418b8a0ef16c624c0d01f743756715a"
CARRIER_TREE = "a056f545d3c3108672ffc4ee550690a7689bc37c"
V9_COMMIT = "0522d32764f5473c85a940dab276f184e2d1585d"
V9_TREE = "a9b25c8df9de58d8f7ea621a00e1c80a77a92841"
V10_TREE = "7753c8f5ef66ff4233337fe0f36b0935f0c735b8"
FINAL_TREE = "89f8e643cce4ff8a71b8b151a4cd8b390686ca9b"
MAP_PATH = "docs/history/physical_migration.json"
V10_MAP = {"git_blob": "f701769736e244383002776d8935394b540cd6e4", "bytes": 56277492,
           "sha256": "0a94ae7167ae8243f6c0b9235c6e10b9e440da85881fff1dd710b15e350330e5"}
FINAL_MAP = {"git_blob": "68520373f2a5ef34561654eb4d65b8aec4a71b91", "bytes": 56438118,
             "sha256": "51408907cfdc47fe6f87fc357d72425f7bf26fda6c07e4d489dbf78c6f14f5f2"}
IMPORTER = {"git_blob": "4f875a37348bba443506a2ec85028bff4d5d2a33", "bytes": 8946,
            "sha256": "fef5166229d013c017f47badb668729cff2808f16ef2d0c41df5f4d27f9ea386"}
CHAIN = {"git_blob": "e0f5c27b464c47c21725e3c8ac1ccffaba259a42", "bytes": 13318,
         "sha256": "7faaee7c22674044a40d427ef6c601adbb63544f862b1afdee739ca5c81b7ba7"}
INVENTORY_MANIFEST = {"git_blob": "b783f02c8863a14dbb22a9ef13139ebf1d8895c5", "bytes": 2768,
                      "sha256": "154cbdaba6af31f7c36757fda8f2950f17cc73255dae447705cee8f5c02c7c53"}
INVENTORY = {"git_blob": "010e1675c005b978821313fbdc0481ebec825fc4", "bytes": 3378716,
             "sha256": "eba7471764c0486024d78e75c852906b095f59526d7a9a111625e403ae9129fd"}
PURE_HELPER = {"git_blob": "384b395b2caf209ca6c2a5644fb77fec52712db5", "bytes": 22520,
               "sha256": "4b8b62f7b6ac478dd1abe74c20439b061dcf064db39d4df3ae2105ceec0bb6b2"}
SPEC = {"git_blob":"f2fe5139d5f2e2919a6edb922c9fd10a1f9dfb6d","bytes":757215,"sha256":"fc6fce73653616ab331d1f98a0b842f249f2d6be4eb6bbfdfd4afcaffaa2add3"}
MAX_CACHE = 1024 * 1024 * 1024
MAX_PACK = 1024 * 1024 * 1024
MAX_ARTIFACT = 3 * 1024 * 1024 * 1024
MAX_API_REQUESTS = 256
MAX_RECEIPT = 65536
TOTAL_SECONDS = 1320

MAX_TEXT_EXPORT_BYTES = 8 * 1024 * 1024
MAX_TEXT_EXPORT_LINE_BYTES = 12000
TEXT_EXPORT_CHUNK_BYTES = 6000
CURRENT_DOCUMENT_EXPORTS = (
    ("README.md", "6f8b470595d8b0b8e20c570582f9dbdc8d9cb058", 28330,
     "output/current-README.md"),
    ("docs/MAINTENANCE.md", "69f9dab5997fea3c485abfafe6a3d7b48a6be0b9", 11555,
     "output/current-MAINTENANCE.md"),
)
TEXT_EXPORT_FILES = (
    "output/current-document-edit-rows.json",
    "output/current-README.md",
    "output/current-MAINTENANCE.md",
)

# The standalone pure map helper is loaded only after its exact body identities match.


class RecoveryError(RuntimeError):
    pass

def require(value, message):
    if not value:
        raise RecoveryError(message)

def now():
    return datetime.now(timezone.utc).isoformat()

def pairs_unique(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def invalid_constant(value):
    raise RecoveryError("Nonfinite JSON value")

def parse_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs_unique,
                      parse_constant=invalid_constant)

def oid(value):
    require(type(value) is str and re.fullmatch(r"[0-9a-f]{40}", value), "Exact Git identity required")
    return value

def pin(value):
    require(type(value) is dict, "Identity must be an object")
    result = {key: value[key] for key in ("git_blob", "bytes", "sha256")}
    oid(result["git_blob"])
    require(type(result["bytes"]) is int and 0 <= result["bytes"] <= MAX_CACHE, "Invalid byte bound")
    require(type(result["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", result["sha256"]),
            "Exact SHA256 required")
    return result

def identify(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def identify_file(path):
    size = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    observed = 0
    with path.open("rb") as stream:
        while chunk := stream.read(1048576):
            observed += len(chunk)
            sha.update(chunk)
            git.update(chunk)
    require(observed == size, "File changed during identity read")
    return {"git_blob": git.hexdigest(), "bytes": size, "sha256": sha.hexdigest()}

def verified(raw, expected):
    require(identify(raw) == pin(expected), "Byte identity mismatch: " + pin(expected)["git_blob"])
    return raw

def relative(value):
    require(type(value) is str and value and len(value.encode("utf-8")) <= 4096,
            "Invalid relative path")
    path = PurePosixPath(value)
    require(not path.is_absolute() and str(path) == value and value != "."
            and ".." not in path.parts and "\\" not in value
            and all(part.lower() != ".git" for part in path.parts)
            and all(ord(char) >= 32 and ord(char) != 127 for char in value),
            "Noncanonical or unsafe relative path")
    return value

def pointer(document, parts):
    require(type(parts) is list and parts, "Explicit JSON pointer required")
    current = document
    for part in parts:
        if type(part) is str:
            require(type(current) is dict and part in current, "Missing JSON object member")
        else:
            require(type(part) is int and type(current) is list and 0 <= part < len(current),
                    "Invalid JSON array member")
        current = current[part]
    return current

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()

def fresh_file(path, raw, mode=0o600):
    with path.open("xb") as stream:
        stream.write(raw)
    path.chmod(mode)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None

class Recovery:
    def __init__(self, root, work, token):
        self.root, self.work, self.token = root, work, token
        self.started = time.monotonic()
        self.deadline = self.started + TOTAL_SECONDS - 60
        self.commands, self.requests = [], []
        self.blobs, self.documents, self.responses = {}, {}, {}
        self.blob_pins = {}
        self.cached_bytes = 0
        self.repo = work / "repository"
        self.index = work / "private.index"
        self.active = None
        self.receipt = {
            "schema": "p196.isolated-source-recovery-receipt.v1", "status": "STARTED",
            "started_at": now(), "repository": REPOSITORY, "source_only": True,
            "base_commit": BASE_COMMIT, "base_tree": BASE_TREE,
            "specification": SPEC, "original_importer": IMPORTER,
            "native_inventory_manifest": INVENTORY_MANIFEST, "pure_formatter": PURE_HELPER,
            "stages": [], "native_equality_boundaries": [],
            "native_verification": "not-run", "main_updated": False,
            "remote_refs_written": False, "source_commits_created": False,
            "original_receipts_recreated": False,
            "original_12_Y01_syntax_temporary_transfer_results": "NOT_ESTABLISHED_BY_THIS_RECOVERY",
        }
        for name in ("commands", "requests", "inputs", "stages", "output", "original-importer"):
            (root / name).mkdir(mode=0o700)
        (work / "temporary").mkdir(mode=0o700)
        self.env = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
            "TMPDIR": str(work / "temporary"),
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
            "GIT_CONFIG_SYSTEM": "/dev/null", "GIT_TERMINAL_PROMPT": "0",
            "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1",
            "GIT_OPTIONAL_LOCKS": "0", "GIT_ALLOW_PROTOCOL": "https", "GIT_TRACE_REDACT": "1",
            "GIT_CONFIG_COUNT": "2", "GIT_CONFIG_KEY_0": "core.hooksPath",
            "GIT_CONFIG_VALUE_0": "/dev/null",
            "GIT_CONFIG_KEY_1": "http.https://github.com/.extraheader",
            "GIT_CONFIG_VALUE_1": "AUTHORIZATION: basic " + base64.b64encode(
                ("x-access-token:" + token).encode()).decode(),
            "PYTHONOPTIMIZE": "0", "PYTHONDONTWRITEBYTECODE": "1",
        }
        self.write_receipt()

    def budget(self):
        remaining = self.deadline - time.monotonic()
        require(remaining > 0, "Overall recovery deadline reached")
        return remaining

    def save(self, path, value):
        raw = json_bytes(value)
        fresh_file(path, raw)
        return {"path": str(path.relative_to(self.root)), **identify(raw)}

    def write_receipt(self):
        raw = json_bytes(self.receipt)
        require(len(raw) <= MAX_RECEIPT, "Summary receipt limit exceeded")
        pending = self.root / "recovery-receipt.pending"
        with pending.open("wb") as stream:
            stream.write(raw)
        pending.replace(self.root / "recovery-receipt.json")

    def stop_child(self):
        process = self.active
        if process is None or process.poll() is not None:
            return
        try:
            os.killpg(process.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        try:
            process.wait(timeout=2)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait(timeout=3)

    def command(self, label, argv, *, cwd=None, data=None, seconds=120,
                output_limit=64 * 1024 * 1024, private_index=False, output_path=None):
        require(re.fullmatch(r"[a-z0-9-]+", label), "Invalid command label")
        require(type(argv) is list and all(type(x) is str and "\0" not in x for x in argv),
                "Explicit argv required")
        require(argv[0] in ("git", sys.executable), "Unexpected child program")
        directory = self.root / "commands" / ("%04d-" % (len(self.commands) + 1) + label)
        directory.mkdir(mode=0o700)
        cwd = self.repo if cwd is None else cwd
        require(cwd == self.work or cwd == self.repo, "Child directory escaped isolated work")
        timeout = min(seconds, self.budget())
        record = {"label": label, "argv": argv, "cwd": str(cwd), "started_at": now(),
                  "timeout_seconds": timeout, "status": "STARTED", "private_index": private_index,
                  "stdout_limit": output_limit, "stderr_limit": 8 * 1024 * 1024,
                  "trace_limit": 16 * 1024 * 1024}
        self.commands.append(record)
        input_path = directory / "stdin"
        if data is not None:
            require(type(data) is bytes and len(data) <= MAX_CACHE, "Invalid command input")
            fresh_file(input_path, data)
            record["stdin"] = {"path": str(input_path.relative_to(self.root)), **identify(data)}
        trace_path = directory / "git-trace2.jsonl"
        env = dict(self.env, GIT_TRACE2_EVENT=str(trace_path))
        if private_index:
            env["GIT_INDEX_FILE"] = str(self.index)
        self.save(directory / "started.json", record)
        started = time.monotonic()
        primary = None
        out_path = directory / "stdout" if output_path is None else output_path
        require(out_path.is_relative_to(self.root) and not out_path.exists() and not out_path.is_symlink(),
                "Fresh custody output path required")
        err_path = directory / "stderr"
        try:
            with out_path.open("xb") as out, err_path.open("xb") as err:
                with (input_path.open("rb") if data is not None else open(os.devnull, "rb")) as source:
                    process = subprocess.Popen(argv, cwd=cwd, env=env, stdin=source,
                                               stdout=out, stderr=err, start_new_session=True)
                    self.active = process
                    while process.poll() is None:
                        if time.monotonic() - started >= timeout:
                            record["timeout_occurred"] = True
                            raise subprocess.TimeoutExpired(argv, timeout)
                        require(out_path.stat().st_size <= output_limit
                                and err_path.stat().st_size <= 8 * 1024 * 1024
                                and (not trace_path.exists() or trace_path.stat().st_size <= 16 * 1024 * 1024),
                                "Child output limit exceeded")
                        self.budget()
                        time.sleep(0.1)
                    record["returncode"] = process.returncode
            require(out_path.stat().st_size <= output_limit
                    and err_path.stat().st_size <= 8 * 1024 * 1024
                    and (not trace_path.exists() or trace_path.stat().st_size <= 16 * 1024 * 1024),
                    "Child output limit exceeded")
            require(process.returncode == 0, "Child exited nonzero: " + label)
            record["status"] = "PASSED"
            return out_path
        except BaseException as error:
            primary = error
            record.update(status="FAILED", error_type=type(error).__name__, error=str(error)[:4096])
            try:
                self.stop_child()
            except BaseException as cleanup:
                record["cleanup_error"] = type(cleanup).__name__ + ": " + str(cleanup)[:1000]
            if self.active is not None:
                record["returncode"] = self.active.poll()
            raise
        finally:
            self.active = None
            record.update(finished_at=now(), elapsed_seconds=time.monotonic() - started)
            for name, path in (("stdout", out_path), ("stderr", err_path),
                               ("git_trace2", directory / "git-trace2.jsonl")):
                if path.exists():
                    record[name] = {"path": str(path.relative_to(self.root)), **identify_file(path)}
            try:
                self.save(directory / "outcome.json", record)
            except BaseException as custody_error:
                self.receipt.setdefault("custody_errors", []).append({
                    "command": label, "error_type": type(custody_error).__name__,
                    "error": str(custody_error)[:1000]})
                if primary is None:
                    raise

    def git(self, label, *arguments, **options):
        return self.command(label, ["git", *arguments], **options).read_bytes()

    def request(self, kind, object_id, limit):
        require(kind in ("blobs", "commits", "trees"), "Unsupported Git API kind")
        oid(object_id)
        key = (kind, object_id)
        if key in self.responses:
            return self.responses[key]
        require(len(self.requests) < MAX_API_REQUESTS, "Git API request count exceeded")
        self.budget()
        folder = self.root / "requests" / ("%03d-" % (len(self.requests) + 1) + kind + "-" + object_id)
        folder.mkdir(mode=0o700)
        url = API + kind + "/" + object_id
        record = {"url": url, "method": "GET", "started_at": now(), "maximum_response_bytes": limit,
                  "commit_tree_membership_authority": "Provider API observation; raw commit custody is not claimed."}
        self.requests.append(record)
        request = urllib.request.Request(url, headers={
            "Accept": "application/vnd.github+json", "Authorization": "Bearer " + self.token,
            "User-Agent": "p196-isolated-source-recovery", "X-GitHub-Api-Version": "2022-11-28"})
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        path = folder / "response"
        try:
            with opener.open(request, timeout=min(30, self.budget())) as response, path.open("xb") as out:
                record["http_status"] = response.status
                require(response.status == 200 and response.geturl() == url, "Unexpected Git API response")
                received = 0
                while chunk := response.read(65536):
                    received += len(chunk)
                    require(received <= limit, "Git API response exceeds bound")
                    out.write(chunk)
                    self.budget()
            document = parse_json(path.read_bytes())
            require(type(document) is dict and document.get("sha") == object_id, "Git API object identity differs")
            record["status"] = "PASSED"
            self.responses[key] = document
            return document
        except BaseException as error:
            record.update(status="FAILED", error_type=type(error).__name__, error=str(error)[:4096])
            if isinstance(error, urllib.error.HTTPError):
                record["http_status"] = error.code
            raise
        finally:
            record["finished_at"] = now()
            if path.exists():
                record["response"] = {"path": str(path.relative_to(self.root)), **identify_file(path)}
            self.save(folder / "outcome.json", record)

    def blob(self, expected):
        expected = pin(expected)
        object_id = expected["git_blob"]
        if object_id in self.blob_pins:
            require(self.blob_pins[object_id] == expected, "Conflicting blob identity declaration")
        self.blob_pins[object_id] = expected
        if object_id in self.blobs:
            return self.blobs[object_id]
        require(self.cached_bytes + expected["bytes"] <= MAX_CACHE, "Input cache byte bound exceeded")
        document = self.request("blobs", object_id, 2 * expected["bytes"] + 65536)
        require(document.get("encoding") == "base64" and type(document.get("size")) is int
                and document["size"] == expected["bytes"], "Wrong blob envelope")
        encoded = document.get("content")
        require(type(encoded) is str, "Missing encoded Git blob")
        raw = verified(base64.b64decode("".join(encoded.split()), validate=True), expected)
        fresh_file(self.root / "inputs" / object_id, raw)
        self.cached_bytes += len(raw)
        self.blobs[object_id] = raw
        return raw

    def json_blob(self, expected):
        key = pin(expected)["git_blob"]
        raw = self.blob(expected)
        if key not in self.documents:
            self.documents[key] = parse_json(raw)
        return self.documents[key]

    def original_binary(self, locator, expected):
        expected = pin(expected)
        commit, tree = oid(locator["original_commit"]), oid(locator["original_tree"])
        path, mode = relative(locator["original_path"]), locator["original_mode"]
        require(mode == "100644" and locator["git_blob"] == expected["git_blob"]
                and locator["original_git_blob"] == expected["git_blob"], "Binary identity/mode differs")
        allowed = self.spec["original_binary_acquisition"]
        require(any(x["commit"] == commit and x["tree"] == tree for x in allowed["allowed_contexts"]),
                "Original source context is not enumerated")
        require(any(pin(x["identity"]) == expected and x["original_commit"] == commit
                    and x["original_tree"] == tree and x["original_path"] == path
                    and x["original_mode"] == mode for x in allowed["allowed_blobs"]),
                "Original binary tuple is not enumerated")
        context = self.request("commits", commit, 1048576)
        require(context.get("tree", {}).get("sha") == tree, "Original commit/tree API binding differs")
        components = path.split("/")
        for number, component in enumerate(components):
            document = self.request("trees", tree, 16 * 1024 * 1024)
            require(document.get("truncated") is False and type(document.get("tree")) is list,
                    "Incomplete original tree API observation")
            entries = document["tree"]
            names = [x.get("path") for x in entries]
            require(len(set(names)) == len(names), "Duplicate original tree entry")
            matches = [x for x in entries if x.get("path") == component]
            require(len(matches) == 1, "Original path membership missing")
            entry = matches[0]
            if number + 1 < len(components):
                require(entry.get("type") == "tree" and entry.get("mode") == "040000",
                        "Original path crosses a non-tree")
                tree = oid(entry["sha"])
            else:
                require(entry.get("type") == "blob" and entry.get("mode") == mode
                        and entry.get("sha") == expected["git_blob"]
                        and type(entry.get("size")) is int and entry["size"] == expected["bytes"],
                        "Original path/mode/blob/size API tuple differs")
        return self.blob(expected)

    def resolve(self, locator, expected):
        require(type(locator) is dict, "Explicit payload locator required")
        kind = locator.get("type")
        if kind == "json_text":
            require(pin(locator["container"]) in [pin(x) for x in self.spec["required_json_containers"]],
                    "Unlisted JSON container")
            value = pointer(self.json_blob(locator["container"]), locator["pointer"])
            require(type(value) is str, "JSON text locator did not select text")
            raw = verified(value.encode("utf-8"), locator["text_identity"])
        elif kind == "json_text_concat":
            require(locator.get("separator") == "" and type(locator.get("parts")) is list
                    and 1 <= len(locator["parts"]) <= 16, "Invalid text concatenation")
            fragments = []
            for part in locator["parts"]:
                require(part.get("type") == "json_text", "Nested concatenation is not permitted")
                fragments.append(self.resolve(part, part["text_identity"]).decode("utf-8"))
            raw = "".join(fragments).encode("utf-8")
        elif kind == "git_blob":
            raw = self.original_binary(locator, expected)
        else:
            raise RecoveryError("Unsupported payload locator")
        return verified(raw, expected)


    def tree(self, label, tree_id, expected_entries):
        oid(tree_id)
        raw = self.git(label, "ls-tree", "-r", "-t", "-l", "-z", "--full-tree", tree_id,
                       output_limit=256 * 1024 * 1024)
        require(raw.endswith(b"\0"), "Incomplete recursive tree listing")
        leaves, objects, paths = {}, {tree_id: "tree"}, set()
        for row in raw.split(b"\0")[:-1]:
            header, separator, path_raw = row.partition(b"\t")
            require(separator == b"\t", "Malformed tree record")
            fields = header.decode("ascii").split()
            require(len(fields) == 4, "Malformed long tree record")
            mode, kind, object_id, size = fields
            path = relative(path_raw.decode("utf-8"))
            oid(object_id)
            require(path not in paths, "Duplicate tree path")
            paths.add(path)
            require(kind in ("tree", "blob"), "Gitlinks or unsupported objects are not accepted")
            require(object_id not in objects or objects[object_id] == kind, "Object type conflict")
            objects[object_id] = kind
            if kind == "tree":
                require(mode == "040000" and size == "-", "Unexpected tree mode/size")
            else:
                require(mode in ("100644", "100755", "120000") and size.isdigit(), "Unexpected blob mode/size")
                leaves[path] = {"mode": mode, "type": "blob", "git_blob": object_id, "bytes": int(size)}
        require(len(leaves) == expected_entries, "Tracked entry count differs: " + label)
        return leaves, objects

    def local_blob(self, expected):
        expected = pin(expected)
        if expected["git_blob"] in self.blobs:
            return verified(self.blobs[expected["git_blob"]], expected)
        path = self.command("read-bound-blob", ["git", "cat-file", "blob", expected["git_blob"]],
                            output_limit=expected["bytes"] + 1)
        return verified(path.read_bytes(), expected)

    def native_inventory(self):
        manifest = self.json_blob(INVENTORY_MANIFEST)
        require(manifest.get("schema") == "p196.exact-native-inventory-text-parts.v1"
                and manifest["source_commit"] == BASE_COMMIT and manifest["source_tree"] == BASE_TREE,
                "Native inventory provenance differs")
        require({"git_blob": manifest["whole_git_blob"], "bytes": manifest["whole_bytes"],
                 "sha256": manifest["whole_sha256"]} == INVENTORY, "Whole native inventory pin differs")
        require(len(manifest["parts"]) == 9, "Native inventory part count differs")
        chunks, position = [], 0
        for part in manifest["parts"]:
            require(part["start"] == position and part["end"] - part["start"] == part["bytes"],
                    "Native inventory part offsets differ")
            chunks.append(self.blob(part))
            position = part["end"]
        raw = verified(b"".join(chunks), INVENTORY)
        fresh_file(self.root / "inputs" / "native-inventory.json", raw)
        document = parse_json(raw)
        rows = document["repository_inputs"]
        require(type(rows) is list and len(rows) == 7665, "Native inventory entry count differs")
        self.native_rows, self.native_by_path, unique = rows, {}, {}
        for row in rows:
            path = relative(row["path"])
            require(path not in self.native_by_path and row["type"] == "blob"
                    and row["mode"] in ("100644", "100755"), "Native tuple shape differs")
            expected = pin(row)
            require(expected["git_blob"] not in unique or unique[expected["git_blob"]] == expected,
                    "Inconsistent native object identities")
            unique[expected["git_blob"]] = expected
            self.native_by_path[path] = row
        self.native_objects = unique
        require("lean/README.md" not in self.native_by_path, "Historical inventory exclusion differs")

    def verify_native_content(self):
        ordered = sorted(self.native_objects)
        expected_output = sum(self.native_objects[x]["bytes"] + len(x) + 64 for x in ordered)
        require(expected_output <= MAX_CACHE, "Native content evidence exceeds bounded cache")
        output = self.command("native-content", ["git", "cat-file", "--batch"],
                              data=("\n".join(ordered) + "\n").encode("ascii"),
                              output_limit=expected_output, seconds=180)
        with output.open("rb") as stream:
            for object_id in ordered:
                expected = self.native_objects[object_id]
                header = stream.readline(160)
                require(header == (object_id + " blob " + str(expected["bytes"]) + "\n").encode(),
                        "Native batch header differs")
                body = stream.read(expected["bytes"])
                verified(body, expected)
                require(stream.read(1) == b"\n", "Native batch delimiter differs")
                self.budget()
            require(stream.read(1) == b"", "Unexpected native batch trailing data")
        self.receipt["native_content"] = {
            "distinct_objects": len(ordered), "entries": 7665,
            "raw_batch": {"path": str(output.relative_to(self.root)), **identify_file(output)},
            "all_bytes_sha256_git_equal": True, "scope": "Data equality; no native/Lean execution"}
        self.write_receipt()

    def native_boundary(self, label, leaves):
        for path, row in self.native_by_path.items():
            require(leaves.get(path) == {key: row[key] for key in ("mode", "type", "git_blob", "bytes")},
                    "Frozen native tuple differs at " + label + ": " + path)
        self.receipt["native_equality_boundaries"].append({
            "boundary": label, "entries": 7665, "all_path_mode_type_blob_size_equal": True,
            "content_sha256_basis": "Identical object IDs whose complete bytes were checked in native-content.",
            "native_execution": False})
        self.write_receipt()


    def validate_spec(self, spec):
        require(spec["schema"] == "p196.isolated-source-recovery-spec.v1"
                and spec["repository"] == REPOSITORY, "Recovery specification differs")
        require(spec["base"] == {"commit": BASE_COMMIT, "tree": BASE_TREE,
                                 "expected_tracked_entries": 18694}, "Base binding differs")
        boot = spec["bootstrap_v9"]
        require(pin(boot["manifest"]) == CHAIN
                and boot["carrier"] == {"commit": CARRIER_COMMIT, "tree": CARRIER_TREE}
                and boot["expected_commit"] == V9_COMMIT and boot["expected_tree"] == V9_TREE
                and boot["expected_tracked_entries"] == 18789, "V9 bridge differs")
        require(spec["v10_boundary"]["expected_tree"] == V10_TREE
                and spec["v10_boundary"]["expected_tracked_entries"] == 19008
                and pin(spec["v10_boundary"]["expected_map"]) == V10_MAP, "V10 boundary differs")
        post = spec["post83"]
        require(post["expected_tree"] == FINAL_TREE and post["expected_input_entries"] == 19008
                and post["expected_output_entries"] == 19091, "Observed V11 boundary differs")
        require(pin(post["map_transition"]["before"]) == V10_MAP
                and pin(post["map_transition"]["after"]) == FINAL_MAP
                and pin(post["map_transition"]["recipe"]["identity"]) == PURE_HELPER,
                "Pure report83 map recipe differs")
        require(pin(spec["native_input_equality"]["manifest"]) == INVENTORY_MANIFEST
                and pin(spec["native_input_equality"]["whole"]) == INVENTORY
                and spec["native_input_equality"]["expected_entries"] == 7665,
                "Native inventory binding differs")
        require([(x["id"], len(x["changes"]), x["expected_input_entries"], x["expected_output_entries"])
                 for x in spec["stages"]] == [
                     ("reference3", 3, 18789, 18789), ("report153", 153, 18789, 18942),
                     ("report62", 62, 18942, 19004), ("maintenance6", 6, 19004, 19008)],
                "Ordered recovery stages differ")
        changes = [item for stage in spec["stages"] + [post] for item in stage["changes"]]
        paths = [relative(x["path"]) for x in changes]
        require(len(changes) == 307 and len(set(paths)) == 307 and MAP_PATH not in paths,
                "Recovery payload path universe differs")
        require(len(post["changes"]) == 83 and len(spec["required_json_containers"]) == 21,
                "Post83 or JSON container count differs")
        require(sum(len(x["map_transition"]["hunks"]) for x in spec["stages"]) == 8,
                "Exact map splice count differs")
        require(all(x["mode"] == "100644" and x["before"]["kind"] in ("exact", "absent")
                    for x in changes), "Unexpected source-copy mode/preimage")
        require(sum(x["before"]["kind"] == "exact" for x in changes) == 5,
                "Exact replacement count differs")
        require(not set(paths).intersection(self.native_by_path), "Recovery payload intersects frozen native inputs")
        previous = pin(boot["expected_map"]["identity"])
        for stage in spec["stages"]:
            transition = stage["map_transition"]
            require(transition["path"] == MAP_PATH and transition["mode"] == "100644"
                    and pin(transition["before"]) == previous
                    and transition["offset_coordinates"] == "UTF8_BYTES_OF_STAGE_INPUT"
                    and transition["apply_order"] == "DESCENDING_OFFSET"
                    and transition["whole_map_parse_or_reserialization_permitted"] is False,
                    "Map transition contract differs")
            previous = pin(transition["after"])
        require(previous == V10_MAP and post["map_transition"]["path"] == MAP_PATH
                and post["map_transition"]["mode"] == "100644", "Final map chain differs")
        require(spec["original_binary_acquisition"]["total_blobs"] == 23,
                "Binary source universe differs")
        self.spec = spec

    def hydrate(self, commit, expected_tree, label):
        for flag in ([], ["--push"]):
            actual = self.git(label + "-origin", "remote", "get-url", *flag, "--all", "origin")
            require(actual == (ORIGIN + "\n").encode(), "Origin destination differs")
        self.git(label + "-fetch", "fetch", "--no-tags", "--depth=1", "--refetch", "--no-filter",
                 "--recurse-submodules=no", "origin", commit, seconds=240)
        require(self.git(label + "-type", "cat-file", "-t", commit) == b"commit\n", "Pinned object is not a commit")
        require(self.git(label + "-tree", "rev-parse", commit + "^{tree}").decode().strip() == expected_tree,
                "Pinned commit/tree differs")

    def bootstrap(self):
        self.git("initialize", "init", "--initial-branch=p196-source-recovery-unborn", str(self.repo),
                 cwd=self.work)
        self.git("origin", "remote", "add", "origin", ORIGIN)
        self.hydrate(BASE_COMMIT, BASE_TREE, "base")
        self.git("base-checkout", "checkout", "--detach", BASE_COMMIT, seconds=180)
        base_leaves, base_objects = self.tree("base-inventory", BASE_TREE, 18694)
        self.verify_native_content()
        self.native_boundary("base_f145", base_leaves)
        self.hydrate(CARRIER_COMMIT, CARRIER_TREE, "carrier")
        importer_path = self.root / "inputs" / "import_source_bundle.py"
        fresh_file(importer_path, self.blob(IMPORTER))
        chain_path = self.root / "inputs" / "original-v9-manifest.json"
        chain_raw = self.blob(CHAIN)
        fresh_file(chain_path, chain_raw)
        chain = parse_json(chain_raw)
        require(chain["candidate_commit"] == V9_COMMIT and chain["candidate_tree"] == V9_TREE
                and len(chain["bundles"]) == 2
                and sum(len(x["parts"]) for x in chain["bundles"]) == 34
                and sum(x["bytes"] for x in chain["bundles"]) == 6354031,
                "Original source bridge shape differs")
        require(all(part["carrier_commit"] == CARRIER_COMMIT
                    for bundle in chain["bundles"] for part in bundle["parts"]),
                "Unexpected external bridge carrier")
        original_receipt = self.root / "original-importer" / "source-transport.json"
        try:
            self.command("original-importer", [
                sys.executable, "-I", "-B", str(importer_path), str(chain_path),
                "--sha256", CHAIN["sha256"], "--expected-commit", V9_COMMIT,
                "--expected-tree", V9_TREE, "--receipt", str(original_receipt)],
                seconds=600, output_limit=16 * 1024 * 1024)
        finally:
            if original_receipt.is_file():
                self.receipt["original_importer_receipt"] = {
                    "path": str(original_receipt.relative_to(self.root)), **identify_file(original_receipt)}
                self.write_receipt()
        original = parse_json(original_receipt.read_bytes())
        require(original.get("status") == "source-transport-passed"
                and original.get("candidate_commit") == V9_COMMIT
                and original.get("candidate_tree") == V9_TREE
                and original.get("native_verification") == "not-run"
                and original.get("main_updated") is False, "Original CLI importer did not pass exact bridge")
        require(len(original["bundles"]) == 2, "Original importer did not retain both bundle results")
        require(self.git("v9-root", "rev-parse", V9_COMMIT + "^{tree}").decode().strip() == V9_TREE,
                "Final imported V9 tree differs")
        self.git("v9-checkout", "checkout", "--detach", V9_COMMIT, seconds=180)
        require(self.git("v9-worktree", "status", "--porcelain=v1", "-z", "--untracked-files=all") == b"",
                "Fresh V9 worktree is not clean")
        self.leaves, _objects = self.tree("v9-inventory", V9_TREE, 18789)
        self.native_boundary("v9", self.leaves)
        require(not self.index.exists(), "Fresh private index required")
        self.git("private-index", "read-tree", V9_TREE, private_index=True)
        require(self.git("private-root", "write-tree", private_index=True).decode().strip() == V9_TREE,
                "Private index V9 root differs")
        expected_map = self.spec["bootstrap_v9"]["expected_map"]
        require(self.leaves[MAP_PATH] == {
            "mode": "100644", "type": "blob", "git_blob": expected_map["identity"]["git_blob"],
            "bytes": expected_map["identity"]["bytes"]}, "V9 map tuple differs")
        self.map_bytes = self.local_blob(expected_map["identity"])
        self.base_objects, self.current_tree = base_objects, V9_TREE
        self.receipt["bootstrap"] = {"status": "EXACT_V9_SOURCE_IMPORTED", "commit": V9_COMMIT,
                                     "tree": V9_TREE, "tracked_entries": 18789, "native_execution": False}
        self.write_receipt()


    def splice_map(self, stage):
        transition = stage["map_transition"]
        raw = verified(self.map_bytes, transition["before"])
        binding = transition["splice_document"]
        document = parse_json(self.resolve(binding["locator"], binding["identity"]))
        hunks, previous_end, seen_offsets = [], 0, set()
        for number, item in enumerate(transition["hunks"]):
            require(item["index"] == number and type(item["offset_bytes"]) is int
                    and item["offset_bytes"] >= 0, "Invalid hunk coordinates")
            old, new = pointer(document, item["old"]["pointer"]), pointer(document, item["new"]["pointer"])
            require(type(old) is str and type(new) is str, "Map hunk must select strings")
            old = verified(old.encode("utf-8"), item["old"]["identity"])
            new = verified(new.encode("utf-8"), item["new"]["identity"])
            hunks.append((item["offset_bytes"], old, new))
        hunks.sort(key=lambda item: item[0])
        for offset, old, new in hunks:
            require(offset not in seen_offsets and offset >= previous_end
                    and offset + len(old) <= len(raw) and raw[offset:offset + len(old)] == old,
                    "Overlapping or changed map hunk preimage")
            previous_end = offset + len(old)
            seen_offsets.add(offset)
        result = raw
        for offset, old, new in reversed(hunks):
            result = result[:offset] + new + result[offset + len(old):]
        verified(result, transition["after"])
        delta, inverse = 0, []
        for offset, old, new in hunks:
            inverse.append((offset + delta, new, old))
            delta += len(new) - len(old)
        restored = result
        for offset, new, old in reversed(inverse):
            require(restored[offset:offset + len(new)] == new, "Map inverse preimage differs")
            restored = restored[:offset] + old + restored[offset + len(new):]
        require(restored == raw, "Complete map inverse differs")
        return result, {"method": "Exact existing byte splices; no whole-map JSON reserialization",
                        "hunks": len(hunks), "full_byte_inverse_equal": True,
                        "before": identify(raw), "after": identify(result)}


    def post83_map(self, stage):
        raw = verified(self.map_bytes, V10_MAP)
        helper_path = self.root / "inputs" / "pure_report83_map_formatter.py"
        fresh_file(helper_path, self.blob(PURE_HELPER))
        require(identify_file(helper_path) == PURE_HELPER, "Pure formatter file changed")
        module_spec = importlib.util.spec_from_file_location("p196_pure_report83_formatter", helper_path)
        module = importlib.util.module_from_spec(module_spec)
        sys.modules[module_spec.name] = module
        module_spec.loader.exec_module(module)
        self.formatter = module
        binding = stage["preservation_operations"]
        document = parse_json(self.resolve(binding["locator"], binding["identity"]))
        operations = document["operations"]
        require(type(operations) is list and len(operations) == 83
                and len(stage["preservation_rows"]) == 83, "Original83 operation/row count differs")
        row_files, targets = {}, set()
        for number, item in enumerate(stage["preservation_rows"]):
            require(item["operation_index"] == number and item["collection"] == "new_files"
                    and item["expected_before"] is None, "Original83 row ordering differs")
            filename = relative(item["operation_file"])
            require(filename not in row_files and operations[number]["after"]["file"] == filename,
                    "Original83 operation file differs")
            body = self.resolve(item["locator"], item["identity"])
            row = parse_json(body)
            require(row["path"] == item["target_path"] and row["path"] not in targets
                    and module.canon(row) == item["canonical_sha256"], "Original83 row identity differs")
            row_files[filename] = body
            targets.add(row["path"])
        require(targets == {x["path"] for x in stage["changes"]}, "Original83 target universe differs")
        result, hunks, _rows, summary = module.map_splices(raw, operations, row_files)
        verified(result, FINAL_MAP)
        require(len(result) - len(raw) == stage["map_transition"]["expected_append_bytes"] == 160626,
                "Original83 append length differs")
        derived = {"schema": "p196.isolated-source-recovery-map-derivation.v1",
                   "source_only": True, "original_transaction_recreated": False,
                   "helper": PURE_HELPER, "summary": summary, "hunks": hunks}
        record = self.save(self.root / "stages" / "report83-map-derivation.json", derived)
        return result, {"method": "Exact pinned pure map_splices helper", "derivation": record,
                        "before": identify(raw), "after": identify(result)}


    def apply_stage(self, stage, post83=False):
        self.budget()
        label = stage["id"]
        require(len(self.leaves) == stage["expected_input_entries"], "Stage input count differs")
        prepared, before_tree = [], self.current_tree
        for change in stage["changes"]:
            path = relative(change["path"])
            require(change["mode"] == "100644", "Unexpected source-copy mode")
            before = change["before"]
            if before["kind"] == "absent":
                require(path not in self.leaves, "Addition overwrites a tracked path")
                work_path = self.repo.joinpath(*PurePosixPath(path).parts)
                require(not work_path.exists() and not work_path.is_symlink(),
                        "Addition overwrites a working path")
            else:
                expected = pin(before["identity"])
                require(before["kind"] == "exact" and before["mode"] == "100644"
                        and self.leaves.get(path) == {
                            "mode": before["mode"], "type": "blob",
                            "git_blob": expected["git_blob"], "bytes": expected["bytes"]},
                        "Tracked preimage tuple differs")
                self.local_blob(expected)
            require(not any(str(parent) in self.leaves for parent in PurePosixPath(path).parents
                            if str(parent) != "."), "Target crosses a tracked file")
            prepared.append((path, self.resolve(change["after"]["locator"], change["after"]["identity"])))
        map_result, map_summary = self.post83_map(stage) if post83 else self.splice_map(stage)
        prepared.append((MAP_PATH, map_result))
        expected = dict(self.leaves)
        index_input = bytearray()
        for path, raw in prepared:
            identity = identify(raw)
            actual = self.git(label + "-hash", "hash-object", "-w", "--stdin", data=raw,
                              output_limit=128).decode().strip()
            require(actual == identity["git_blob"], "Written Git object identity differs")
            index_input.extend(("100644 " + actual + "\t" + path).encode("utf-8") + b"\0")
            expected[path] = {"mode": "100644", "type": "blob", "git_blob": actual, "bytes": len(raw)}
        require(len(expected) == stage["expected_output_entries"], "Stage output count differs")
        self.git(label + "-index", "update-index", "-z", "--index-info",
                 data=bytes(index_input), private_index=True)
        tree_id = self.git(label + "-tree", "write-tree", private_index=True).decode().strip()
        actual, _objects = self.tree(label + "-inventory", tree_id, stage["expected_output_entries"])
        require(actual == expected, "Unlisted path/mode/blob changed")
        self.leaves, self.current_tree, self.map_bytes = actual, tree_id, map_result
        if label == "maintenance6":
            require(tree_id == V10_TREE and len(actual) == 19008 and identify(map_result) == V10_MAP,
                    "Mandatory V10 tree/map boundary differs")
            require(len({x["git_blob"] for x in actual.values()}) == self.spec["v10_boundary"]["expected_distinct_blob_ids"],
                    "V10 distinct blob count differs")
            self.native_boundary("v10", actual)
        if post83:
            require(tree_id == FINAL_TREE and len(actual) == 19091 and identify(map_result) == FINAL_MAP,
                    "Observed V11 tree/map boundary differs")
            self.native_boundary("post83", actual)

        result = {"id": label, "status": "SOURCE_STAGE_RECONSTRUCTED", "before_tree": before_tree,
                  "after_tree": tree_id, "input_entries": stage["expected_input_entries"],
                  "output_entries": stage["expected_output_entries"], "payload_changes": len(stage["changes"]),
                  "only_listed_paths_changed": True, "map": map_summary,
                  "native_execution": False, "original_transaction_receipt": False}
        self.receipt["stages"].append(self.save(self.root / "stages" / (label + ".json"), result))
        self.write_receipt()


    def extract_document_rows(self):
        require(self.current_tree == FINAL_TREE and identify(self.map_bytes) == FINAL_MAP,
                "Document-row extraction requires exact restored V11")
        expected = {
            "docs/RESEARCH_GUIDE.md": ("1904c3fc9904e9d2aaea3d8362d503d3ab118236",
                                       "afc671380cb94c80ee0568715b3b33a537767ecf", 1),
            "docs/CURRENT_STATE.md": ("ff6e3dcfcb8a22469b6a21b332088518b9ef5a89",
                                      "7990be3c304524445fe4777acef1e0a2f55f3aba", 92),
            "docs/CHECKPOINTS.md": ("ce2c1a93e7eea3c796bbc354ac6c3f780a9dbf05",
                                    "54082543049ff334cfce955f47b9d495011f6d83", 57),
        }
        watched = {name: set(expected) for name in ("moves", "edits", "new_files")}
        document = self.formatter.scan_map(self.map_bytes, watched)
        collections = document["collections"]
        require(not set(expected).intersection(collections["moves"]["lookup"])
                and not set(expected).intersection(collections["moves"]["destinations"])
                and not set(expected).intersection(collections["new_files"]["lookup"]),
                "Document selectors also occur outside edits")
        rows = []
        for path, (old, new, count) in expected.items():
            require(path in collections["edits"]["selected"], "Required document edit is absent")
            value = collections["edits"]["selected"][path]
            require(value["old_blob"] == old and value["new_blob"] == new
                    and value["old_mode"] == value["new_mode"] == "100644"
                    and type(value["content_edits"]) is list and len(value["content_edits"]) == count,
                    "Document edit binding differs")
            span = collections["edits"]["lookup"][path]
            raw = self.map_bytes[span.start:span.end]
            require(parse_json(raw) == value, "Existing formatter row span differs")
            rows.append({"path": path, "value": value, "observed_content_edit_count": count,
                         "observed_utf8_byte_span": {"start": span.start, "end": span.end},
                         "observed_raw_row": identify(raw), "raw_row_utf8": raw.decode("utf-8")})
        output = {
            "schema": "p196.recovered-current-document-edit-rows.v1",
            "provenance": "New read-only observation after exact isolated V11 recovery",
            "source_tree": FINAL_TREE, "source_map": FINAL_MAP, "tracked_entries": 19091,
            "source_specification": SPEC, "formatter": PURE_HELPER,
            "original_execution_or_original_row_digest_claim": False,
            "row_values_and_dictionary_key_order_preserved": True, "rows": rows,
        }
        raw = (json.dumps(output, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode("utf-8")
        path = self.root / "output" / "current-document-edit-rows.json"
        fresh_file(path, raw)
        self.receipt["read_only_document_rows"] = {
            "path": str(path.relative_to(self.root)), **identify(raw), "rows": 3,
            "new_recovery_observation_only": True}
        self.write_receipt()


    def export_current_document_bodies(self):
        self.budget()
        require(self.current_tree == FINAL_TREE and len(self.leaves) == 19091
                and identify(self.map_bytes) == FINAL_MAP,
                "Document exports require exact restored V11 tree/map/count")
        files = []
        for ordinal, (source_path, object_id, size, output_name) in enumerate(
                CURRENT_DOCUMENT_EXPORTS, 1):
            expected_leaf = {"mode": "100644", "type": "blob",
                             "git_blob": object_id, "bytes": size}
            require(self.leaves.get(source_path) == expected_leaf,
                    "Exact document tree path/mode/blob/size differs")
            raw = self.git("export-current-document-%d" % ordinal,
                           "cat-file", "blob", object_id,
                           seconds=15, output_limit=size + 1)
            actual = identify(raw)
            require(actual["git_blob"] == object_id and actual["bytes"] == size,
                    "Exact restored document body differs")
            require(raw.decode("utf-8", errors="strict").encode("utf-8") == raw,
                    "Document export is not exact strict UTF8")
            path = self.root / output_name
            fresh_file(path, raw)
            require(identify_file(path) == actual, "Document custody readback differs")
            files.append({"path": output_name, **actual,
                          "source_tree": FINAL_TREE, "source_path": source_path,
                          "source_git_mode": "100644", "source_type": "blob",
                          "sha256_observation": "New exact recovered-body observation"})
        self.receipt["read_only_current_documents"] = {
            "source_tree": FINAL_TREE, "source_map": FINAL_MAP,
            "tracked_entries": 19091, "files": files, "strict_utf8": True,
            "new_recovery_observation_only": True,
            "original_execution_receipts_recreated": False}
        self.write_receipt()

    def transmit_current_document_text(self):
        self.budget()
        require(self.current_tree == FINAL_TREE and len(self.leaves) == 19091
                and identify(self.map_bytes) == FINAL_MAP,
                "Text transmission requires exact restored V11 tree/map/count")
        rows = self.receipt["read_only_document_rows"]
        documents = self.receipt["read_only_current_documents"]["files"]
        require(rows["path"] == TEXT_EXPORT_FILES[0] and rows["rows"] == 3
                and type(documents) is list and len(documents) == 2
                and tuple(item["path"] for item in documents) == TEXT_EXPORT_FILES[1:],
                "Exact three-file transmission allowlist differs")
        expected_files = (rows, *documents)
        captured, raw_total = [], 0
        credential = self.token.encode("utf-8")
        basic_credential = base64.b64encode(b"x-access-token:" + credential)
        for ordinal, (name, expected) in enumerate(zip(TEXT_EXPORT_FILES, expected_files), 1):
            self.budget()
            expected = pin(expected)
            require(0 < expected["bytes"] <= MAX_TEXT_EXPORT_BYTES - raw_total,
                    "Allowlisted text aggregate exceeds eight MiB")
            path = self.root / name
            require(path.parent == self.root / "output"
                    and not path.parent.is_symlink() and not path.is_symlink()
                    and path.is_file(), "Regular allowlisted evidence file required")
            with path.open("rb") as stream:
                raw = stream.read(expected["bytes"] + 1)
            require(identify(raw) == expected, "Allowlisted evidence identity changed")
            require(raw.decode("utf-8", errors="strict").encode("utf-8") == raw,
                    "Allowlisted evidence is not exact strict UTF8")
            require(credential not in raw and basic_credential not in raw,
                    "Credential material in allowlisted text export")
            raw_total += len(raw)
            count = (len(raw) + TEXT_EXPORT_CHUNK_BYTES - 1) // TEXT_EXPORT_CHUNK_BYTES
            metadata = {"file_ordinal": ordinal, "file_count": len(TEXT_EXPORT_FILES),
                        "path": name, "identity": expected, "part_count": count,
                        "chunk_bytes": TEXT_EXPORT_CHUNK_BYTES,
                        "body_encoding": "base64", "decoded_encoding": "utf-8"}
            captured.append((metadata, raw))
        lines, wire_bytes = [], 0

        def append(kind, **fields):
            nonlocal wire_bytes
            value = {"marker": "P196_SOURCE_RECOVERY_TEXT_V1", "kind": kind, **fields}
            line = json.dumps(value, ensure_ascii=True, separators=(",", ":"),
                              allow_nan=False)
            encoded = line.encode("ascii") + b"\n"
            require(len(encoded) <= MAX_TEXT_EXPORT_LINE_BYTES,
                    "Text transmission line exceeds fixed byte bound")
            wire_bytes += len(encoded)
            require(wire_bytes <= MAX_TEXT_EXPORT_BYTES,
                    "Complete text transmission exceeds eight MiB")
            lines.append(line)

        append("BEGIN", file_count=len(TEXT_EXPORT_FILES), total_decoded_bytes=raw_total,
               source_tree=FINAL_TREE, source_map=FINAL_MAP, tracked_entries=19091,
               scope="Read-only recovered text; no execution or native acceptance")
        for metadata, raw in captured:
            append("FILE_BEGIN", **metadata)
            for part_ordinal, start in enumerate(range(0, len(raw), TEXT_EXPORT_CHUNK_BYTES), 1):
                self.budget()
                chunk = raw[start:start + TEXT_EXPORT_CHUNK_BYTES]
                append("CHUNK", file_ordinal=metadata["file_ordinal"],
                       part_ordinal=part_ordinal, part_count=metadata["part_count"],
                       decoded_bytes=len(chunk), sha256=hashlib.sha256(chunk).hexdigest(),
                       data_base64=base64.b64encode(chunk).decode("ascii"))
            append("FILE_END", **metadata, complete=True)
        append("END", file_count=len(TEXT_EXPORT_FILES), total_decoded_bytes=raw_total,
               complete=True)
        wire = ("\n".join(lines) + "\n").encode("ascii")
        require(len(wire) == wire_bytes, "Text transmission wire accounting differs")
        summary = {
            "marker": "P196_SOURCE_RECOVERY_TEXT_V1", "status": "PREPARED",
            "files": [metadata for metadata, _ in captured],
            "total_decoded_bytes": raw_total, "wire_identity": identify(wire),
            "line_count": len(lines), "max_line_bytes": MAX_TEXT_EXPORT_LINE_BYTES,
            "raw_and_wire_limit_bytes": MAX_TEXT_EXPORT_BYTES,
            "payload_is_in_stdout_not_summary": True,
            "original_execution_or_native_acceptance_claim": False}
        self.receipt["read_only_text_transmission"] = summary
        self.write_receipt()
        for line in lines:
            self.budget()
            print(line, flush=True)
        summary["status"] = "EMITTED"
        self.write_receipt()

    def output_pack(self):
        leaves, target = self.tree("final-closure", self.current_tree, 19091)
        require(leaves == self.leaves and self.current_tree == FINAL_TREE, "Final tree changed")
        all_objects = dict(self.base_objects)
        for object_id, kind in target.items():
            require(object_id not in all_objects or all_objects[object_id] == kind, "Closure type conflict")
            all_objects[object_id] = kind
        ordered = sorted(all_objects)
        raw = self.git("closure-metadata", "cat-file", "--batch-check",
                       data=("\n".join(ordered) + "\n").encode("ascii"),
                       output_limit=(len(ordered) + 1) * 160)
        lines = raw.decode("ascii").splitlines()
        require(len(lines) == len(ordered), "Closure metadata count differs")
        metadata = {}
        for object_id, line in zip(ordered, lines):
            fields = line.split(" ")
            require(len(fields) == 3 and fields[0] == object_id and fields[1] == all_objects[object_id]
                    and fields[2].isdigit(), "Closure contains missing/wrong-type object")
            metadata[object_id] = {"type": fields[1], "bytes": int(fields[2])}
        delta = sorted(set(target) - set(self.base_objects))
        require(delta and FINAL_TREE in delta and BASE_TREE not in delta
                and len(delta) <= len(target), "Invalid explicit delta object universe")
        objects_raw = ("\n".join(delta) + "\n").encode("ascii")
        fresh_file(self.root / "output" / "pack-object-list.txt", objects_raw)
        pack_path = self.root / "output" / "source-tree.delta.pack"
        self.command("delta-pack", ["git", "pack-objects", "--stdout", "--no-reuse-delta",
                                   "--window=0", "--threads=1"],
                     data=objects_raw, seconds=240, output_limit=MAX_PACK, output_path=pack_path)
        require(pack_path.stat().st_size <= MAX_PACK, "Pack exceeds one GiB")
        index_path = self.root / "output" / "source-tree.delta.idx"
        checksum = self.git("delta-index", "index-pack", "--strict", "--index-version=2",
                            "-o", str(index_path), str(pack_path), seconds=180).decode().strip()
        oid(checksum)
        listing = self.git("delta-membership", "verify-pack", "-v", str(index_path),
                           seconds=180, output_limit=(len(delta) + 20) * 256).decode("ascii")
        members = {}
        for line in listing.splitlines():
            fields = line.split()
            if fields and re.fullmatch(r"[0-9a-f]{40}", fields[0]):
                require(len(fields) == 5 and fields[1] in ("tree", "blob")
                        and fields[2].isdigit() and fields[0] not in members,
                        "Unexpected delta pack object record")
                members[fields[0]] = {"type": fields[1], "bytes": int(fields[2])}
        require(members == {key: metadata[key] for key in delta},
                "Standard Git pack membership differs from exact target-minus-base closure")
        closure = {
            "schema": "p196.source-recovery-explicit-tree-closures.v1",
            "base_tree": BASE_TREE, "target_tree": FINAL_TREE,
            "base": [{"git_object": key, **metadata[key]} for key in sorted(self.base_objects)],
            "target": [{"git_object": key, **metadata[key]} for key in sorted(target)],
            "delta": [{"git_object": key, **metadata[key]} for key in delta],
            "history_walk": False, "commit_objects_included": False,
        }
        closure_record = self.save(self.root / "output" / "object-closures.json", closure)
        manifest = {
            "schema": "p196.source-recovery-tree-delta.v1", "source_only": True,
            "required_base_commit": BASE_COMMIT, "required_base_tree": BASE_TREE,
            "required_base_complete_tree_objects": True,
            "recovered_tree": FINAL_TREE, "tracked_entries": 19091, "map": FINAL_MAP,
            "specification": SPEC, "native_inventory_manifest": INVENTORY_MANIFEST,
            "native_input_entries_equal": 7665, "native_verification": "not-run",
            "pack": {"path": pack_path.name, **identify_file(pack_path), "git_pack_checksum": checksum},
            "index": {"path": index_path.name, **identify_file(index_path)},
            "explicit_object_list": {"path": "pack-object-list.txt", **identify(objects_raw)},
            "object_closures": closure_record, "delta_objects": len(delta),
            "standard_git_index_pack_and_verify_pack_membership_equal": True,
            "producer_scope": "Explicit target tree closure minus exact f145 tree closure; no revisions or ancestry traversal",
            "main_updated": False, "remote_ref_published": False,
            "final_S_T_P_C_or_native_acceptance_claim": False,
        }
        self.receipt["restoration_manifest"] = self.save(
            self.root / "output" / "source-restoration-manifest.json", manifest)
        self.receipt["recovered_source"] = {
            "tree": FINAL_TREE, "tracked_entries": 19091, "map": FINAL_MAP,
            "private_index": True, "worktree_remains_at_imported_V9": True,
            "source_commit_created": False, "native_execution": False}
        self.write_receipt()


    def restore(self):
        self.spec = self.json_blob(SPEC)
        self.native_inventory()
        self.validate_spec(self.spec)
        self.receipt["runtime"] = {
            "python": sys.version, "git": self.git("git-version", "--version", cwd=self.work).decode().strip(),
            "native_inventory_controls_are_runtime_fingerprint": False}
        self.write_receipt()
        self.bootstrap()
        for stage in self.spec["stages"]:
            self.apply_stage(stage)
        self.apply_stage(self.spec["post83"], post83=True)
        self.extract_document_rows()
        self.export_current_document_bodies()
        self.transmit_current_document_text()
        self.output_pack()
        require(self.git("final-private-root", "write-tree", private_index=True).decode().strip() == FINAL_TREE,
                "Final private index root changed")
        require(self.git("final-head", "rev-parse", "HEAD").decode().strip() == V9_COMMIT,
                "Isolated checkout HEAD changed")
        require(self.git("final-worktree", "status", "--porcelain=v1", "-z", "--untracked-files=all") == b"",
                "Isolated ordinary V9 worktree/index changed")
        require(self.git("final-refs", "for-each-ref", "--format=%(objectname) %(refname)") == b"",
                "Unexpected local named ref was created")
        for name, expected in (("import_source_bundle.py", IMPORTER),
                               ("pure_report83_map_formatter.py", PURE_HELPER),
                               ("original-v9-manifest.json", CHAIN), ("native-inventory.json", INVENTORY)):
            require(identify_file(self.root / "inputs" / name) == expected, "Pinned retained input changed")
        self.budget()

    def finish(self, primary=None):
        signal.setitimer(signal.ITIMER_REAL, 0)
        def hard_deadline(_signum, _frame):
            if self.active is not None and self.active.poll() is None:
                try:
                    os.killpg(self.active.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            os.write(2, b"P196_SOURCE_RECOVERY_HARD_DEADLINE exit=124\n")
            os._exit(124)
        signal.signal(signal.SIGALRM, hard_deadline)
        signal.setitimer(signal.ITIMER_REAL, max(0.001, self.started + TOTAL_SECONDS - time.monotonic()))
        cleanup_error = None
        try:
            self.stop_child()
        except BaseException as error:
            cleanup_error = type(error).__name__ + ": " + str(error)[:1000]
        self.receipt.update(
            status="SOURCE_RECOVERY_PASSED" if primary is None and cleanup_error is None else "SOURCE_RECOVERY_FAILED",
            finished_at=now(), elapsed_seconds=time.monotonic() - self.started,
            command_count=len(self.commands), api_request_count=len(self.requests),
            actual_native_runs=0, actual_remote_ref_writes=0)
        if primary is not None:
            self.receipt["primary_error"] = {"type": type(primary).__name__, "message": str(primary)[:4096]}
        if cleanup_error:
            self.receipt["cleanup_error"] = cleanup_error
        try:
            self.receipt["command_ledger"] = self.save(self.root / "command-ledger.json", self.commands)
            self.receipt["api_ledger"] = self.save(self.root / "api-ledger.json", self.requests)
            members, total = [], 0
            for path in sorted(self.root.rglob("*")):
                require(not path.is_symlink(), "Unexpected custody symlink")
                if not path.is_file() or path.name in ("recovery-receipt.json", "recovery-receipt.pending"):
                    continue
                identity = identify_file(path)
                total += identity["bytes"]
                require(total <= MAX_ARTIFACT, "Custody artifact exceeds total byte bound")
                members.append({"path": str(path.relative_to(self.root)), **identity})
            self.receipt["custody_inventory"] = self.save(self.root / "custody-inventory.json", {
                "schema": "p196.source-recovery-custody-inventory.v1", "members": members,
                "total_bytes": total, "excludes_self_and_mutable_summary_receipt": True})
            self.write_receipt()
        except BaseException as error:
            self.receipt["status"] = "SOURCE_RECOVERY_FAILED"
            self.receipt["custody_error"] = {"type": type(error).__name__, "message": str(error)[:4096]}
            try:
                self.write_receipt()
            except BaseException:
                pass
        print("P196_SOURCE_RECOVERY_RECEIPT_BEGIN", flush=True)
        raw = json_bytes(self.receipt)
        if len(raw) <= MAX_RECEIPT:
            print(raw.decode(), end="", flush=True)
        else:
            print(json.dumps({"status": "SOURCE_RECOVERY_FAILED", "error": "Summary bound exceeded"}), flush=True)
            self.receipt["status"] = "SOURCE_RECOVERY_FAILED"
        print("P196_SOURCE_RECOVERY_RECEIPT_END", flush=True)
        signal.setitimer(signal.ITIMER_REAL, 0)
        return 0 if self.receipt["status"] == "SOURCE_RECOVERY_PASSED" else 1

def interrupted(signum, _frame):
    raise RecoveryError("Recovery interrupted by signal " + str(signum))

def main():
    require(sys.flags.optimize == 0, "Optimized Python execution is not permitted")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-root", required=True, type=Path)
    parser.add_argument("--work-root", required=True, type=Path)
    args = parser.parse_args()
    temporary = Path(os.environ["RUNNER_TEMP"])
    require(temporary.is_absolute() and temporary.resolve() == temporary, "Canonical runner temporary root required")
    expected_root = temporary / "p196-source-recovery" / "evidence"
    expected_work = temporary / "p196-source-recovery-work"
    require(args.evidence_root == expected_root and args.work_root == expected_work,
            "Only the dedicated recovery directories are permitted")
    require(not expected_root.exists() and not expected_root.is_symlink()
            and not expected_work.exists() and not expected_work.is_symlink(),
            "Fresh isolated evidence/work directories required")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == BRANCH, "Unexpected recovery execution context")
    controller = oid(os.environ["GITHUB_SHA"])
    require(os.environ.get("GITHUB_JOB") == "source_recovery", "Unexpected recovery job")
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    require(run_id.isdigit() and attempt.isdigit() and int(attempt) >= 1, "Invalid provider run identity")
    token = os.environ.get("GITHUB_TOKEN", "")
    require(token and "\n" not in token and "\r" not in token, "Read-only workflow credential required")
    expected_root.mkdir(mode=0o700)
    expected_work.mkdir(mode=0o700)
    recovery = Recovery(expected_root, expected_work, token)
    recovery.receipt["execution"] = {
        "repository": REPOSITORY, "event": "push", "controller_commit": controller,
        "controller_ref": BRANCH, "run_id": run_id, "run_attempt": int(attempt),
        "authority": "Observed workflow environment; root activation authority is separate.",
        "job": "source_recovery"}
    recovery.receipt["runner_source"] = identify_file(Path(__file__))
    fresh_file(expected_root / "inputs" / "recovery-runner.py", Path(__file__).read_bytes())
    recovery.write_receipt()
    for name in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
        signal.signal(name, interrupted)
    signal.setitimer(signal.ITIMER_REAL, max(1, recovery.deadline - time.monotonic()))
    primary = None
    try:
        recovery.restore()
    except BaseException as error:
        primary = error
    return recovery.finish(primary)

if __name__ == "__main__":
    raise SystemExit(main())
