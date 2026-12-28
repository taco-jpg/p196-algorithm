#!/usr/bin/env python3
"""One fixed frontier2651 Git-pack publication. No REST tree writes or Lean."""
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import tempfile
import time

REPOSITORY = "taco-jpg/p196-algorithm"
URL = "https://github.com/" + REPOSITORY + ".git"
BRANCH = "maintenance/frontier2651-native-git-control301-f22-r1"
CUSTODY = "maintenance/frontier2651-native-git-custody301-f22-r1"
BASE_COMMIT = "3e8b9797732e7011a3dcf77a655dffc6ad119228"
BASE_TREE = "43e5382935f8fc7361968c1f1f23f61b0b2a62ad"
TARGET_TREE = "360bbb840e2cbefccff3ccc997d01358b24d45bc"
WORKFLOW_PATH = ".github/workflows/frontier2651-native-git.yml"
INPUT_PIN = {"bytes":118055,"sha256":"ed5021c10934f3533a5f2a2ce587451b55ff6a84a39324a43922ddbc35863f4c","git_blob":"72ddddc9bb246dd0f95f55b669914fbc614012cb"}
COMPOSITION_PIN = {"git_blob":"b14bd22fe67c873f25bff2af46daadf63297db33","bytes":4499405,"sha256":"4b42966727957eae1fc6311c184ced417e491d35de8f285249ef589f47e9b840"}
ASSEMBLY_FENCE = 20
TRANSPORT_FENCE = 22
PROCESS_SECONDS = 240
MAX_STREAM = 1048576
MAX_OUTPUT = 4194304
MAX_EVIDENCE = 8388608
EVIDENCE_RESERVE = 4096
MAX_GIT_STORAGE = 536870912
MAX_COMMANDS = 512
MAX_CONTROLLER_BYTES = 536870912
MAX_COMPOSITION_BYTES = 8388608
MAX_PAYLOAD_BYTES = 13749295
SHA = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
PIN_ENV = ("MANIFEST", "ROOT_SOURCE", "AUTHORITY")
FIXED_NAMES = ("pack_transport.py", "test_pack_transport.py", "input.json", "composition.json")
MESSAGE = "Preserve the exact 2651 subject source and history additions\n"
NATIVE_GIT_ONLY = True


class Stop(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Stop(message)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def valid_pin(pin, limit=16777216):
    return (isinstance(pin, dict) and set(pin) == {"bytes", "sha256", "git_blob"}
            and type(pin["bytes"]) is int and 0 <= pin["bytes"] <= limit
            and isinstance(pin["sha256"], str) and SHA256.fullmatch(pin["sha256"])
            and isinstance(pin["git_blob"], str) and SHA.fullmatch(pin["git_blob"]))


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs)


def encode(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=True, separators=(",", ":")) + "\n").encode("utf-8")


def read_regular(path, limit):
    require(not path.is_symlink(), "symlink input")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
                and before.st_size <= limit, "regular input size/link bound")
        raw = stream.read(limit + 1)
        after = os.fstat(stream.fileno())
    keys = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns", "st_mode", "st_nlink")
    require(all(getattr(before, k) == getattr(after, k) for k in keys), "input changed while read")
    require(len(raw) == before.st_size and len(raw) <= limit, "incomplete or excessive input")
    return raw


def checked_file(path, expected, limit=2097152):
    require(valid_pin(expected, limit), "invalid file pin")
    raw = read_regular(path, limit)
    require(identity(raw) == expected, "whole file identity mismatch: " + str(path))
    return raw


def env_pin(prefix):
    raw_bytes = os.environ.get(prefix + "_BYTES", "")
    require(re.fullmatch(r"[0-9]{1,8}", raw_bytes) is not None, "missing rendered byte count")
    value = {"git_blob": os.environ.get(prefix + "_GIT", ""), "bytes": int(raw_bytes),
             "sha256": os.environ.get(prefix + "_SHA256", "")}
    require(valid_pin(value, 2097152), "missing rendered pin")
    return value


def iso_time(value):
    require(isinstance(value, str) and value.endswith("Z"), "UTC timestamp required")
    return datetime.datetime.fromisoformat(value[:-1] + "+00:00").timestamp()


def safe_path(value, empty=False):
    require(isinstance(value, str) and value.isascii() and len(value) <= 1024,
            "ASCII bounded relative path")
    if empty and value == "":
        return value
    require(value and not value.startswith("/") and "\\" not in value
            and all(p not in ("", ".", "..") for p in value.split("/"))
            and not any(ord(c) < 32 or ord(c) == 127 for c in value), "unsafe relative path")
    return value


def tree_raw(rows):
    require(isinstance(rows, list) and len(rows) <= 128, "tree entry bound")
    names = set()
    ordered = []
    for row in rows:
        require(isinstance(row, dict) and set(row) == {"path", "mode", "type", "sha"}, "tree row shape")
        name = safe_path(row["path"])
        require("/" not in name and name not in names, "duplicate/non-basename tree child")
        names.add(name)
        require((row["mode"], row["type"]) in (("040000", "tree"), ("100644", "blob"), ("100755", "blob")),
                "tree mode/type")
        require(SHA.fullmatch(row["sha"]) is not None, "tree child SHA")
        ordered.append(row)
    ordered.sort(key=lambda r: (r["path"] + ("/" if r["type"] == "tree" else "")).encode())
    return b"".join((("40000" if r["mode"] == "040000" else r["mode"]) + " " + r["path"]).encode()
                    + b"\0" + bytes.fromhex(r["sha"]) for r in ordered)


def object_id(kind, raw):
    require(kind in ("blob", "tree", "commit"), "object type")
    return hashlib.sha1(kind.encode() + b" " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def validate_composition(c, subject):
    require(c["schema"] == "p196.fixed-frontier.complete-typed-tree-correspondence.v1", "composition schema")
    require(c["before"]["actual_commit"] is None and c["before"]["tree"] == BASE_TREE, "composition base")
    require(c["after"]["tree"] == TARGET_TREE and c["after"]["actual_commit"] is None, "composition target")
    require(c["counts"] == {"before_files": 26290, "additions": 2651, "payload_additions": 2649,
            "metadata_additions": 2, "modifications": 0, "deletions": 0, "after_files": 28941,
            "changed_raw_directories": 455, "new_raw_directories": 444,
            "preserved_immediate_boundaries": 76, "payload_bytes": 406744990,
            "total_added_bytes": 413226042}, "exact whole frontier counts")
    operations = []
    for row in c["operations"]:
        require(row["before"] is None and row["operation"] == "ADD", "addition-only original preimage")
        operations.append({**{k: row[k] for k in ("path", "mode", "type")}, **row["identity"]})
    nodes = [{"path": n["path"], "before": n["before_sha"], "after": n["after_sha"],
              "before_entries": [{k: r[k] for k in ("path", "mode", "type", "sha")} for r in n["before_entries"]],
              "after_entries": [{k: r[k] for k in ("path", "mode", "type", "sha")} for r in n["after_entries"]]}
             for n in c["nodes"]]
    require(len(operations) == 2651 and len(nodes) == 455, "exact operation/node count")
    ops = {}
    for row in operations:
        path = safe_path(row["path"])
        require(path.startswith("research/orbit196/") and path not in ops, "exact research-only unique additions")
        require(row["mode"] == "100644" and row["type"] == "blob"
                and valid_pin({k: row[k] for k in ("bytes", "sha256", "git_blob")}, MAX_PAYLOAD_BYTES), "addition typed pin")
        ops[path] = row
    require(len({x["git_blob"] for x in operations}) == 2651 and sum(x["bytes"] for x in operations) == 413226042,
            "exact payload identity/byte count")
    index, order = {}, {}
    for i, node in enumerate(nodes):
        path = safe_path(node["path"], empty=True)
        require(path not in index, "duplicate directory")
        require(object_id("tree", tree_raw(node["after_entries"])) == node["after"], "after raw tree")
        if node["before"] is None:
            require(node["before_entries"] == [], "absent before entries")
        else:
            require(object_id("tree", tree_raw(node["before_entries"])) == node["before"], "before raw tree")
        index[path], order[path] = node, i
    require(index[""]["before"] == BASE_TREE and index[""]["after"] == TARGET_TREE, "root pair")
    used_ops, used_nodes = set(), {""}
    for path, node in index.items():
        old = {r["path"]: r for r in node["before_entries"]}
        new = {r["path"]: r for r in node["after_entries"]}
        require(set(old) <= set(new), "no removed immediate entry")
        for name, row in new.items():
            child = path + "/" + name if path else name
            prior = old.get(name)
            if child in index:
                n = index[child]
                require(row == {"path": name, "mode": "040000", "type": "tree", "sha": n["after"]},
                        "changed child after link")
                expected = None if n["before"] is None else {
                    "path": name, "mode": "040000", "type": "tree", "sha": n["before"]}
                require(prior == expected and order[child] < order[path], "changed child before/order")
                require(child not in used_nodes, "duplicate directory link")
                used_nodes.add(child)
            elif child in ops:
                op = ops[child]
                require(prior is None and row == {
                    "path": name, "mode": op["mode"], "type": "blob", "sha": op["git_blob"]}, "addition preimage")
                require(child not in used_ops, "duplicate addition")
                used_ops.add(child)
            else:
                require(prior == row, "unselected entry changed")
    require(used_ops == set(ops) and used_nodes == set(index), "complete reachable operation/node coverage")
    require(subject["selected_nodes"] == [{"path": n["path"], "tree": n["after"],
            "server_presence_before": None} for n in nodes], "exact selected raw nodes with unknown server presence")
    require(sum(n["before"] is None for n in nodes) == 444
            and len(c["preserved_immediate_boundaries"]) == 76, "exact new-path and sibling counts")
    return operations, nodes


def validate_input(value):
    require(value["schema"] == "p196.frontier2651.native-git-pack.input.v1"
            and value["repository"] == REPOSITORY, "input schema/repository")
    require(value["control_branch"] == BRANCH and value["custody_branch"] == CUSTODY
            and value["controller_parent"] == BASE_COMMIT, "fixed branches/parent")
    require(value["base"] == {"commit": BASE_COMMIT, "tree": BASE_TREE, "files": 26290}, "fixed base")
    require(value["expected"] == {"tree": TARGET_TREE, "files": 28941, "additions": 2651,
                                  "modifications": 0, "deletions": 0, "payload_bytes": 413226042}, "fixed final delta")
    require(value["composition"] == COMPOSITION_PIN, "fixed whole composition")
    require(value["limits"]["assembly_fence"] == ASSEMBLY_FENCE
            and value["limits"]["transport_fence"] == TRANSPORT_FENCE
            and value["limits"]["max_git_commands"] == MAX_COMMANDS
            and value["limits"]["process_seconds"] == PROCESS_SECONDS, "compiled limits")
    require(all(v is None for v in value["actual"].values()), "source input has no fabricated actuals")
    return value


def validate_authority(authority, rendered, now=None):
    require(authority["schema"] == "p196.frontier2651.native-git-pack.authority.v1"
            and authority["issuer"] == "agent301" and authority["approved"] is True, "genuine finite authority")
    require(authority["repository"] == REPOSITORY and authority["control_branch"] == BRANCH
            and authority["custody_branch"] == CUSTODY and authority["controller_parent"] == BASE_COMMIT,
            "authority fixed branch/parent")
    require(authority["source"] == rendered["ROOT_SOURCE"] and authority["manifest"] == rendered["MANIFEST"]
            and authority["input"] == INPUT_PIN and authority["composition"] == COMPOSITION_PIN,
            "authority whole subjects")
    require(authority["assembly_fence"] == ASSEMBLY_FENCE and authority["transport_fence"] == TRANSPORT_FENCE,
            "authority current fences")
    require(authority["first_attempt_only"] is True and authority["event"] == "push"
            and authority["max_pushes"] == 1 and authority["max_fetches"] == 1
            and authority["max_ls_remote"] == 2 and authority["local_tree_objects"] == 455
            and authority["max_new_server_tree_subjects"] == 455
            and authority["server_tree_presence_before"] is None and authority["local_commits"] == 1
            and authority["main_updates"] == 0 and authority["rest_posts"] == 0
            and authority["original_requests"] == 0 and authority["native_lean_calls"] == 0, "finite endpoint scope")
    issued, expires = iso_time(authority["issued_at"]), iso_time(authority["expires_at"])
    now = time.time() if now is None else now
    require(issued <= now < expires and 0 < expires - issued <= 3600
            and expires - now >= PROCESS_SECONDS + 30, "authority time interval")
    return issued, expires


def controller_size(workflow_raw, manifest, rendered):
    total = (413226042 + len(workflow_raw) + sum(manifest["files"][name]["bytes"] for name in FIXED_NAMES)
             + sum(rendered[name]["bytes"] for name in PIN_ENV))
    require(total <= MAX_CONTROLLER_BYTES, "complete controller byte bound")
    return total


def admit(directory):
    rendered = {name: env_pin(name) for name in PIN_ENV}
    manifest = parse(checked_file(directory / "source-manifest.json", rendered["MANIFEST"]))
    require(manifest["schema"] == "p196.frontier2651.native-git-pack.source.v1"
            and manifest["repository"] == REPOSITORY and manifest["branch"] == BRANCH, "source manifest context")
    for name in FIXED_NAMES:
        checked_file(directory / name, manifest["files"][name],
                     MAX_COMPOSITION_BYTES if name == "composition.json" else 2097152)
    require(manifest["files"]["input.json"] == INPUT_PIN
            and manifest["files"]["composition.json"] == COMPOSITION_PIN, "compiled fixed file subjects")
    workflow_raw = read_regular(directory.parent / WORKFLOW_PATH, 65536)
    workflow = workflow_raw.decode("utf-8")
    for prefix in PIN_ENV:
        for field, suffix in (("git_blob", "GIT"), ("bytes", "BYTES"), ("sha256", "SHA256")):
            old = str(rendered[prefix][field])
            token = "__" + prefix + "_" + suffix + "__"
            line = "      " + prefix + "_" + suffix + ': "' + old + '"'
            replacement = "      " + prefix + "_" + suffix + ': "' + token + '"'
            require(workflow.count(line) == 1, "workflow rendered field multiplicity")
            workflow = workflow.replace(line, replacement, 1)
    require(identity(workflow.encode()) == manifest["workflow_template"], "whole workflow inverse")
    subject = validate_input(parse(checked_file(directory / "input.json", INPUT_PIN)))
    composition = parse(checked_file(directory / "composition.json", COMPOSITION_PIN, MAX_COMPOSITION_BYTES))
    operations, nodes = validate_composition(composition, subject)
    source = parse(checked_file(directory / "root-source.json", rendered["ROOT_SOURCE"]))
    require(source["schema"] == "p196.frontier2651.native-git-pack.root-source.v1"
            and source["issuer"] == "agent301" and source["decision"] == "APPROVED_SOURCE_ONLY", "genuine Root source")
    require(source["manifest"] == rendered["MANIFEST"] and source["input"] == INPUT_PIN
            and source["composition"] == COMPOSITION_PIN, "Root source exact subjects")
    require(valid_pin(source["independent_review"]) and valid_pin(source["root_review"]), "Root source evidence")
    authority = parse(checked_file(directory / "authority.json", rendered["AUTHORITY"]))
    issued, expires = validate_authority(authority, rendered)
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
            "actual workflow context")
    controller = os.environ.get("GITHUB_SHA", "")
    require(SHA.fullmatch(controller) is not None, "controller identity")
    event = parse(read_regular(Path(os.environ["GITHUB_EVENT_PATH"]), 1048576))
    require(event.get("created") is True and event.get("deleted") is False and event.get("forced") is False
            and event.get("after") == controller and event.get("ref") == "refs/heads/" + BRANCH
            and event.get("repository", {}).get("full_name") == REPOSITORY, "fresh first-push event")
    expected_files = {WORKFLOW_PATH: identity(workflow_raw)["git_blob"],
                      "controls/source-manifest.json": rendered["MANIFEST"]["git_blob"],
                      "controls/root-source.json": rendered["ROOT_SOURCE"]["git_blob"],
                      "controls/authority.json": rendered["AUTHORITY"]["git_blob"]}
    expected_files.update({"controls/" + name: manifest["files"][name]["git_blob"] for name in FIXED_NAMES})
    expected_files.update({"payloads/" + op["git_blob"]: op["git_blob"] for op in operations})
    require(len(expected_files) == 2659, "exact controller file count")
    controller_bytes = controller_size(workflow_raw, manifest, rendered)
    return subject, operations, nodes, authority, {
        "manifest": rendered["MANIFEST"], "source": rendered["ROOT_SOURCE"], "authority": rendered["AUTHORITY"],
        "controller": controller, "run_id": os.environ.get("GITHUB_RUN_ID"), "attempt": 1,
        "controller_bytes": controller_bytes, "expected_controller_files": expected_files}


class Evidence:
    def __init__(self, root):
        self.root = root
        require(root.is_dir() and not root.is_symlink(), "fixed evidence directory")
        self.total = 0
        self.names = set()

    def write(self, name, raw):
        require(re.fullmatch(r"[a-z0-9][a-z0-9_.-]{0,79}", name) is not None and name not in self.names,
                "fresh evidence basename")
        current = 0
        for child in self.root.iterdir():
            require(child.is_file() and not child.is_symlink(), "regular evidence files")
            current += child.stat().st_size
        require(len(raw) <= MAX_EVIDENCE and current + len(raw) <= MAX_EVIDENCE - EVIDENCE_RESERVE, "evidence aggregate bound")
        with (self.root / name).open("xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        self.names.add(name)
        self.total += len(raw)
        return identity(raw)

    def json(self, name, value):
        return self.write(name, encode(value))


def commit_parts(raw, expected_tree=None, sole_parent=None):
    require(len(raw) <= 65536 and b"\0" not in raw and b"\n\n" in raw, "commit raw shape")
    header = raw.split(b"\n\n", 1)[0].splitlines()
    tree = [line[5:].decode("ascii") for line in header if line.startswith(b"tree ")]
    parents = [line[7:].decode("ascii") for line in header if line.startswith(b"parent ")]
    require(len(tree) == 1 and SHA.fullmatch(tree[0]), "commit exact tree")
    require(all(SHA.fullmatch(p) for p in parents), "commit parent SHA")
    if expected_tree is not None:
        require(tree == [expected_tree], "commit selected tree")
    if sole_parent is not None:
        require(parents == [sole_parent], "commit sole parent")
    return {"tree": tree[0], "parents": parents}


def controller_rows(raw, expected):
    found = {}
    require(raw.endswith(b"\0"), "controller listing terminator")
    for item in raw[:-1].split(b"\0"):
        prefix, path = item.split(b"\t", 1)
        mode, kind, sha = prefix.decode("ascii").split(" ")
        path = path.decode("utf-8")
        require(path not in found and mode == "100644" and kind == "blob", "controller typed leaf")
        found[path] = sha
    require(found == expected, "complete controller leaf equality")
    return len(found)


def verify_diff(raw, operations):
    fields = raw.split(b"\0")
    require(fields[-1] == b"" and len(fields) == 5303, "2651 raw diff pairs")
    found = {}
    for i in range(0, len(fields) - 1, 2):
        prefix = fields[i].decode("ascii")
        path = fields[i + 1].decode("utf-8")
        values = prefix.split(" ")
        require(len(values) == 5 and values[0] == ":000000" and values[1] == "100644"
                and values[2] == "0" * 40 and values[4] == "A" and SHA.fullmatch(values[3]),
                "only whole-identity regular additions")
        require(path not in found, "duplicate diff path")
        found[path] = values[3]
    require(found == {op["path"]: op["git_blob"] for op in operations}, "complete selected 2651 difference")
    return {"additions": 2651, "modifications": 0, "deletions": 0, "base_files_accepted": 26290,
            "final_files_derived": 28941, "whole_raw_diff": identity(raw)}


def batch_trees(raw, expected):
    offset = 0
    for sha, body in expected:
        end = raw.find(b"\n", offset)
        require(end >= 0, "batch header")
        require(raw[offset:end] == (sha + " tree " + str(len(body))).encode(), "batch tree header")
        offset = end + 1
        require(raw[offset:offset + len(body)] == body and raw[offset + len(body):offset + len(body) + 1] == b"\n",
                "complete raw tree readback")
        offset += len(body) + 1
    require(offset == len(raw), "no missing/extra batch bytes")
    return len(expected)


def storage_size(root, concurrent=False):
    total, count = 0, 0
    def denied(error):
        if not (concurrent and isinstance(error, FileNotFoundError)):
            raise error
    for directory, dirs, files in os.walk(root, followlinks=False, onerror=denied):
        for name in dirs:
            require(not (Path(directory) / name).is_symlink(), "Git storage directory symlink")
        for name in files:
            p = Path(directory) / name
            require(not p.is_symlink(), "Git storage file symlink")
            try:
                s = p.stat()
            except FileNotFoundError:
                if concurrent:
                    continue
                raise
            require(stat.S_ISREG(s.st_mode), "Git storage regular file")
            total += s.st_size
            count += 1
            require(total <= MAX_GIT_STORAGE and count <= 30000, "Git storage byte/object bound")
    return {"bytes": total, "files": count}


class Git:
    def __init__(self, workspace, evidence, controller, token, expires):
        require(isinstance(token, str) and 20 <= len(token) <= 4096 and "\n" not in token, "job token")
        self.workspace, self.evidence, self.controller = workspace, evidence, controller
        self.token = token
        self.basic = base64.b64encode(("x-access-token:" + token).encode()).decode()
        self.expires = expires
        self.started = time.monotonic()
        self.calls, self.network, self.output = [], {}, 0
        self.push_commit = None
        require((workspace / ".git").is_dir() and not (workspace / ".git").is_symlink(), "owned Git directory")

    def allowed(self, args, kind):
        require(isinstance(args, list) and all(isinstance(a, str) and "\0" not in a for a in args), "literal Git argv")
        if kind == "fetch":
            require(args == ["fetch", "--no-tags", "--no-recurse-submodules", "--depth=2", "--filter=blob:none",
                             "--no-write-fetch-head", URL, self.controller], "fixed metadata fetch")
        elif kind in ("pre_ref", "post_ref"):
            require(args == ["ls-remote", "--refs", URL, "refs/heads/" + CUSTODY], "fixed custody ref read")
        elif kind == "push":
            require(self.push_commit is not None and args == [
                "push", "--porcelain", "--no-verify", "--thin",
                "--force-with-lease=refs/heads/" + CUSTODY + ":", URL,
                self.push_commit + ":refs/heads/" + CUSTODY], "one exact empty-lease push")
        else:
            permitted = args in (
                ["--version"], ["cat-file", "--batch"], ["ls-tree", "-r", "-z", self.controller],
                ["hash-object", "--no-filters", "-w", "--stdin-paths"],
                ["hash-object", "-t", "tree", "-w", "--stdin"],
                ["hash-object", "-t", "commit", "-w", "--stdin"],
                ["diff-tree", "-r", "--no-commit-id", "--raw", "-z", "--no-renames", "--no-ext-diff",
                 "--no-abbrev", BASE_TREE, TARGET_TREE])
            if len(args) == 3 and args[:2] == ["cat-file", "commit"]:
                permitted = SHA.fullmatch(args[2]) is not None
            require(kind == "local" and permitted, "local Git command allowlist")

    def run(self, args, data=b"", kind="local", seconds=10):
        self.allowed(args, kind)
        require(len(self.calls) < MAX_COMMANDS and len(data) <= 1048576, "Git operation/input cap")
        if kind != "local":
            require(kind not in self.network, "network operation cannot be repeated")
            self.network[kind] = 1
        remain = min(PROCESS_SECONDS - (time.monotonic() - self.started), self.expires - time.time())
        require(remain > 1, "Git authority/process deadline")
        seconds = min(seconds, remain)
        index = len(self.calls)
        record = {"index": index, "kind": kind, "args": list(args), "input": identity(data),
                  "input_complete_base64": base64.b64encode(data).decode(), "status": "STARTED",
                  "exit_code": None, "timeout": False, "overflow": False, "redacted_secret": False}
        self.calls.append(record)
        self.append_journal(record)
        env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"}
        env.update({"GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_TERMINAL_PROMPT": "0",
                    "GIT_ASKPASS": "/bin/false", "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1",
                    "GIT_OPTIONAL_LOCKS": "0", "GIT_ALLOW_PROTOCOL": "https", "GIT_LFS_SKIP_SMUDGE": "1",
                    "GIT_TRACE": "0", "GIT_TRACE_CURL": "0", "GIT_TRACE2": "0"})
        if kind != "local":
            env.update({"GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "http.https://github.com/.extraheader",
                        "GIT_CONFIG_VALUE_0": "AUTHORIZATION: basic " + self.basic})
        argv = ["git", "--no-lazy-fetch", "--no-replace-objects", "-c", "core.hooksPath=/dev/null",
                "-c", "core.attributesFile=/dev/null", "-c", "gc.auto=0", "-c", "maintenance.auto=false",
                "-c", "fetch.writeCommitGraph=false", "-c", "fetch.recurseSubmodules=false",
                "-c", "http.sslVerify=true", "-c", "credential.helper=", "-c", "pack.threads=1", "-c", "pack.windowMemory=64m",
                "-c", "pack.packSizeLimit=256m", "-c", "core.packedGitWindowSize=16m",
                "-c", "core.packedGitLimit=128m"] + args
        record["argv"] = argv
        proc = None
        failure = None
        out_raw, err_raw = b"", b""
        with tempfile.TemporaryFile() as inp, tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
            inp.write(data)
            inp.seek(0)
            start = time.monotonic()
            try:
                proc = subprocess.Popen(argv, cwd=self.workspace, env=env, stdin=inp, stdout=out, stderr=err,
                                        start_new_session=True)
                while proc.poll() is None:
                    if time.monotonic() - start > seconds:
                        record["timeout"] = True
                        break
                    if os.fstat(out.fileno()).st_size > MAX_STREAM or os.fstat(err.fileno()).st_size > MAX_STREAM:
                        record["overflow"] = True
                        break
                    if kind == "fetch":
                        storage_size(self.workspace / ".git" / "objects", concurrent=True)
                    time.sleep(0.05)
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGTERM)
                    try:
                        proc.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait(timeout=5)
            except BaseException as error:
                failure = type(error).__name__
                if proc is not None and proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait(timeout=5)
            record["exit_code"] = None if proc is None else proc.returncode
            record["elapsed_seconds"] = time.monotonic() - start
            record["stdout_observed_bytes"] = os.fstat(out.fileno()).st_size
            record["stderr_observed_bytes"] = os.fstat(err.fileno()).st_size
            out.seek(0)
            err.seek(0)
            out_raw, err_raw = out.read(MAX_STREAM + 1), err.read(MAX_STREAM + 1)
        record["overflow"] = record["overflow"] or len(out_raw) > MAX_STREAM or len(err_raw) > MAX_STREAM
        for label, raw in (("stdout", out_raw), ("stderr", err_raw)):
            for secret in (self.token.encode(), self.basic.encode()):
                if secret in raw:
                    raw = raw.replace(secret, b"[REDACTED_AUTH]")
                    record["redacted_secret"] = True
            record[label] = {"identity": identity(raw), "complete_base64": base64.b64encode(raw).decode(),
                             "complete": not record["overflow"] and not record["redacted_secret"]}
            if label == "stdout":
                out_raw = raw
            else:
                err_raw = raw
        self.output += len(out_raw) + len(err_raw)
        record["status"] = "COMPLETE" if failure is None else "EXCEPTION"
        record["exception_type"] = failure
        self.append_journal(record)
        require(failure is None and not record["timeout"] and not record["overflow"]
                and not record["redacted_secret"] and self.output <= MAX_OUTPUT
                and record["exit_code"] == 0, "Git command failed; full bounded custody retained")
        return out_raw

    def append_journal(self, record):
        raw = encode(record)
        path = self.evidence.root / "git-journal.jsonl"
        prior = path.stat().st_size if path.exists() else 0
        other = sum(p.stat().st_size for p in self.evidence.root.iterdir() if p.name != "git-journal.jsonl")
        require(prior + other + len(raw) <= MAX_EVIDENCE - EVIDENCE_RESERVE, "journal aggregate bound")
        with path.open("ab") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())


def payloads(workspace, operations):
    root = workspace / "payloads"
    require(root.is_dir() and not root.is_symlink(), "payload directory")
    expected = {op["git_blob"] for op in operations}
    require(set(os.listdir(root)) == expected, "exact 2651 payload filenames")
    result = []
    for op in operations:
        path = root / op["git_blob"]
        require(path.stat().st_mode & 0o111 == 0, "payload executable bit")
        raw = read_regular(path, MAX_PAYLOAD_BYTES)
        pin = {k: op[k] for k in ("bytes", "sha256", "git_blob")}
        require(identity(raw) == pin, "payload whole bytes")
        result.append({"path": op["path"], "controller_path": "payloads/" + op["git_blob"],
                       "identity": pin, "complete": True})
    return result


def perform(subject, operations, nodes, authority, admission, workspace, evidence, git):
    controller = admission["controller"]
    git.run(["--version"])
    controller_raw = git.run(["cat-file", "commit", controller])
    require(object_id("commit", controller_raw) == controller, "actual controller commit hash")
    commit_parts(controller_raw, sole_parent=BASE_COMMIT)
    evidence.write("controller-commit.raw", controller_raw)
    listing = git.run(["ls-tree", "-r", "-z", controller])
    controller_rows(listing, admission["expected_controller_files"])
    require(read_regular(workspace / ".git" / "HEAD", 1024).strip() == controller.encode(),
            "exact detached controller checkout")
    verified = payloads(workspace, operations)
    evidence.json("payload-identities.json", verified)
    require(sum(r["identity"]["bytes"] for r in verified) == 413226042, "actual payload total")
    git.run(["fetch", "--no-tags", "--no-recurse-submodules", "--depth=2", "--filter=blob:none",
             "--no-write-fetch-head", URL, controller], kind="fetch", seconds=90)
    storage = storage_size(workspace / ".git" / "objects")
    base_raw = git.run(["cat-file", "commit", BASE_COMMIT])
    require(object_id("commit", base_raw) == BASE_COMMIT, "base commit whole identity")
    commit_parts(base_raw, expected_tree=BASE_TREE)
    evidence.write("base-commit.raw", base_raw)
    before = [(n["before"], tree_raw(n["before_entries"])) for n in nodes if n["before"] is not None]
    before_batch = git.run(["cat-file", "--batch"], b"".join((sha + "\n").encode() for sha, _ in before))
    batch_trees(before_batch, before)
    paths = b"".join(("payloads/" + op["git_blob"] + "\n").encode() for op in operations)
    written = git.run(["hash-object", "--no-filters", "-w", "--stdin-paths"], paths)
    require(written.splitlines() == [op["git_blob"].encode() for op in operations], "actual Git blob write hashes")
    after = []
    for node in nodes:
        raw = tree_raw(node["after_entries"])
        value = git.run(["hash-object", "-t", "tree", "-w", "--stdin"], raw)
        require(value == (node["after"] + "\n").encode(), "actual Git raw tree hash")
        after.append((node["after"], raw))
    current = git.run(["cat-file", "--batch"], b"".join((sha + "\n").encode() for sha, _ in after))
    batch_trees(current, after)
    diff = git.run(["diff-tree", "-r", "--no-commit-id", "--raw", "-z", "--no-renames", "--no-ext-diff",
                    "--no-abbrev", BASE_TREE, TARGET_TREE])
    verified_diff = verify_diff(diff, operations)
    evidence.json("tree-closure.json", {
        "base": BASE_TREE, "target": TARGET_TREE, "raw_tree_objects": [
            {"path": n["path"], "git_tree": n["after"], "raw_bytes": len(raw),
             "sha256_raw": hashlib.sha256(raw).hexdigest(),
             "server_state_before": None}
            for n, (_, raw) in zip(nodes, after)],
        "selected_raw_objects_written": 455, "new_server_tree_subjects": None,
        "max_new_server_tree_subjects": 455, "verified_difference": verified_diff,
        "base_payload_bytes_rehashed": False, "all_selected_2651_payloads_rehashed": True})
    require(git.run(["ls-remote", "--refs", URL, "refs/heads/" + CUSTODY], kind="pre_ref", seconds=20) == b"",
            "custody branch must be genuinely absent")
    require(time.time() < iso_time(authority["expires_at"]), "authority expired before local commit")
    epoch = str(int(iso_time(authority["issued_at"])))
    actor = "P196 archive preservation <noreply@users.noreply.github.com>"
    commit_raw = ("tree " + TARGET_TREE + "\nparent " + BASE_COMMIT + "\nauthor " + actor + " " + epoch
                  + " +0000\ncommitter " + actor + " " + epoch + " +0000\n\n" + MESSAGE).encode()
    commit_sha = object_id("commit", commit_raw)
    require(git.run(["hash-object", "-t", "commit", "-w", "--stdin"], commit_raw)
            == (commit_sha + "\n").encode(), "one exact local commit")
    actual_commit = git.run(["cat-file", "commit", commit_sha])
    require(actual_commit == commit_raw, "complete local commit readback")
    commit_parts(actual_commit, expected_tree=TARGET_TREE, sole_parent=BASE_COMMIT)
    evidence.write("candidate-commit.raw", commit_raw)
    git.push_commit = commit_sha
    storage = storage_size(workspace / ".git" / "objects")
    require(time.time() < iso_time(authority["expires_at"]), "authority expired before push")
    git.run(["push", "--porcelain", "--no-verify", "--thin",
             "--force-with-lease=refs/heads/" + CUSTODY + ":", URL,
             commit_sha + ":refs/heads/" + CUSTODY], kind="push", seconds=90)
    remote = git.run(["ls-remote", "--refs", URL, "refs/heads/" + CUSTODY], kind="post_ref", seconds=20)
    require(remote == (commit_sha + "\trefs/heads/" + CUSTODY + "\n").encode(), "exact published custody ref")
    require(read_regular(workspace / ".git" / "HEAD", 1024).strip() == controller.encode(), "controller checkout retained")
    return {"commit": commit_sha, "tree": TARGET_TREE, "sole_parent": BASE_COMMIT,
            "custody_ref": "refs/heads/" + CUSTODY, "remote_ref_exact": True,
            "additions": 2651, "modifications": 0, "deletions": 0, "derived_final_files": 28941,
            "payload_bytes": 413226042, "raw_tree_count": 455, "new_server_tree_subjects": None,
            "max_new_server_tree_subjects": 455,
            "storage": storage, "git_network_operations": dict(git.network),
            "independent_actual_tree_review": None, "main_adoption": None, "native_acceptance": None}


def main():
    root = Path(os.environ["RUNNER_TEMP"]) / "frontier2651-native-git-evidence"
    require(os.environ.get("PACK_OUT") == str(root), "fixed evidence location")
    evidence = Evidence(root)
    report = {"schema": "p196.frontier2651.native-git-pack.result.v1", "status": "NOT_STARTED", "complete": False,
              "base_commit": BASE_COMMIT, "target_tree": TARGET_TREE, "admission": None, "publication": None,
              "exception": None, "rest_posts": 0, "original_requests": 0, "native_lean_calls": 0,
              "main_updates": 0, "exit_code": 1}
    git = None
    def expired(signum, frame):
        raise Stop("hard frontier2651 process deadline")
    signal.signal(signal.SIGALRM, expired)
    signal.signal(signal.SIGTERM, expired)
    signal.signal(signal.SIGINT, expired)
    signal.alarm(PROCESS_SECONDS)
    rc = 1
    try:
        directory = Path(__file__).resolve().parent
        subject, operations, nodes, authority, admission = admit(directory)
        report["admission"] = {k: v for k, v in admission.items() if k != "expected_controller_files"}
        evidence.json("admitted-authority.json", authority)
        git = Git(directory.parent, evidence, admission["controller"], os.environ.get("GITHUB_TOKEN"),
                  iso_time(authority["expires_at"]))
        report["status"] = "RUNNING_FIXED_NATIVE_GIT_TRANSPORT"
        report["publication"] = perform(subject, operations, nodes, authority, admission, directory.parent, evidence, git)
        report["status"] = "COMPLETE_EXACT_2651_CUSTODY_PUBLICATION"
        report["complete"] = True
        rc = 0
    except BaseException as error:
        report["status"] = "FAILED_PRESERVED_NO_RETRY"
        report["complete"] = False
        report["exception"] = {"type": type(error).__name__,
                               "message": str(error) if isinstance(error, Stop) else None}
    finally:
        signal.alarm(0)
        report["git_command_count"] = len(git.calls) if git is not None else 0
        report["git_network_operations"] = dict(git.network) if git is not None else {}
        report["exit_code"] = rc
        evidence.json("result.json", report)
        print(json.dumps({"status": report["status"], "complete": report["complete"], "exit_code": rc}), flush=True)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
