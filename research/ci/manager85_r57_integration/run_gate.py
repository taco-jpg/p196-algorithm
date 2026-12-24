#!/usr/bin/env python3
"""R57 gate: exact donors, canonical verifier, post-gate finite-branch transport; never main."""
import argparse
import ast
import base64
import contextlib
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import urllib.request

PACKET = "research/ci/manager85_r57_integration"
LEGACY = "research/ci/serotine57_t5_canonical"
REPO = "taco-jpg/p196-algorithm"
STARTUP_DOC_PATHS = (
    "docs/FILE_INDEX.md",
    "docs/FORMALIZATION_BACKLOG.md",
    "docs/catalog/files.csv",
    "docs/catalog/sources.json",
    "docs/catalog/summary.json",
    "docs/history/BRANCH_CONSOLIDATION_2026-12-24.md",
    "docs/history/branch-consolidation-2026-12-24.json",
)


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def checked_commit_inventory(observed, expected, label):
    for values in (observed, expected):
        need(isinstance(values, list) and values
             and all(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value) for value in values)
             and len(values) == len(set(values)), "Malformed or repeated historical revision: " + label)
    need(set(observed) == set(expected), "Unreviewed historical revision inventory: " + label)
    return set(observed)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def read(path):
    path = Path(path)
    need(not any(p.is_symlink() for p in (path, *path.parents)), "Symlink input rejected: " + str(path))
    need(path.is_file(), "Missing input: " + str(path))
    return path.read_bytes()


def rel(name):
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and str(p) == name and "\\" not in name,
         "Unsafe relative path")
    return Path(*p.parts)


def load(path):
    def unique(pairs):
        out = {}
        for k, v in pairs:
            need(k not in out, "Repeated JSON key")
            out[k] = v
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".pending")
    with tmp.open("w", encoding="utf-8") as stream:
        json.dump(value, stream, sort_keys=True, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(tmp, path)


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def limits():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))


def startup_root_entries(value, expected_members=17):
    need(isinstance(value, dict) and value.get("truncated") is False
         and isinstance(value.get("tree"), list) and len(value["tree"]) <= 4096
         and (expected_members is None or len(value["tree"]) == expected_members),
         "Startup tree is incomplete or has an unexpected member count")
    rows = {}
    modes = {"tree": {"040000"}, "blob": {"100644", "100755", "120000"}, "commit": {"160000"}}
    for row in value["tree"]:
        name = row.get("path")
        need(isinstance(name, str) and name not in ("", ".", "..") and "/" not in name
             and "\\" not in name and "\0" not in name and name not in rows,
             "Startup root has an invalid or repeated member")
        need(row.get("type") in modes and row.get("mode") in modes[row["type"]]
             and isinstance(row.get("sha"), str) and re.fullmatch(r"[0-9a-f]{40}", row["sha"]),
             "Startup root has an invalid mode, type, or object identity")
        rows[name] = {key: row[key] for key in ("path", "mode", "type", "sha")}
    ordered = sorted(rows.values(), key=lambda row: (row["path"] + ("/" if row["type"] == "tree" else "")).encode())
    raw = b"".join((row["mode"].lstrip("0") + " " + row["path"]).encode() + b"\0"
                   + bytes.fromhex(row["sha"]) for row in ordered)
    identity = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    need(identity == value.get("sha"), "Startup root object identity differs")
    return rows


def validate_startup_documents(manifest, observed_main, commit=None, comparison=None, root=None,
                               base_document_trees=None, observed_document_trees=None):
    base, policy = manifest["base_commit"], manifest["startup_main_policy"]
    need(policy["allowed_modified_paths"] == list(STARTUP_DOC_PATHS)
         and policy["max_compare_files"] == 299 and policy["observed_main_is_build_input"] is False,
         "Startup document allowance differs from the reviewed scope")
    expected = startup_root_entries(policy["base_root"])
    need(policy["base_root"]["sha"] == manifest["base_root_tree"], "Frozen startup root differs")
    need(isinstance(observed_main, str) and re.fullmatch(r"[0-9a-f]{40}", observed_main),
         "Observed main is not an exact commit identity")
    result = {"source_base_commit": base, "source_base_root": manifest["base_root_tree"],
              "observed_main_commit": observed_main, "observed_main_is_build_input": False,
              "source_lean_tree": expected["lean"]["sha"], "latest_main_acceptance_claim": False}
    if observed_main == base:
        need(commit is comparison is root is base_document_trees is observed_document_trees is None,
             "Unexpected descendant evidence for identical main")
        return dict(result, status="IDENTICAL_MAIN_FIXED_BASE", observed_main_root=manifest["base_root_tree"],
                    observed_lean_tree=expected["lean"]["sha"], modified_paths=[])
    need(isinstance(commit, dict) and commit.get("sha") == observed_main
         and isinstance(commit.get("tree"), dict) and isinstance(root, dict)
         and commit["tree"].get("sha") == root.get("sha"), "Observed commit/root identity differs")
    need(isinstance(comparison, dict) and comparison.get("status") == "ahead"
         and comparison.get("behind_by") == 0 and type(comparison.get("ahead_by")) is int
         and comparison["ahead_by"] > 0 and comparison.get("base_commit", {}).get("sha") == base
         and comparison.get("merge_base_commit", {}).get("sha") == base,
         "Observed main is not the required descendant of the fixed base")
    files = comparison.get("files")
    need(isinstance(files, list) and len(files) < 300
         and comparison.get("truncated", False) is False
         and comparison.get("files_truncated", False) is False,
         "Startup comparison is absent, truncated, or at the API file cap")
    need("total_files" not in comparison or type(comparison["total_files"]) is int
         and comparison["total_files"] == len(files), "Startup comparison file count differs")
    names = []
    for row in files:
        need(isinstance(row, dict) and row.get("filename") in STARTUP_DOC_PATHS
             and row.get("status") == "modified" and "previous_filename" not in row
             and isinstance(row.get("sha"), str) and re.fullmatch(r"[0-9a-f]{40}", row["sha"]),
             "Startup main changed a path or operation outside the seven documents")
        names.append(row["filename"])
    need(len(names) == len(set(names)), "Startup comparison repeats a file")
    observed = startup_root_entries(root)
    need(set(observed) == set(expected), "Startup root membership changed")
    for name, previous in expected.items():
        current = observed[name]
        need(current["mode"] == previous["mode"] and current["type"] == previous["type"],
             "Startup root mode or type changed: " + name)
        need(name == "docs" or current["sha"] == previous["sha"],
             "Startup non-document object changed: " + name)
    need(bool(names) == (root["sha"] != manifest["base_root_tree"]),
         "Startup root and changed-file evidence disagree")
    parents = {"docs"} | {str(PurePosixPath(name).parent) for name in names} if names else set()
    base_document_trees = {} if base_document_trees is None else base_document_trees
    observed_document_trees = {} if observed_document_trees is None else observed_document_trees
    need(isinstance(base_document_trees, dict) and isinstance(observed_document_trees, dict)
         and set(base_document_trees) == set(observed_document_trees) == parents,
         "Exact bounded document parent-tree evidence is required")
    base_rows, current_rows, tree_receipts = {}, {}, {}
    for parent in sorted(parents):
        before, current = base_document_trees[parent], observed_document_trees[parent]
        base_rows[parent] = startup_root_entries(before, expected_members=None)
        current_rows[parent] = startup_root_entries(current, expected_members=None)
        if parent == "docs":
            before_id, current_id = expected["docs"]["sha"], observed["docs"]["sha"]
        else:
            name = PurePosixPath(parent).name
            need(name in base_rows["docs"] and name in current_rows["docs"], "Document parent is absent")
            left, right = base_rows["docs"][name], current_rows["docs"][name]
            need(left["type"] == right["type"] == "tree" and left["mode"] == right["mode"] == "040000",
                 "Document intermediate mode or type changed")
            before_id, current_id = left["sha"], right["sha"]
        need(before["sha"] == before_id and current["sha"] == current_id,
             "Document parent-tree object linkage differs")
        need(set(base_rows[parent]) == set(current_rows[parent]), "Document tree membership changed")
        allowed_children = {PurePosixPath(name).name for name in names if str(PurePosixPath(name).parent) == parent}
        if parent == "docs":
            allowed_children |= {PurePosixPath(name).name for name in parents if name != "docs"}
        for name, left in base_rows[parent].items():
            right = current_rows[parent][name]
            need(left["mode"] == right["mode"] and left["type"] == right["type"],
                 "Document entry mode or type changed: " + parent + "/" + name)
            need(name in allowed_children or left["sha"] == right["sha"],
                 "Unlisted document object changed: " + parent + "/" + name)
        tree_receipts[parent] = {"base_tree": before_id, "observed_tree": current_id,
                                 "members": len(base_rows[parent])}
    file_receipts = []
    for row in files:
        path = PurePosixPath(row["filename"])
        before, current = base_rows[str(path.parent)][path.name], current_rows[str(path.parent)][path.name]
        need(before["type"] == current["type"] == "blob" and before["mode"] == current["mode"]
             and current["mode"] in {"100644", "100755"}, "Document leaf is a symlink or changed mode/type")
        need(current["sha"] == row["sha"] and current["sha"] != before["sha"],
             "Comparison blob does not match the actual modified document leaf")
        file_receipts.append({"path": str(path), "base_blob": before["sha"], "observed_blob": current["sha"],
                              "mode": current["mode"], "type": current["type"]})
    return dict(result, status="DOCS_ONLY_DESCENDANT_FIXED_BASE", observed_main_root=root["sha"],
                observed_lean_tree=observed["lean"]["sha"], modified_paths=sorted(names),
                ahead_by=comparison["ahead_by"], behind_by=0,
                document_parent_trees=tree_receipts, modified_file_identities=file_receipts)


class Gate:
    def __init__(self, args):
        self.args = args
        self.repo, self.out = args.repo.absolute(), args.out.absolute()
        self.out.mkdir(parents=True, exist_ok=True)
        self.frozen = self.out / "frozen"
        self.raw_manifest = read(args.manifest)
        need(sha(self.raw_manifest) == args.expected_manifest, "Gate manifest digest mismatch")
        self.m = json.loads(self.raw_manifest)
        need(self.m["schema"] == "manager85-r57-six-integration-v1" and self.m["repository"] == REPO,
             "Unexpected gate contract")
        self.base = self.m["base_commit"]
        self.files = {r["path"]: r for r in self.m["files"]}
        need(len(self.files) == len(self.m["files"]), "Duplicate control path")
        need(sha(read(__file__)) == self.files[PACKET + "/run_gate.py"]["sha256"], "Controller changed")
        self.state_path = self.out / "state.json"
        self.state = load(self.state_path) if self.state_path.exists() else {
            "started_at": now(), "manifest_sha256": args.expected_manifest, "phases": {},
            "errors": [], "remote_writes": [], "old_p196_compilation_count": None,
            "zero_compilation_claim": False, "mathematical_owner": "Researcher57"}
        need(self.state["manifest_sha256"] == args.expected_manifest, "Evidence belongs to another manifest")
        p = self.out / "commands.json"
        self.commands = load(p) if p.exists() else []

    def persist(self):
        save(self.state_path, self.state)

    def git(self, *args, binary=False):
        r = subprocess.run(["git", "-C", str(self.repo), *map(str, args)], capture_output=True, check=True)
        return r.stdout if binary else r.stdout.decode().strip()

    def run(self, label, argv, cwd=None, env=None, timeout=1200, native=False):
        need(0 < timeout <= 1200, "Command exceeds 20-minute bound")
        env = dict(os.environ if env is None else env)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        if native:
            for key in ("GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_TOKEN"):
                env.pop(key, None)
        argv = list(map(str, argv))
        for key in ("GH_TOKEN", "GITHUB_TOKEN"):
            token = os.environ.get(key)
            need(not token or all(token not in a for a in argv), "Credential in argv rejected")
        log = self.out / "logs" / f"{len(self.commands):03d}-{label}.log"
        log.parent.mkdir(parents=True, exist_ok=True)
        row = {"label": label, "argv": argv, "cwd": str(cwd or self.repo), "started_at": now(),
               "timeout_seconds": timeout, "cpu_count": 1, "address_space_bytes": 8 * 1024**3,
               "log": log.relative_to(self.out).as_posix(), "status": "RUNNING"}
        self.commands.append(row)
        save(self.out / "commands.json", self.commands)
        print("START " + label, flush=True)
        started = time.monotonic()
        with log.open("wb", buffering=0) as stream:
            p = subprocess.Popen(argv, cwd=cwd or self.repo, env=env, stdout=stream,
                                 stderr=subprocess.STDOUT, start_new_session=True, preexec_fn=limits)
            try:
                rc = p.wait(timeout=timeout)
                row.update(status="PASSED" if rc == 0 else "FAILED", returncode=rc, timed_out=False)
            except subprocess.TimeoutExpired:
                row["timed_out"] = True
                os.killpg(p.pid, signal.SIGTERM)
                try:
                    p.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(p.pid, signal.SIGKILL)
                    p.wait()
                row.update(status="TIMED_OUT", returncode=p.returncode)
            except BaseException as error:
                row.update(status="INTERRUPTED", interrupted=True,
                           interruption={"type": type(error).__name__, "message": str(error)})
            finally:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                if p.poll() is None:
                    p.wait()
                row["returncode"] = p.returncode
                row.update(finished_at=now(), elapsed_seconds=time.monotonic() - started,
                           process_group_cleanup="REAPED")
        row.update(log_bytes=log.stat().st_size, log_sha256=sha(read(log)))
        save(self.out / "commands.json", self.commands)
        print("END " + label + " " + row["status"], flush=True)
        need(row["status"] == "PASSED", "Command failed: " + label + "; inspect " + row["log"])
        return log

    def github(self, suffix):
        token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
        need(bool(token), "GitHub token required for metadata read")
        request = urllib.request.Request("https://api.github.com/repos/" + REPO + "/" + suffix,
            headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28"})
        with urllib.request.urlopen(request, timeout=60) as response:
            raw = response.read(4 * 1024**2 + 1)
        need(len(raw) <= 4 * 1024**2, "API response exceeds bound")
        return json.loads(raw)

    def frozen_ok(self):
        for name, row in self.files.items():
            raw = read(self.frozen / rel(name))
            need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Frozen input changed: " + name)
        need(read(self.frozen / PACKET / "gate-manifest.json") == self.raw_manifest, "Frozen manifest changed")
        wf = read(self.frozen / self.m["workflow_path"]).decode()
        pin = self.args.expected_manifest
        need(wf.count(pin) == 1 and sha(wf.replace(pin, "__P196_MANIFEST_SHA256__").encode())
             == self.m["workflow_template_sha256"], "Workflow binding changed")

    def sources_ok(self):
        for row in self.m["payload"] + self.m["dependencies"]:
            raw = read(self.repo / rel(row["path"]))
            need(sha(raw) == row["sha256"] and blob(raw) == row["gitblob"], "Input changed: " + row["path"])
        for path, pin in self.m["canonical_inputs"].items():
            raw = read(self.repo / rel(path))
            need(blob(raw) == pin["gitblob"] and (not pin.get("sha256") or sha(raw) == pin["sha256"]),
                 "Canonical input changed: " + path)

    def clean(self):
        need(not self.git("status", "--porcelain", "--untracked-files=all"), "Candidate worktree is not clean")

    def check_startup_main(self):
        self.frozen_ok()
        base = self.base
        path = self.out / "startup-main-receipt.json"
        receipt = {"status": "CHECKING", "manifest_sha256": sha(self.raw_manifest),
                   "workflow_commit": self.state["workflow_commit"], "source_base_commit": base,
                   "source_base_root": self.m["base_root_tree"], "observed_main_commit": None,
                   "observed_main_is_build_input": False, "latest_main_acceptance_claim": False,
                   "normalized_json_records": {},
                   "record_encoding": "Complete normalized JSON values, not original HTTP body bytes",
                   "started_at": now()}
        save(path, receipt)

        def preserve(label, value, provenance):
            dest = self.out / "startup-main" / (label + ".json")
            save(dest, value)
            raw = read(dest)
            receipt["normalized_json_records"][label] = dict(provenance,
                path=str(dest.relative_to(self.out)), bytes=len(raw), sha256=sha(raw))
            save(path, receipt)
            return value

        def capture(label, suffix):
            return preserve(label, self.github(suffix), {"source": "github-json", "api_suffix": suffix})

        try:
            need(base == self.m["base_commit"] == self.state["base_commit"], "Fixed source base changed")
            reference = capture("ref", "git/ref/heads/main")
            need(reference.get("ref") == "refs/heads/main"
                 and reference.get("object", {}).get("type") == "commit", "Unexpected observed main ref")
            main = reference["object"]["sha"]
            receipt["observed_main_commit"] = main
            self.state["observed_main_at_start"] = main
            need(isinstance(main, str) and re.fullmatch(r"[0-9a-f]{40}", main), "Malformed observed main commit")
            if main == base:
                result = validate_startup_documents(self.m, main)
            else:
                commit = capture("commit", "git/commits/" + main)
                tree = commit.get("tree", {}).get("sha")
                need(isinstance(tree, str) and re.fullmatch(r"[0-9a-f]{40}", tree), "Malformed observed root")
                comparison = capture("compare", "compare/" + base + "..." + main)
                root = capture("root", "git/trees/" + tree)
                files = comparison.get("files")
                need(isinstance(files, list) and len(files) < 300
                     and all(isinstance(row, dict) and row.get("filename") in STARTUP_DOC_PATHS
                             and row.get("status") == "modified" for row in files),
                     "Startup changed paths exceed the bounded document scope")
                names = [row["filename"] for row in files]
                parents = {"docs"} | {str(PurePosixPath(name).parent) for name in names} if names else set()
                base_root = startup_root_entries(self.m["startup_main_policy"]["base_root"])
                main_root = startup_root_entries(root)
                base_trees, main_trees, base_rows, main_rows = {}, {}, {}, {}
                for parent in sorted(parents):
                    if parent == "docs":
                        base_id, main_id = base_root["docs"]["sha"], main_root["docs"]["sha"]
                    else:
                        name = PurePosixPath(parent).name
                        left, right = base_rows["docs"].get(name), main_rows["docs"].get(name)
                        need(left and right and left["type"] == right["type"] == "tree",
                             "Document parent must remain a directory")
                        base_id, main_id = left["sha"], right["sha"]
                    raw = self.git("ls-tree", "-z", base + ":" + parent, binary=True)
                    need(len(raw) <= 4 * 1024**2 and (not raw or raw.endswith(b"\0")),
                         "Local document tree output exceeds its bound or is incomplete")
                    rows = []
                    for item in raw.split(b"\0"):
                        if not item:
                            continue
                        metadata, name = item.split(b"\t", 1)
                        mode, kind, identity = metadata.decode().split(" ")
                        rows.append({"mode": mode, "type": kind, "sha": identity, "path": name.decode()})
                    before = {"sha": base_id, "tree": rows, "truncated": False}
                    label = parent.replace("/", "-")
                    base_trees[parent] = preserve("base-" + label, before,
                        {"source": "local-git-ls-tree", "treeish": base + ":" + parent})
                    base_rows[parent] = startup_root_entries(before, expected_members=None)
                    current = capture("observed-" + label, "git/trees/" + main_id)
                    need(current.get("sha") == main_id, "Observed document tree identity differs")
                    main_trees[parent] = current
                    main_rows[parent] = startup_root_entries(current, expected_members=None)
                result = validate_startup_documents(self.m, main, commit, comparison, root,
                                                    base_trees, main_trees)
            need(self.base == self.m["base_commit"] == self.state["base_commit"] == base,
                 "Startup observation must not adopt a different source base")
            receipt.update(result)
        except BaseException as error:
            receipt.update(status="REJECTED", error={"type": type(error).__name__, "message": str(error)})
            raise
        finally:
            receipt["finished_at"] = now()
            save(path, receipt)
            self.state["startup_main_receipt_sha256"] = sha(read(path))
            self.persist()

    def prepare(self):
        need(not self.state.get("workflow_commit"), "Preparation cannot reuse an earlier attempt")
        need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_EVENT_NAME") == "push",
             "Unexpected repository or trigger")
        need(os.environ.get("GITHUB_REF_NAME") == self.m["branch"], "Wrong isolated branch")
        commit = self.git("rev-parse", "HEAD")
        need(commit == os.environ.get("GITHUB_SHA"), "Workflow commit mismatch")
        previous = self.m["previous_workflow"]
        need(self.git("rev-list", "--parents", "-n", "1", "HEAD").split()
             == [commit, previous["commit"], self.base],
             "Corrective workflow must have exactly the ordered attempt3 and frozen-base parents")
        prior = self.m["prior_workflow"]
        original = self.m["original_workflow"]
        need(previous["base_commit"] == "ea4ce0d14a4455f31759321252626c3c5101152d"
             and self.git("rev-list", "--parents", "-n", "1", previous["commit"]).split()
             == [previous["commit"], prior["commit"], previous["base_commit"]],
             "Attempt3 workflow must retain exactly its ordered C3 and ea4 parents")
        need(prior["base_commit"] == "325dc8fc6c5a8b07e940c768f3a8f82e3245f450"
             and self.git("rev-list", "--parents", "-n", "1", prior["commit"]).split()
             == [prior["commit"], original["commit"], prior["base_commit"]],
             "Pinned C3 must retain exactly its ordered original-C and base325 parents")
        need(original["base_commit"] == "e8a9f3dc37d6edb9a1e6b8ff240dd79fc0eec16e"
             and self.git("rev-list", "--parents", "-n", "1", original["commit"]).split()
             == [original["commit"], original["base_commit"]],
             "Original pinned C must retain exactly its original E8 base parent")
        need(self.git("rev-parse", original["commit"] + "^{tree}") == original["tree"],
             "Original workflow tree differs")
        need(sha(self.git("show", original["commit"] + ":" + PACKET + "/gate-manifest.json", binary=True))
             == original["manifest_sha256"], "Original workflow manifest differs")
        need(self.git("rev-parse", prior["commit"] + "^{tree}") == prior["tree"], "Prior workflow tree differs")
        need(sha(self.git("show", prior["commit"] + ":" + PACKET + "/gate-manifest.json", binary=True))
             == prior["manifest_sha256"], "Prior workflow manifest differs")
        need(self.git("rev-parse", previous["commit"] + "^{tree}") == previous["tree"],
             "Previous workflow tree differs")
        need(sha(self.git("show", previous["commit"] + ":" + PACKET + "/gate-manifest.json", binary=True))
             == previous["manifest_sha256"], "Previous workflow manifest differs")
        self.git("merge-base", "--is-ancestor", self.base, commit)
        self.clean()
        need(not (self.repo / "lean/.lake").exists(), "Fresh Lake environment required")
        allowed = set(self.files) | {self.m["workflow_path"], PACKET + "/gate-manifest.json"}
        delta = self.git("diff", "--name-status", "--no-renames", self.base, "HEAD").splitlines()
        need({r.split("\t", 1)[1] for r in delta} == allowed and all(r.startswith("A\t") for r in delta),
             "Unexpected workflow commit delta")
        need(self.git("rev-parse", self.base + "^{tree}") == self.m["base_root_tree"],
             "Fresh base root tree differs")
        for path, expected in self.m["base_tree_pins"].items():
            need(self.git("rev-parse", self.base + ":" + path) == expected, "Base tree changed: " + path)
        for row in self.m["dependencies"]:
            need(self.git("rev-parse", self.base + ":" + row["path"]) == row["gitblob"], "Base dependency changed")
        for row in self.m["payload"]:
            need(not self.git("ls-tree", self.base, "--", row["path"]), "Payload path already exists at base")
        self.sources_ok()
        for name, row in self.files.items():
            raw = read(self.repo / rel(name))
            need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Control mismatch: " + name)
            dest = self.frozen / rel(name)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as stream:
                stream.write(raw)
        for name, raw in ((PACKET + "/gate-manifest.json", self.raw_manifest),
                          (self.m["workflow_path"], read(self.repo / self.m["workflow_path"]))):
            dest = self.frozen / rel(name)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as stream:
                stream.write(raw)
        self.frozen_ok()
        self.state.update(workflow_commit=commit, base_commit=self.base, observed_main_at_start=None,
                          candidate_commit=None, runner_repository=str(self.repo))
        self.persist()
        self.check_startup_main()
        self.run("detach-base", ["git", "checkout", "--detach", self.base], timeout=120)
        self.clean()
        for row in self.m["payload"]:
            dest = self.repo / rel(row["path"])
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as stream:
                stream.write(read(self.frozen / rel(row["path"])))
        self.sources_ok()
        self.state["prepared_payload_paths"] = [r["path"] for r in self.m["payload"]]

    def donors(self):
        self.frozen_ok()
        for donor in self.m["donors"]:
            data = self.github("actions/artifacts/" + str(donor["artifact_id"]))
            need(data["id"] == donor["artifact_id"] and not data["expired"]
                 and data["name"] == donor["artifact_name"] and data["size_in_bytes"] == donor["artifact_bytes"]
                 and data["digest"] == "sha256:" + donor["artifact_zip_sha256"]
                 and data["workflow_run"]["id"] == donor["run_id"]
                 and data["workflow_run"]["head_sha"] == donor["source_commit"], "Donor API identity mismatch")
            observed = {k: data[k] for k in ("id", "name", "size_in_bytes", "digest", "expired", "workflow_run")}
            observed.update(status="PINNED_API_IDENTITY_MATCHED",
                            zip_digest_source="GitHub metadata; extracted bytes checked by original intake helpers")
            save(self.out / (donor["label"] + "-metadata.json"), observed)

    def native_env(self, receipt):
        root = Path(receipt["toolchain_root"])
        env = dict(os.environ)
        env.pop("LEAN_PATH", None)
        env.update(PATH=str(root / "bin") + os.pathsep + env.get("PATH", ""), LEAN_SYSROOT=str(root),
                   LD_LIBRARY_PATH=str(root / "lib/lean") + os.pathsep + str(root / "lib"),
                   LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1", KERNEL_REPLAY_BATCH_SIZE="1",
                   KERNEL_REPLAY_BUDGET_MIN="19", PYTHONDONTWRITEBYTECODE="1",
                   LEAN4CHECKER=receipt["checker_binary"]["path"])
        return env

    def runtime(self):
        self.frozen_ok()
        pin = self.m["runtime"]
        contract = pin["prebuilt"]
        artifact = self.out.parent / "manager85-r57-runtime-artifact"
        raw_manifest = read(artifact / "runtime_manifest.json")
        need(sha(raw_manifest) == contract["manifest_sha256"], "Prebuilt runtime manifest differs")
        manifest = json.loads(raw_manifest)
        need(manifest["schema"] == "p196-runtime-export-v1" and manifest["purpose"] == "TOOL_RECOVERY_ONLY"
             and manifest["toolchain"] == pin["toolchain"] and manifest["checker_commit"] == pin["checker_commit"]
             and manifest["lean_sha256"] == pin["lean_sha256"] and manifest["checker_sha256"] == pin["checker_sha256"]
             and manifest["control_sha256"] == contract["export_control_sha256"]
             and manifest["source_checkout"] == {"commit": pin["checker_commit"], "tracked_changes": []}
             and manifest["git_metadata_excluded"] is True
             and manifest["p196_compilations"] == manifest["p196_replays"] == 0,
             "Prebuilt runtime provenance differs")
        need(manifest["host"]["system"] == "Linux" and manifest["host"]["machine"] == "x86_64"
             and os.uname().machine == "x86_64", "Runtime architecture differs")
        need(sha(read(artifact / "controls/control.json")) == contract["export_control_sha256"],
             "Original runtime export control differs")
        def digest_file(path):
            h = hashlib.sha256()
            with Path(path).open("rb") as stream:
                while chunk := stream.read(1024 * 1024):
                    h.update(chunk)
            return h.hexdigest()
        bundle = artifact / "runtime.tar.gz"
        need(bundle.is_file() and not bundle.is_symlink() and bundle.stat().st_size == contract["tar_bytes"]
             and digest_file(bundle) == contract["tar_sha256"], "Prebuilt runtime archive differs")
        receipt = load(artifact / "export_receipt.json")
        need(receipt["status"] == "PASS_TOOL_EXPORT" and receipt["bundle_sha256"] == contract["tar_sha256"]
             and receipt["manifest_sha256"] == contract["manifest_sha256"]
             and receipt["bundle_bytes"] == contract["tar_bytes"]
             and receipt["file_records"] == 5145 and receipt["regular_files"] == 4672
             and receipt["uncompressed_regular_bytes"] == contract["uncompressed_bytes"]
             and receipt["p196_compilations"] == receipt["p196_replays"] == receipt["proof_acceptance_credit"] == 0,
             "Original runtime export receipt differs")
        for source, dest in (("runtime_manifest.json", "prebuilt-runtime-manifest.json"),
                             ("export_receipt.json", "prebuilt-runtime-export-receipt.json"),
                             ("job_outcomes.json", "prebuilt-runtime-job-outcomes.json")):
            (self.out / dest).write_bytes(read(artifact / source))
        expected = {row["path"]: row for row in manifest["files"]}
        need(len(expected) == len(manifest["files"]) == 5145, "Runtime inventory count differs")
        root = self.out.parent / ("manager85-r57-runtime-" + os.environ["GITHUB_RUN_ID"]
                                 + "-" + os.environ["GITHUB_RUN_ATTEMPT"])
        need(not root.exists(), "Fresh prebuilt runtime destination required")
        root.mkdir()
        counts = {"directories": 0, "regular_files": 0, "symlinks": 0}
        progress = {"status": "EXTRACTING_AUTHENTICATED_RUNTIME", "counts": counts,
                    "regular_bytes": 0, "records_verified": 0, "native_invocations": []}
        save(self.out / "runtime-intake-progress.json", progress)
        seen, links, directories = set(), [], []
        with tarfile.open(bundle, "r:gz") as archive:
            for member in archive:
                name = member.name
                path = rel(name)
                need(path.parts[0] == "runtime" and ".git" not in path.parts
                     and not any(p == "P196" or p.startswith("P196.") for p in path.parts),
                     "Unsafe or P196 runtime member: " + name)
                need(name not in seen and name in expected, "Uninventoried runtime member: " + name)
                seen.add(name)
                row, dest = expected[name], root / path
                progress["last_member"] = name
                if row["type"] == "directory":
                    need(member.isdir() and member.mode == row["mode"], "Directory metadata differs: " + name)
                    dest.mkdir(parents=True, exist_ok=True)
                    directories.append((dest, row["mode"]))
                    counts["directories"] += 1
                elif row["type"] == "file":
                    need(member.isfile() and member.size == row["bytes"] and member.mode == row["mode"],
                         "Runtime file metadata differs: " + name)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    h, size = hashlib.sha256(), 0
                    with archive.extractfile(member) as source, dest.open("xb") as output:
                        while chunk := source.read(1024 * 1024):
                            h.update(chunk)
                            size += len(chunk)
                            output.write(chunk)
                    need(size == row["bytes"] and h.hexdigest() == row["sha256"]
                         and digest_file(dest) == row["sha256"], "Extracted runtime bytes differ: " + name)
                    dest.chmod(row["mode"])
                    need(dest.stat().st_mode & 0o7777 == row["mode"], "Runtime file mode differs: " + name)
                    counts["regular_files"] += 1
                    progress["regular_bytes"] += size
                elif row["type"] == "symlink":
                    need(member.issym() and member.linkname == row["target"], "Runtime link differs: " + name)
                    links.append((dest, row["target"]))
                    counts["symlinks"] += 1
                else:
                    raise RuntimeError("Unsupported runtime type: " + name)
                progress["records_verified"] += 1
                if progress["records_verified"] % 64 == 0:
                    save(self.out / "runtime-intake-progress.json", progress)
        need(seen == set(expected) and counts == contract["counts"]
             and progress["regular_bytes"] == contract["uncompressed_bytes"], "Runtime inventory incomplete")
        runtime_root = root / "runtime"
        for dest, target in links:
            resolved = (dest.parent / target).resolve()
            need(resolved.is_relative_to(runtime_root) and resolved.is_file(),
                 "Runtime link escapes or lacks its pinned target")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.symlink_to(target)
            need(os.readlink(dest) == target, "Restored runtime link differs")
        for dest, target in links:
            need(dest.resolve(strict=True).is_relative_to(runtime_root)
                 and dest.resolve(strict=True) == (dest.parent / target).resolve(strict=True),
                 "Final runtime link resolution differs")
        for directory, mode in reversed(directories):
            directory.chmod(mode)
        toolchain = runtime_root / "toolchain"
        binary = runtime_root / "checker/.lake/build/bin/lean4checker"
        need(manifest["lean_path"] == "runtime/toolchain/bin/lean"
             and manifest["checker_path"] == "runtime/checker/.lake/build/bin/lean4checker",
             "Original executable layout differs")
        for name, path in (("lean", toolchain / "bin/lean"), ("lake", toolchain / "bin/lake"), ("checker", binary)):
            need(digest_file(path) == pin[name + "_sha256"] and os.access(path, os.X_OK),
                 "Installed runtime executable identity/mode differs: " + name)
        need(not (toolchain / "lib/lean/P196").exists(), "Runtime P196 shadowing")
        progress.update(status="COMPLETE_AUTHENTICATED_RUNTIME_RESTORE", tar_sha256=contract["tar_sha256"],
                        manifest_sha256=contract["manifest_sha256"], checker_rebuilt=False,
                        host_libraries_substituted=False)
        save(self.out / "runtime-intake-progress.json", progress)
        lineage_pin = contract["historical_release_receipt"]
        lineage_path = self.out.parent / "manager85-r57-donor6" / rel(lineage_pin["path"])
        lineage_raw = read(lineage_path)
        need(sha(lineage_raw) == lineage_pin["sha256"], "Historical official-release lineage receipt differs")
        lineage = json.loads(lineage_raw)
        need(lineage["lean_binary"]["sha256"] == pin["lean_sha256"]
             and lineage["checker_binary"]["sha256"] == pin["checker_sha256"]
             and lineage["checker_source_commit"] == pin["checker_commit"]
             and lineage["install_provenance"]["archive_sha256"] == pin["archive_sha256"]
             and lineage["install_provenance"]["source_git_commit"] == pin["lean_source_commit"],
             "Historical official-release lineage differs")
        (self.out / "historical-release-lineage.json").write_bytes(lineage_raw)
        env = self.native_env({"toolchain_root": str(toolchain), "checker_binary": {"path": str(binary)}})
        lean_log = self.run("lean-version", [toolchain / "bin/lean", "--version"], env=env, native=True, timeout=60)
        lake_log = self.run("lake-version", [toolchain / "bin/lake", "--version"], env=env, native=True, timeout=60)
        need(read(lean_log).decode().strip() == pin["lean_version"], "Actual restored Lean version differs")
        need(read(lake_log).decode().strip() == pin["lake_version"], "Actual restored Lake version differs")
        provenance = dict(lineage["install_provenance"])
        provenance.update(method="authenticated_prebuilt_runtime_restore",
                          release_archive_observed_in_this_run=False,
                          historical_runtime_receipt_sha256=lineage_pin["sha256"],
                          runtime_artifact_id=contract["artifact_id"],
                          runtime_export_manifest_sha256=contract["manifest_sha256"],
                          runtime_tar_sha256=contract["tar_sha256"], checker_rebuilt=False,
                          host_libraries_substituted=False,
                          actual_lean_version=read(lean_log).decode().strip(),
                          actual_lake_version=read(lake_log).decode().strip())
        current = {"schema": "p196-hosted-pinned-runtime-v1", "runtime_root": str(runtime_root),
                   "toolchain_root": str(toolchain),
                   "lean_binary": {"path": str(toolchain / "bin/lean"), "sha256": digest_file(toolchain / "bin/lean")},
                   "lake_binary": {"path": str(toolchain / "bin/lake"), "sha256": digest_file(toolchain / "bin/lake")},
                   "checker_binary": {"path": str(binary), "sha256": digest_file(binary)},
                   "checker_source_commit": manifest["checker_commit"], "install_provenance": provenance,
                   "workflow_commit": self.state["workflow_commit"], "workflow_run_id": os.environ["GITHUB_RUN_ID"],
                   "p196_compilations": 0, "p196_replays": 0, "checker_rebuilt": False}
        save(self.out / "runtime-receipt.json", current)
        self.state["runtime_receipt_sha256"] = sha(read(self.out / "runtime-receipt.json"))

    def runtime_receipt(self):
        p = self.out / "runtime-receipt.json"
        need(sha(read(p)) == self.state["runtime_receipt_sha256"], "Runtime receipt changed")
        value, pin = load(p), self.m["runtime"]
        root = Path(value["toolchain_root"])
        need(value["lean_binary"]["path"] == str(root / "bin/lean")
             and value["lake_binary"]["path"] == str(root / "bin/lake")
             and root == Path(value["runtime_root"]) / "toolchain"
             and value["checker_binary"]["path"] == str(Path(value["runtime_root"]) / "checker/.lake/build/bin/lean4checker"),
             "Receipt execution paths differ")
        for name in ("lean", "lake", "checker"):
            b = value[name + "_binary"]
            need(b["sha256"] == pin[name + "_sha256"] and sha(read(b["path"])) == pin[name + "_sha256"],
                 "Actual runtime binary changed: " + name)
        need(value["checker_source_commit"] == pin["checker_commit"]
             and value["install_provenance"]["archive_sha256"] == pin["archive_sha256"]
             and value["install_provenance"]["runtime_export_manifest_sha256"] == pin["prebuilt"]["manifest_sha256"]
             and value["install_provenance"]["runtime_tar_sha256"] == pin["prebuilt"]["tar_sha256"]
             and value["checker_rebuilt"] is False, "Runtime provenance changed")
        need(not (root / "lib/lean/P196").exists(), "Runtime shadowing")
        return value

    @contextlib.contextmanager
    def sidecars(self):
        created = []
        try:
            for name in ("import-donor.json", "accepted-six-donor.json"):
                raw = read(self.frozen / PACKET / "intake" / name)
                target = self.repo / LEGACY / name
                if target.exists():
                    need(read(target) == raw, "Existing donor metadata differs; refusing overwrite")
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with target.open("xb") as stream:
                        stream.write(raw)
                    created.append((target, sha(raw)))
            yield
        finally:
            for target, expected in reversed(created):
                need(sha(read(target)) == expected, "Temporary donor metadata changed")
                target.unlink()
            for parent in (self.repo / LEGACY, self.repo / "research/ci"):
                try:
                    parent.rmdir()
                except OSError:
                    pass

    def intake(self, check=False):
        runtime = self.runtime_receipt()
        controls = self.frozen / PACKET / "intake"
        common = ["--repo", self.repo, "--manifest", controls / "input-manifest.json",
                  "--expected-manifest", self.m["intake_manifest_sha256"],
                  "--runtime-receipt", self.out / "runtime-receipt.json",
                  "--expected-runtime-receipt", self.state["runtime_receipt_sha256"]]
        label = "postcheck" if check else "intake"
        with self.sidecars():
            args = [sys.executable, "-B", controls / "reuse_imports.py", *common,
                    "--artifact-root", self.out.parent / "manager85-r57-donor38",
                    "--toolchain", runtime["toolchain_root"], "--checker", runtime["checker_binary"]["path"],
                    "--output", self.out / (label + "38")]
            self.run(label + "38", args + (["--check-installed"] if check else []), timeout=120)
            args = [sys.executable, "-B", controls / "reuse_six.py", *common,
                    "--artifact-root", self.out.parent / "manager85-r57-donor6",
                    "--output", self.out / (label + "6")]
            self.run(label + "6", args + (["--check-installed"] if check else []), timeout=120)
        self.exact_44()

    def exact_44(self):
        donor = load(self.frozen / PACKET / "intake/accepted-six-donor.json")
        expected = dict(donor["old38_keys"], **donor["accepted_six_keys"])
        need(len(expected) == 44, "Wrong authentic key scope")
        need(load(self.repo / "lean/.lake/kernel-replay-ok.json") == expected,
             "Ledger must equal exactly the authentic 44 keys")
        toolchain = read(self.repo / "lean/lean-toolchain").decode().strip()
        rows = []
        for module, key in sorted(expected.items()):
            stem = self.repo / "lean/.lake/build/lib/lean" / Path(*module.split("."))
            obj, trace = read(stem.with_suffix(".olean")), read(stem.with_suffix(".trace"))
            need(sha(toolchain.encode() + obj + trace) == key, "Accepted key changed: " + module)
            rows.append({"module": module, "accepted_key": key, "object_sha256": sha(obj), "trace_sha256": sha(trace)})
        save(self.out / "current-44-identities.json", {"ledger_exact": True, "modules": rows})

    def fetch_checkpoints(self):
        commits = {"4d4dd7f7a6b7310187c28fd19a79ecd81b584b27", "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476"}
        for root, dirs, files in os.walk(self.repo):
            dirs[:] = [d for d in dirs if d not in (".git", ".lake")]
            if "source_manifest.json" in files:
                value = load(Path(root) / "source_manifest.json")
                commit = value.get("verified_source_commit") or value.get("source_commit")
                if commit is not None:
                    need(isinstance(commit, str) and re.fullmatch("[0-9a-f]{40}", commit), "Invalid checkpoint commit")
                    commits.add(commit)
        policy = self.m["historical_checkpoint_intake"]
        previous = checked_commit_inventory(sorted(commits), policy["previous_required"], "original fourteen")
        additional = {
            "39e7ef50f24e0034472ea72c41fae81991c9eba7",
            "ea713112f7766907e748751b1c599da42edd0c15",
            "8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7",
            "9ff57c54751da220f1d2b1bac9e7774ccca7d0e6",
            "f53d96cfc8711d27bf2c3088667bcd0af26a66ed",
            "e879d8e8ca113534f8f0ad56649d1719d42c3b74",
            "c479ac69d22ef7313c70b64769ce94ab1021c59f",
            "3f9c7b11fd03445bef34094afc33fdd6512778e1",
        }
        checked_commit_inventory(sorted(additional),
            [row["commit"] for row in policy["additional"]], "eight pinned additions")
        need(policy["auditor_sha256"] == self.m["canonical_inputs"]["tools/audit_checkpoints.py"]["sha256"],
             "Historical intake must retain the canonical auditor pin")
        need(len(previous) == 14 and len(additional) == 8 and not previous & additional,
             "Historical intake must extend exactly fourteen revisions by eight")
        commits = checked_commit_inventory(sorted(previous | additional), policy["required"], "reviewed twenty-two")
        need(len(commits) == 22 and policy["total_fetch_budget_seconds"] == 1200
             and policy["per_commit_fetch_timeout_seconds"] == 120 and policy["full_history_fetch"] is False,
             "Historical intake budget or scope differs")
        token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
        need(bool(token), "Read-only fetch token required")
        env = dict(os.environ)
        header = "AUTHORIZATION: basic " + base64.b64encode(("x-access-token:" + token).encode()).decode()
        env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                   GIT_CONFIG_VALUE_0=header, GIT_TERMINAL_PROMPT="0")
        started, fetched = time.monotonic(), []
        for commit in sorted(commits):
            exists = subprocess.run(["git", "-C", str(self.repo), "cat-file", "-e", commit + "^{commit}"],
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
            if not exists:
                remaining = 1200 - (time.monotonic() - started)
                need(remaining > 0, "Checkpoint fetch exceeded 20 minutes")
                self.run("checkpoint-" + commit[:12], ["git", "fetch", "--no-tags", "--depth=1", "origin", commit],
                         env=env, timeout=min(120, remaining))
                fetched.append(commit)
        save(self.out / "checkpoint-object-intake.json", {
            "required": sorted(commits), "fetched": fetched, "previous_required": sorted(previous),
            "additional_required": sorted(additional), "additional_origins": policy["additional"],
            "auditor_sha256": policy["auditor_sha256"], "total_fetch_budget_seconds": 1200,
            "per_commit_fetch_timeout_seconds": 120, "full_history_fetch": False})

    def outputs(self):
        tree = ast.parse(read(self.repo / "tools/research_catalog.py").decode())
        values = [ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign)
                  and any(isinstance(t, ast.Name) and t.id == "OUTPUTS" for t in n.targets)]
        need(len(values) == 1 and list(values[0]) == self.m["catalog_outputs"], "Canonical catalog outputs changed")
        return list(values[0])

    def bind_report(self):
        r = load(self.out / "verification.json")
        need(r["status"] == "passed" and r["errors"] == [] and r["mode"] == "changed"
             and r["base"] == self.base and r["source_commit"] == self.state["candidate_commit"],
             "Canonical verification failed or snapshot differs")
        need(r["requested_build_modules"] == sorted(self.m["modules"])
             and r["requested_audit_projects"] == sorted(self.m["projects"]), "Canonical scope differs")
        need(r["toolchain"] == self.m["runtime"]["toolchain"]
             and r["compiler_version"] == self.m["runtime"]["lean_version"]
             and r["verification_script_sha256"] == self.m["canonical_inputs"]["tools/verify.py"]["sha256"]
             and r["verification_support_sha256"] == {
                 "lean_source.py": self.m["canonical_inputs"]["tools/lean_source.py"]["sha256"]},
             "Canonical tool identity differs")
        need(set(r["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}, "Axiom policy changed")
        phases = r["phases"]
        need(all(phases[x]["status"] == "passed" for x in ("rules", "build", "kernel_replay", "axioms")),
             "Canonical phase failed")
        donor = load(self.frozen / PACKET / "intake/accepted-six-donor.json")
        replay = phases["kernel_replay"]
        need(phases["build"]["selected_module_count"] == 6 and replay["module_count"] == 6
             and replay["accepted_unchanged_count"] == 6 and replay["requested_replay_count"] == 0
             and replay["incomplete_count"] == 0 and replay["errors"] == []
             and replay["accepted_module_keys"] == donor["accepted_six_keys"], "Six unchanged/zero replay contract failed")
        need(phases["axioms"]["endpoint_entries_checked"] == 36
             and set(r["endpoint_audits"]) == set(self.m["projects"]), "Wrong endpoint audit scope")
        for name, expected in self.m["projects"].items():
            audit = r["endpoint_audits"][name]
            need(set(audit["requested"]) == set(expected["endpoint_axioms"])
                 and len(audit["requested"]) == len(expected["endpoint_axioms"])
                 and set(audit["observed_axioms"]) == set(expected["endpoint_axioms"]),
                 "Endpoint identity differs")
            for endpoint, axioms in audit["observed_axioms"].items():
                need(isinstance(axioms, list) and len(axioms) == len(set(axioms))
                     and set(axioms) == set(expected["endpoint_axioms"][endpoint])
                     and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"},
                     "Endpoint axioms differ or repeat")
        for row in self.m["dependencies"] + [p for p in self.m["payload"] if p.get("module")]:
            need(r["source_modules_sha256"][row["module"]] == row["sha256"], "Report source differs")
        save(self.out / "scoped-report-binding.json", {
            "status": "SCOPED_CANONICAL_REPORT_BOUND", "report_sha256": sha(read(self.out / "verification.json")),
            "candidate_commit": self.state["candidate_commit"], "base": self.base,
            "source_tree_sha256": r["source_tree_sha256"], "registered_endpoints": 36,
            "accepted_unchanged_count": 6, "requested_replay_count": 0,
            "old_p196_compilation_count": None, "zero_compilation_claim": False})

    def gate(self):
        self.frozen_ok()
        self.sources_ok()
        need(self.git("rev-parse", "HEAD") == self.base, "Unexpected preparation HEAD")
        self.intake()
        self.state["intake_complete"] = True
        self.persist()
        self.fetch_checkpoints()
        outputs = self.outputs()
        self.run("catalog-write", [sys.executable, "-B", "tools/research_catalog.py", "--write"], timeout=1200)
        allowed = {r["path"] for r in self.m["payload"]} | set(outputs)
        changed = set(filter(None, self.git("diff", "--name-only", "-z", self.base, "--", binary=True).decode().split("\0")))
        changed |= set(filter(None, self.git("ls-files", "--others", "--exclude-standard", "-z", binary=True).decode().split("\0")))
        need(changed <= allowed, "Unrelated files entered publication snapshot")
        self.sources_ok()
        self.run("stage-publication-snapshot", ["git", "add", "--", *sorted(allowed)], timeout=120)
        tree = self.git("write-tree")
        commit_log = self.run("create-detached-candidate",
                 ["git", "-c", "user.name=P196 integration gate", "-c", "user.email=p196-gate@users.noreply.github.com",
                  "commit-tree", tree, "-p", self.state["workflow_commit"],
                  "-m", "Prepare exact Researcher57 six-source integration snapshot"], timeout=120)
        candidate = read(commit_log).decode().strip()
        need(re.fullmatch("[0-9a-f]{40}", candidate), "Candidate commit output differs")
        self.state.update(candidate_commit=candidate, candidate_tree=tree)
        raw_commit = self.git("cat-file", "commit", candidate, binary=True)
        need(hashlib.sha1(b"commit " + str(len(raw_commit)).encode() + b"\0" + raw_commit).hexdigest() == candidate,
             "Raw candidate commit identity differs")
        (self.out / "candidate.commit").write_bytes(raw_commit)
        self.persist()
        self.run("detach-candidate", ["git", "checkout", "--detach", candidate], timeout=120)
        need(self.git("rev-list", "--parents", "-n", "1", "HEAD").split()
             == [candidate, self.state["workflow_commit"]], "H must have exactly workflow C as parent")
        self.run("preserve-candidate-bundle", ["git", "bundle", "create", self.out / "candidate.bundle",
                                              self.base + "..HEAD"], timeout=1200)
        self.run("verify-candidate-bundle", ["git", "bundle", "verify", self.out / "candidate.bundle"], timeout=120)
        save(self.out / "candidate-transport.json", {
            "candidate_commit": candidate, "candidate_tree": tree, "parent": self.state["workflow_commit"],
            "base_commit": self.base, "raw_commit_sha256": sha(raw_commit),
            "bundle_sha256": sha(read(self.out / "candidate.bundle")),
            "bundle_bytes": (self.out / "candidate.bundle").stat().st_size,
            "mathematical_acceptance_at_capture": False})
        self.clean()
        runtime = self.runtime_receipt()
        wrapper = self.out / "bin/lake"
        wrapper.parent.mkdir()
        wrapper.write_bytes(read(self.frozen / PACKET / "lake_log.py"))
        wrapper.chmod(0o755)
        env = self.native_env(runtime)
        env.update(PATH=str(wrapper.parent) + os.pathsep + env["PATH"], P196_REAL_LAKE=runtime["lake_binary"]["path"],
                   P196_REAL_LAKE_SHA256=runtime["lake_binary"]["sha256"],
                   P196_LAKE_LOG_DIR=str(self.out / "lake-invocations"),
                   P196_ALLOWED_BUILD_JSON=json.dumps(sorted(self.m["modules"])),
                   P196_FORBIDDEN_REPLAY=runtime["checker_binary"]["path"])
        first_error = None
        try:
            self.run("canonical-verification",
                     [sys.executable, "-B", "tools/verify.py", "--changed", self.base,
                      "--report-json", self.out / "verification.json"], env=env, timeout=1190, native=True)
            self.bind_report()
        except BaseException as error:
            first_error = error
        finally:
            try:
                self.intake(check=True)
                self.clean()
                self.sources_ok()
            except BaseException as error:
                self.state["errors"].append({"phase": "postcheck", "type": type(error).__name__, "message": str(error)})
                if first_error is None:
                    first_error = error
            self.persist()
        if first_error is not None:
            raise first_error

    def organization(self):
        self.frozen_ok()
        self.clean()
        self.sources_ok()
        need(self.git("rev-parse", "HEAD") == self.state["candidate_commit"], "Candidate HEAD changed")
        self.bind_report()
        checks = [
            ("catalog-check", [sys.executable, "-B", "tools/research_catalog.py", "--check"]),
            ("references-check", [sys.executable, "-B", "tools/check_references.py", "--check"]),
            ("checkpoints-check", [sys.executable, "-B", "tools/audit_checkpoints.py", "--check"]),
            ("preservation-check", [sys.executable, "-B", "tools/audit_preservation.py", "--check"]),
            ("tooling-regressions", [sys.executable, "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
            ("u44-regressions", [sys.executable, "-B", "calculation/new_structures/U44/test_alert_check.py"]),
        ]
        started = time.monotonic()
        for label, argv in checks:
            remaining = 2400 - (time.monotonic() - started)
            need(remaining > 0, "Organization phase exceeded 40 minutes")
            self.run(label, argv, timeout=min(1200, remaining))
        self.clean()
        self.sources_ok()
        self.exact_44()
        need(self.git("rev-parse", "HEAD") == self.state["candidate_commit"], "Final candidate HEAD changed")
        main = self.github("git/ref/heads/main")["object"]["sha"]
        self.state["observed_main_after_gates"] = main
        self.state["all_requested_gates_passed"] = True
        self.export_publication(main)

    def export_publication(self, observed_main):
        rows = []
        allowed = {r["path"] for r in self.m["payload"]} | set(self.m["catalog_outputs"])
        for line in self.git("diff", "--name-status", "--no-renames", self.base, "HEAD").splitlines():
            operation, name = line.split("\t", 1)
            need(name in allowed and operation in ("A", "M"), "Unexpected publication delta")
            raw = read(self.repo / rel(name))
            dest = self.out / "publication/files" / rel(name)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
            rows.append({"path": name, "operation": operation, "bytes": len(raw), "sha256": sha(raw), "gitblob": blob(raw)})
        patch = self.git("diff", "--binary", "--full-index", self.base, "HEAD", binary=True)
        (self.out / "publication/publication.patch").write_bytes(patch)
        save(self.out / "publication/publication.json", {
            "status": "GATES_PASSED_MAIN_PUBLICATION_NOT_PERFORMED", "repository": REPO,
            "expected_ref": "refs/heads/main", "expected_main_sha": self.base,
            "observed_main_after_gates": observed_main, "main_moved": observed_main != self.base,
            "requires_independent_review": True, "requires_write_time_cas": True,
            "candidate_commit": self.state["candidate_commit"], "candidate_tree": self.state["candidate_tree"],
            "workflow_commit": self.state["workflow_commit"], "files": rows,
            "patch_sha256": sha(patch), "remote_writes": self.state["remote_writes"],
            "finite_branch_transport": self.state.get("finite_branch_transport"),
            "mathematical_owner": "Researcher57"})

    def publish(self):
        self.frozen_ok()
        self.clean()
        self.sources_ok()
        self.exact_44()
        self.bind_report()
        need(self.state.get("all_requested_gates_passed") is True and not self.state["errors"],
             "All actual gates must pass before finite-branch transport")
        need(not self.state["remote_writes"], "Finite-branch transport cannot be retried automatically")
        branch = self.m["branch"]
        need(branch == "research/manager85-r57-six-integration"
             and os.environ.get("GITHUB_REF_NAME") == branch, "Unexpected transport branch")
        candidate, parent = self.state["candidate_commit"], self.state["workflow_commit"]
        need(self.git("rev-parse", "HEAD") == candidate
             and self.git("rev-list", "--parents", "-n", "1", "HEAD").split() == [candidate, parent],
             "Transport must be verified H with workflow C as sole parent")
        need(self.git("rev-parse", "HEAD^{tree}") == self.state["candidate_tree"], "Candidate tree changed")
        capture = load(self.out / "candidate-transport.json")
        need(capture["candidate_commit"] == candidate and capture["parent"] == parent
             and capture["raw_commit_sha256"] == sha(read(self.out / "candidate.commit"))
             and capture["bundle_sha256"] == sha(read(self.out / "candidate.bundle"))
             and capture["bundle_bytes"] == (self.out / "candidate.bundle").stat().st_size,
             "Raw H commit or fallback bundle changed")
        need(self.git("remote", "get-url", "origin") in {
             "https://github.com/" + REPO, "https://github.com/" + REPO + ".git"}, "Unexpected remote")
        reference = "refs/heads/" + branch
        need(self.github("git/ref/heads/" + branch)["object"]["sha"] == parent,
             "Finite branch moved; no push performed")
        transport = {"status": "PREPARED_NOT_PUSHED", "ref": reference, "expected_old": parent,
                     "new": candidate, "direct_parent_checked": True, "main_write_permitted": False,
                     "attempted": False, "remote_write_confirmed": False}
        def record_transport():
            self.state["finite_branch_transport"] = dict(transport)
            if transport["attempted"]:
                if self.state["remote_writes"]:
                    self.state["remote_writes"][-1] = dict(transport)
                else:
                    self.state["remote_writes"].append(dict(transport))
            save(self.out / "finite-branch-transport.json", transport)
            self.persist()
            self.export_publication(self.state["observed_main_after_gates"])
        record_transport()
        token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
        need(bool(token), "Finite-branch transport token required")
        env = dict(os.environ)
        for key in ("GIT_TRACE", "GIT_TRACE_CURL", "GIT_CURL_VERBOSE", "GIT_TRACE_PACKET"):
            env.pop(key, None)
        header = "AUTHORIZATION: basic " + base64.b64encode(("x-access-token:" + token).encode()).decode()
        env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                   GIT_CONFIG_VALUE_0=header, GIT_TERMINAL_PROMPT="0")
        transport.update(status="ATTEMPTING_EXACT_LEASE", attempted=True, attempted_at=now())
        record_transport()
        try:
            self.run("transport-verified-H",
                     ["git", "push", "--porcelain", "--force-with-lease=" + reference + ":" + parent,
                      "origin", candidate + ":" + reference], env=env, timeout=120)
        except BaseException as error:
            transport.update(status="PUSH_FAILED_OR_UNCONFIRMED", finished_at=now(),
                             error={"type": type(error).__name__, "message": str(error)},
                             command=next((dict(r) for r in reversed(self.commands)
                                           if r["label"] == "transport-verified-H"), None))
            record_transport()
            raise
        transport.update(status="PUSH_COMMAND_SUCCEEDED_READBACK_PENDING", command=dict(self.commands[-1]))
        record_transport()
        try:
            observed = self.github("git/ref/heads/" + branch)["object"]["sha"]
        except BaseException as error:
            transport.update(status="PUSH_SUCCEEDED_READBACK_UNCONFIRMED", finished_at=now(),
                             error={"type": type(error).__name__, "message": str(error)})
            record_transport()
            raise
        transport.update(observed_after=observed, finished_at=now())
        if observed != candidate:
            transport["status"] = "PUSH_SUCCEEDED_READBACK_MISMATCH"
            record_transport()
            raise RuntimeError("Transport readback does not identify H; no automatic retry")
        transport.update(status="EXACT_H_TRANSPORTED", remote_write_confirmed=True)
        record_transport()

    def finalize(self):
        self.frozen_ok()
        if self.state.get("candidate_commit"):
            self.state["observed_final_head"] = self.git("rev-parse", "HEAD")
            (self.out / "actual-final-diff.patch").write_bytes(
                self.git("diff", "--binary", "--full-index", self.base, binary=True))
            save(self.out / "actual-final-worktree.json", {
                "head": self.state["observed_final_head"],
                "status_porcelain": self.git("status", "--porcelain", "--untracked-files=all")})
        names = ["lean/lean-toolchain", "lean/.lake/kernel-replay-ok.json"]
        for module in sorted(self.m["modules"] + [r["module"] for r in self.m["dependencies"]]):
            stem = module.replace(".", "/")
            names.append("lean/" + stem + ".lean")
            names += ["lean/.lake/build/lib/lean/" + stem + s
                      for s in (".olean", ".trace", ".ilean", ".olean.hash", ".ilean.hash")]
            names += ["lean/.lake/build/ir/" + stem + s for s in (".c", ".c.hash")]
        inventory, archive = [], self.out / "observed-cache.tar.gz"
        with tarfile.open(archive, "w:gz") as tf:
            for name in names:
                path = self.repo / rel(name)
                if not path.is_file() or path.is_symlink():
                    continue
                raw = read(path)
                inventory.append({"path": name, "bytes": len(raw), "sha256": sha(raw)})
                tf.add(path, arcname=name, recursive=False)
        save(self.out / "observed-cache.json", {
            "acceptance_implied": False, "all_requested_gates_passed": self.state.get("all_requested_gates_passed", False),
            "archive_sha256": sha(read(archive)), "archive_bytes": archive.stat().st_size, "files": inventory})
        self.state["finished_at"] = now()

    def inventory(self):
        rows = []
        for path in sorted(self.out.rglob("*")):
            if path.is_file() and not path.is_symlink() and path.name != "artifact-inventory.json":
                raw = read(path)
                rows.append({"path": path.relative_to(self.out).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
        save(self.out / "artifact-inventory.json", {"files": rows, "runtime_binaries_included": False})


def main():
    def interrupted(signum, frame):
        raise InterruptedError("Runner interrupted by signal " + str(signum))
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    limits()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("prepare", "donors", "runtime", "gate", "organization", "publish", "finalize"))
    for name in ("repo", "out", "manifest"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--expected-manifest", required=True)
    args = parser.parse_args()
    gate = Gate(args)
    prerequisite = {"donors": "prepare", "runtime": "donors", "gate": "runtime",
                    "organization": "gate", "publish": "organization"}
    if args.phase in prerequisite:
        need(gate.state["phases"].get(prerequisite[args.phase], {}).get("status") == "PASSED",
             "Prior phase did not pass")
    gate.state["phases"][args.phase] = {"status": "RUNNING", "started_at": now()}
    gate.persist()
    try:
        getattr(gate, args.phase)()
        gate.state["phases"][args.phase].update(status="PASSED", finished_at=now())
        gate.persist()
        if args.phase == "finalize":
            gate.inventory()
        return 0
    except BaseException as error:
        gate.state["phases"][args.phase].update(status="FAILED", finished_at=now())
        gate.state["errors"].append({"phase": args.phase, "type": type(error).__name__, "message": str(error)})
        gate.persist()
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
