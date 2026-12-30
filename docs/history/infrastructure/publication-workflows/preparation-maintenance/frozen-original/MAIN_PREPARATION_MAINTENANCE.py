#!/usr/bin/env python3
"""Read-only remote maintenance of one immutable preparation candidate.

The worker writes only its local checkout/index and evidence directory. It never
creates a commit, updates a ref, publishes a repository file, or activates Lean.
"""
import argparse
import base64
import gzip
import hashlib
import importlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import subprocess
import sys
import time

REPOSITORY = "taco-jpg/p196-algorithm"
CANDIDATE = "db9b1cee88d24250c6ebe69032b199fc2f9cd119"
PARENTS = ["4a31093a6c58049ee86d3bebbca042c606666317",
           "72cc5d0baf0a1869efde38762eeb73df8f71ad3c"]
CANDIDATE_TREE = "830a434cf017fce81cf75be1e50d81c0fa4ef986"
EXPECTED_ADDED_COUNT = 204
EXPECTED_ADDED_MAP_SHA256 = "25e87eb3bb90033e3577c06edbec4081509070128ea50e46c4aa433996104534"
WORKER_BUDGET_SECONDS = 2160
FINAL_RESERVE_SECONDS = 90
MAX_BUNDLE_RAW_BYTES = 64 * 1024**2
MAX_STDOUT_WIRE_BYTES = 4 * 1024**2
MAX_COMPRESSED_STDOUT_BYTES = 4 * 1024**2
RAW_CHUNK_BYTES = 32768
PINNED_INPUTS = {
    "AGENTS.md": {
        "bytes": 5481,
        "sha256": "183423111ab034891946a3fdf7341e303a36dc88c30ecb2d1d1fd6c9e9dd1b61",
        "git_blob_sha1": "bd0ce474163f7af4d4e9cbe860df49f4405a1616"
    },
    ".github/workflows/verify.yml": {
        "bytes": 5093,
        "sha256": "f9be421adb02c3292040f45a2e9552a9ef2837ece065b847ecd1b69101117341",
        "git_blob_sha1": "a7dd5effd872c2d371c2b83a18d61e586a549692"
    },
    ".github/workflows/physical-document-catalog-presubmit.yml": {
        "bytes": 9387,
        "sha256": "19cd7aec12eb474a1bb7caca474485b25a7e086097f970d626cf4bc24e8dffbe",
        "git_blob_sha1": "43a6f5997ffb497ec50cbe4e1cc98b7006382d7f"
    },
    "tools/verify.py": {
        "bytes": 26746,
        "sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
        "git_blob_sha1": "10fbd2b28ebef21370adac7f9a18f0a91632b5d3"
    },
    "tools/research_catalog.py": {
        "bytes": 97779,
        "sha256": "c83c932067edd232ac288574f78cf01a95083d7a099ef7c1edb9a9827c6cc83d",
        "git_blob_sha1": "f273129e92c6c99e92e09a09d00987f2a5852f6f"
    },
    "tools/check_references.py": {
        "bytes": 14312,
        "sha256": "db33e519f5f519ef681ed8743c32716ca03a9c76128bbd7e62c9197e611a6c3e",
        "git_blob_sha1": "d4a341d6c57057fe3f8eb6cef1068bfc26e58227"
    },
    "tools/audit_checkpoints.py": {
        "bytes": 220882,
        "sha256": "bcf64e3fa80417b50800b333771d92db0ea9f01ac58ec339d9ce584e2a82901f",
        "git_blob_sha1": "971d7f8e576f5169c35ac0e4a980c5c697415a37"
    },
    "tools/audit_preservation.py": {
        "bytes": 5533,
        "sha256": "93f7256e2bbbea09271bf9154836438dce3a6a7ace3b7718ec089b5f080971db",
        "git_blob_sha1": "fc2a41fb27c131aa281f14ef620837d1839575b4"
    },
    "tools/check_documentation_language.py": {
        "bytes": 25649,
        "sha256": "5666a15ffbe36dd6e2b3e762eb3ffb1e1240be5ee4b4789f0dc15462238323b9",
        "git_blob_sha1": "266db6627979fdf05ccac445865e617753b87cfa"
    }
}
AUDIT_OUTPUTS = {
    "docs/audit/reference_audit.json", "docs/audit/external_links.tsv",
    "docs/audit/checkpoint_inventory.tsv", "docs/audit/checkpoint_audit.json",
    "docs/audit/frozen_source_map.tsv",
}
# Exact pinned-history set from both existing organization workflows.
HISTORICAL_COMMITS = {
    "4d4dd7f7a6b7310187c28fd19a79ecd81b584b27",
    "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476",
    "39e7ef50f24e0034472ea72c41fae81991c9eba7",
    "3f9c7b11fd03445bef34094afc33fdd6512778e1",
    "8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7",
    "9ff57c54751da220f1d2b1bac9e7774ccca7d0e6",
    "c479ac69d22ef7313c70b64769ce94ab1021c59f",
    "e879d8e8ca113534f8f0ad56649d1719d42c3b74",
    "ea713112f7766907e748751b1c599da42edd0c15",
    "f53d96cfc8711d27bf2c3088667bcd0af26a66ed",
}
TOOL_STAGES = [
    ("tooling-regressions", ["python3", "-B", "-m", "unittest", "discover",
                            "-s", "tools", "-p", "test_*.py"]),
    ("catalog-write-initial", ["python3", "-B", "tools/research_catalog.py", "--write"]),
    ("references-write", ["python3", "-B", "tools/check_references.py", "--write"]),
    ("checkpoints-write", ["python3", "-B", "tools/audit_checkpoints.py", "--write", "--check"]),
    ("catalog-write-final", ["python3", "-B", "tools/research_catalog.py", "--write"]),
]
FINAL_STAGES = [
    ("checkpoints-refresh", ["python3", "-B", "tools/audit_checkpoints.py", "--write", "--check"]),
    ("checkpoints-check", ["python3", "-B", "tools/audit_checkpoints.py", "--check"]),
    ("preservation-check", ["python3", "-B", "tools/audit_preservation.py", "--check"]),
    ("catalog-check", ["python3", "-B", "tools/research_catalog.py", "--check"]),
    ("documentation-check", ["python3", "-B", "tools/check_documentation_language.py", "--check"]),
    ("verify-changed-only", ["python3", "-B", "tools/verify.py", "--changed", PARENTS[0]]),
]

class MaintenanceError(Exception):
    pass

class StopRequested(MaintenanceError):
    pass

def require(condition, message):
    if not condition:
        raise MaintenanceError(message)

def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"),
                       ensure_ascii=True) + "\n").encode("utf-8")

def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob_sha1": hashlib.sha1(
            b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw
        ).hexdigest(),
    }

def save_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".partial")
    with temporary.open("wb") as stream:
        stream.write(canonical(value))
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)

def emit(prefix, value):
    print(prefix + " " + canonical(value).decode("ascii").rstrip("\n"), flush=True)

def safe_relative(name):
    p = PurePosixPath(name)
    require(isinstance(name, str) and name and not p.is_absolute()
            and ".." not in p.parts and p.as_posix() == name
            and p.parts[0] != ".git", "Unsafe repository-relative path")
    return p

def safe_file(root, name):
    p = safe_relative(name)
    path = root.joinpath(*p.parts)
    require(path.resolve().is_relative_to(root), "Path escapes checkout")
    cursor = root
    for part in p.parts:
        cursor = cursor / part
        require(not cursor.is_symlink(), "Symlink is not an allowed generated file")
    require(path.is_file(), "Expected regular file: " + name)
    return path

def exact_read(path):
    before = path.stat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink(),
            "Expected nonsymlink regular file")
    raw = path.read_bytes()
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
            == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
            "File changed during read")
    require(len(raw) == after.st_size, "Incomplete file read")
    return raw, after

class Runner:
    def __init__(self, root, out):
        self.root, self.out = root, out
        self.started = time.monotonic_ns()
        self.deadline = self.started + WORKER_BUDGET_SECONDS * 10**9
        self.active = None
        self.finalizing = False
        self.allowed = set()
        self.obsolete = set()
        self.records = []
        self.result = {
            "schema": "p196-frozen-main-maintenance-result-v1",
            "status": "RUNNING", "candidate": CANDIDATE,
            "expected_parents": PARENTS, "expected_input_tree": CANDIDATE_TREE,
            "verification_mode": "changed-only",
            "full_build_success_claimed": False,
            "repository_remote_writes": 0,
            "provider_rebuild_claimed": False,
            "native_admission": False, "checked_tree": None,
            "generated_changes": [], "stages": self.records,
            "run_id": os.environ.get("GITHUB_RUN_ID"),
            "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "bootstrap_commit": os.environ.get("GITHUB_SHA"),
            "bootstrap_ref": os.environ.get("GITHUB_REF"),
            "worker_budget_seconds": WORKER_BUDGET_SECONDS,
            "final_reserve_seconds": FINAL_RESERVE_SECONDS,
        }
        self.out.mkdir(parents=True, exist_ok=True)
        (self.out / "logs").mkdir(exist_ok=True)
        save_json(self.out / "PLANNED_COMMANDS.json", {
            "tool_stages": TOOL_STAGES, "final_stages": FINAL_STAGES,
            "references_check": ["python3", "-B", "tools/check_references.py",
                                 "--check", "--json", str(out / "reference-final.json")],
            "history_fetch": ["git", "fetch", "--no-tags", "--depth=1",
                              "origin", "<validated immutable commit>"],
            "local_tree_only": ["git read-tree HEAD", "git add -A -- <allowed paths>",
                                "git write-tree"],
        })
        self.save()

    def save(self):
        save_json(self.out / "MAINTENANCE_PROGRESS.json", self.result)

    def run(self, label, argv, *, required=True, capture=False, env_extra=None):
        require(re.fullmatch(r"[A-Za-z0-9_.-]+", label), "Unsafe stage label")
        reserve = 0 if self.finalizing else FINAL_RESERVE_SECONDS
        remain = (self.deadline - time.monotonic_ns()) / 10**9 - reserve
        require(remain > 0, "Maintenance command budget exhausted")
        record = {
            "order": len(self.records) + 1, "label": label, "argv": argv,
            "cwd": str(self.root), "required": required, "status": "STARTING",
            "returncode": None, "log": "logs/" + label + ".log",
            "started_monotonic_ns": time.monotonic_ns(),
        }
        self.records.append(record)
        self.save()
        emit("P196_MAIN_MAINTENANCE_STAGE", record)
        path = self.out / record["log"]
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1", LC_ALL="C",
                   GIT_TERMINAL_PROMPT="0")
        if env_extra:
            env.update(env_extra)
        error = None
        with path.open("wb") as log:
            try:
                self.active = subprocess.Popen(
                    argv, cwd=self.root, env=env, stdout=log,
                    stderr=subprocess.STDOUT, start_new_session=True)
                record["status"] = "RUNNING"
                self.save()
                record["returncode"] = self.active.wait(timeout=remain)
                record["status"] = ("PASS" if record["returncode"] == 0
                                    else "FAILED" if required else "NONZERO_PROBE")
            except BaseException as exc:
                error = exc
                record["status"] = "TIMEOUT" if isinstance(
                    exc, subprocess.TimeoutExpired) else "INTERRUPTED"
                if self.active is not None and self.active.poll() is None:
                    try:
                        os.killpg(self.active.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    try:
                        self.active.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        try:
                            os.killpg(self.active.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        self.active.wait(timeout=5)
                if self.active is not None:
                    record["returncode"] = self.active.returncode
            finally:
                self.active = None
                log.flush()
                os.fsync(log.fileno())
        raw = path.read_bytes()
        record["log_identity"] = identity(raw)
        record["finished_monotonic_ns"] = time.monotonic_ns()
        record["elapsed_ns"] = record["finished_monotonic_ns"] - record["started_monotonic_ns"]
        self.save()
        emit("P196_MAIN_MAINTENANCE_STAGE", {
            "order": record["order"], "label": label, "status": record["status"],
            "returncode": record["returncode"], "elapsed_ns": record["elapsed_ns"],
            "log_identity": record["log_identity"],
        })
        if error is not None:
            raise error
        if required and record["returncode"] != 0:
            record["failure_tail_utf8"] = raw[-16384:].decode("utf-8", errors="replace")
            self.save()
            raise MaintenanceError("Required stage failed: " + label)
        return raw if capture else record["returncode"]

    def git(self, label, *args, required=True, env_extra=None):
        return self.run(label, ["git", *args], required=required,
                        capture=True, env_extra=env_extra)

    def internal(self, label, action):
        row = {"order": len(self.records) + 1, "label": label,
               "operation": "fixed_worker_assertion", "required": True,
               "status": "STARTING", "started_monotonic_ns": time.monotonic_ns()}
        self.records.append(row)
        self.save()
        emit("P196_MAIN_MAINTENANCE_STAGE", row)
        try:
            value = action()
            row["status"], row["returncode"] = "PASS", 0
            return value
        except BaseException as exc:
            row["status"], row["returncode"] = "FAILED", 1
            row["error_type"], row["error"] = type(exc).__name__, str(exc)
            raise
        finally:
            row["finished_monotonic_ns"] = time.monotonic_ns()
            row["elapsed_ns"] = row["finished_monotonic_ns"] - row["started_monotonic_ns"]
            self.save()

def bind_basic(run):
    head = run.git("input-head", "rev-parse", "HEAD").decode("ascii").strip()
    commit = run.git("input-commit", "cat-file", "-p", head).decode("utf-8")
    header = commit.split("\n\n", 1)[0]
    parents = [line[7:] for line in header.splitlines() if line.startswith("parent ")]
    tree = run.git("input-tree", "rev-parse", "HEAD^{tree}").decode("ascii").strip()
    require(head == CANDIDATE and parents == PARENTS and tree == CANDIDATE_TREE,
            "Frozen candidate HEAD, ordered parents or tree changed")
    detached = run.git("input-detached", "symbolic-ref", "-q", "HEAD", required=False)
    require(detached == b"" and run.records[-1]["returncode"] == 1,
            "Candidate checkout must be detached")
    remote = run.git("input-origin", "remote", "get-url", "origin").decode().strip()
    require(remote in {"https://github.com/" + REPOSITORY,
                       "https://github.com/" + REPOSITORY + ".git"},
            "Unexpected or credential-bearing origin URL")
    clean = run.git("input-clean", "status", "--porcelain=v1",
                    "--untracked-files=all", "-z")
    require(clean == b"", "Initial candidate checkout is not clean")
    bound = []
    for name, expected in sorted(PINNED_INPUTS.items()):
        raw, info = exact_read(safe_file(run.root, name))
        actual = identity(raw)
        require(all(actual[key] == expected[key] for key in actual),
                "Pinned maintenance input changed: " + name)
        bound.append({"path": name, **actual, "permissions": stat.S_IMODE(info.st_mode)})
    run.result.update({"input_bound": True, "actual_head": head,
                       "actual_parents": parents, "input_tree": tree,
                       "exact_tool_and_workflow_inputs": bound})
    save_json(run.out / "INPUT_BINDING.json", run.result.copy())
    run.save()

def fetch_history(run):
    commits = set(HISTORICAL_COMMITS) | set(PARENTS)
    manifests = []
    for path in sorted(run.root.rglob("source_manifest.json")):
        require(not path.is_symlink() and path.resolve().is_relative_to(run.root),
                "Unsafe checkpoint source manifest")
        raw, _ = exact_read(path)
        value = json.loads(raw.decode("utf-8"))
        source = value.get("verified_source_commit") or value.get("source_commit")
        if source is None:
            continue
        require(isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source),
                "Invalid pinned source commit in " + str(path.relative_to(run.root)))
        commits.add(source)
        manifests.append({"path": path.relative_to(run.root).as_posix(),
                          "source_commit": source, **identity(raw)})
    save_json(run.out / "PINNED_HISTORY_PLAN.json", {
        "existing_workflow_fixed_commits": sorted(HISTORICAL_COMMITS),
        "candidate_parent_commits": PARENTS,
        "source_manifests": manifests, "commits": sorted(commits),
    })
    for commit in sorted(commits):
        run.git("history-present-" + commit, "cat-file", "-e",
                commit + "^{commit}", required=False)
        if run.records[-1]["returncode"] != 0:
            run.git("history-fetch-" + commit, "fetch", "--no-tags", "--depth=1",
                    "origin", commit)
        run.git("history-bound-" + commit, "cat-file", "-e", commit + "^{commit}")

def bind_delta_and_allowlist(run):
    raw = run.git("candidate-added-paths", "diff", "--name-status", "--no-renames",
                  "-z", PARENTS[0], "HEAD", "--")
    parts = raw.split(b"\0")
    require(parts[-1] == b"" and (len(parts) - 1) % 2 == 0,
            "Unexpected exact candidate diff format")
    entries = [(parts[i].decode("ascii"), parts[i + 1].decode("utf-8"))
               for i in range(0, len(parts) - 1, 2)]
    require(len(entries) == EXPECTED_ADDED_COUNT
            and all(status == "A" for status, _ in entries),
            "Candidate must contain exactly the 204 bound additions")
    names = sorted(name for _, name in entries)
    for name in names:
        safe_relative(name)
    raw_tree = run.git("candidate-added-blobs", "ls-tree", "-r", "-z", "HEAD",
                       "--", *names)
    rows = []
    for field in raw_tree.split(b"\0"):
        if not field:
            continue
        header, name = field.split(b"\t", 1)
        mode, kind, sha = header.decode("ascii").split()
        require(kind == "blob" and mode in {"100644", "100755"},
                "Unexpected added file type")
        rows.append({"path": name.decode("utf-8"), "git_blob_sha1": sha})
    rows.sort(key=lambda row: row["path"])
    require([row["path"] for row in rows] == names
            and hashlib.sha256(canonical(rows)).hexdigest() == EXPECTED_ADDED_MAP_SHA256,
            "Exact 204 added-path/blob binding changed")
    subtree_records = []
    for name in ("tools", "lean"):
        old = run.git("baseline-tree-" + name, "rev-parse",
                      PARENTS[0] + ":" + name).decode("ascii").strip()
        current = run.git("candidate-tree-" + name, "rev-parse",
                          "HEAD:" + name).decode("ascii").strip()
        require(old == current, "Active tool/Lean tree changed")
        subtree_records.append({"path": name, "baseline_tree": old,
                                "candidate_tree": current, "equal": True})
    save_json(run.out / "CANDIDATE_ADDITIONS.json", {
        "count": len(rows), "map_sha256": EXPECTED_ADDED_MAP_SHA256,
        "entries": rows, "unchanged_active_subtrees": subtree_records,
    })
    sys.path.insert(0, str(run.root / "tools"))
    catalog = importlib.import_module("research_catalog")
    require(Path(catalog.__file__).resolve() ==
            (run.root / "tools/research_catalog.py").resolve(),
            "Wrong research_catalog module")
    run.obsolete = set(catalog.OBSOLETE_OUTPUTS)
    run.allowed = set(catalog.OUTPUTS) | run.obsolete | AUDIT_OUTPUTS
    for name in run.allowed:
        safe_relative(name)
    save_json(run.out / "GENERATED_OUTPUT_ALLOWLIST.json", {
        "catalog_outputs": sorted(catalog.OUTPUTS),
        "obsolete_outputs": sorted(run.obsolete),
        "physical_presubmit_audit_outputs": sorted(AUDIT_OUTPUTS),
        "complete_allowlist": sorted(run.allowed),
        "catalog_source": PINNED_INPUTS["tools/research_catalog.py"],
        "physical_presubmit_source":
            PINNED_INPUTS[".github/workflows/physical-document-catalog-presubmit.yml"],
    })
    run.result["active_tools_and_lean_unchanged"] = True
    run.save()

def changed_paths(run, label):
    tracked = run.git(label + "-tracked", "diff", "--no-renames",
                      "--name-only", "-z", "HEAD", "--")
    untracked = run.git(label + "-untracked", "ls-files", "--others",
                        "--exclude-standard", "-z")
    names = sorted(set(x.decode("utf-8") for x in
                       (tracked + untracked).split(b"\0") if x))
    for name in names:
        safe_relative(name)
    illegal = sorted(set(names) - run.allowed)
    require(not illegal, "Generated changes outside allowlist: " + repr(illegal))
    return names

def run_maintenance(run):
    for label, argv in TOOL_STAGES:
        run.run(label, argv)
        changed_paths(run, label + "-mutation-check")
    run.run("references-check", ["python3", "-B", "tools/check_references.py",
                                "--check", "--json", str(run.out / "reference-final.json")])
    def compare_reference_inventory():
        saved = json.loads(safe_file(run.root, "docs/audit/reference_audit.json")
                           .read_text(encoding="utf-8"))
        final = json.loads((run.out / "reference-final.json").read_text(encoding="utf-8"))
        require(saved == final, "Saved reference inventory differs from final scan")
    run.internal("reference-inventory-equality", compare_reference_inventory)
    for label, argv in FINAL_STAGES:
        run.run(label, argv)
        changed_paths(run, label + "-mutation-check")
    run.result["required_maintenance_commands_passed"] = True
    run.result["verify_changed_only_passed"] = True
    run.result["verify_exact_base"] = PARENTS[0]
    run.save()

def snapshot_generated(run, attest):
    names = changed_paths(run, "final-output-mutations")
    records = []
    for name in names:
        path = run.root.joinpath(*safe_relative(name).parts)
        if not path.exists():
            require(not path.is_symlink() and name in run.obsolete,
                    "Only declared obsolete outputs may be deleted")
            records.append({"path": name, "deleted": True})
            continue
        raw, info = exact_read(safe_file(run.root, name))
        mode = "100755" if info.st_mode & 0o111 else "100644"
        dest = run.out / "generated" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        os.chmod(dest, stat.S_IMODE(info.st_mode))
        if name == "docs/catalog/archives.csv.gz":
            encoding = "base64"
        else:
            raw.decode("utf-8", errors="strict")
            encoding = "utf-8"
        records.append({"path": name, "deleted": False, **identity(raw),
                        "git_mode": mode, "permissions": stat.S_IMODE(info.st_mode),
                        "transport_encoding": encoding})
    run.result["generated_changes"] = records
    save_json(run.out / "GENERATED_FILES.json", {
        "candidate": CANDIDATE, "records": records,
        "allowed_outputs_only": True,
        "non_utf8_bytes_preserved_without_reconstruction": True,
    })
    if not attest:
        return
    index_path = run.out / "attestation.index"
    require(not index_path.exists(), "Unexpected preexisting attestation index")
    index_env = {"GIT_INDEX_FILE": str(index_path)}
    run.git("local-index-initialize", "read-tree", "HEAD", env_extra=index_env)
    if names:
        run.git("local-index-add-generated", "add", "-A", "--", *names,
                env_extra=index_env)
    tree = run.git("local-generated-tree", "write-tree", env_extra=index_env).decode("ascii").strip()
    require(re.fullmatch(r"[0-9a-f]{40}", tree), "Invalid local generated tree")
    actual_names = sorted(x.decode("utf-8") for x in run.git(
        "local-tree-diff", "diff-tree", "--no-commit-id", "--name-only",
        "--no-renames", "-r", "-z", "HEAD", tree).split(b"\0") if x)
    require(actual_names == names, "Local tree contains unexpected changes")
    for row in records:
        if row["deleted"]:
            continue
        entry = run.git("local-tree-entry-" + str(records.index(row) + 1),
                        "ls-tree", tree, "--", row["path"])
        fields = entry.decode("utf-8").rstrip("\n").split("\t", 1)
        require(len(fields) == 2 and fields[1] == row["path"],
                "Missing exact generated tree entry")
        mode, kind, sha = fields[0].split()
        require(kind == "blob" and mode == row["git_mode"]
                and sha == row["git_blob_sha1"],
                "Git staging transformed generated bytes or mode")
    require(changed_paths(run, "post-attestation-mutations") == names,
            "Generated path set changed during attestation")
    for row in records:
        if not row["deleted"]:
            raw, _ = exact_read(safe_file(run.root, row["path"]))
            require(identity(raw) == {key: row[key] for key in identity(raw)},
                    "Generated file changed after tree attestation")
    require(run.git("final-head", "rev-parse", "HEAD").decode("ascii").strip() == CANDIDATE,
            "HEAD changed during maintenance")
    run.result["checked_tree"] = tree
    run.result["local_tree_only_no_commit_or_ref_write"] = True
    save_json(run.out / "CHECKED_TREE.json", {
        "candidate": CANDIDATE, "parents": PARENTS,
        "input_tree": CANDIDATE_TREE, "checked_tree": tree,
        "generated_changes": records, "all_required_gates_passed": True,
        "verification_mode": "changed-only", "base": PARENTS[0],
        "full_build_success_claimed": False, "native_admission": False,
        "remote_publication": False,
    })


def export_evidence(run):
    result_raw = (run.out / "MAINTENANCE_RESULT.json").read_bytes()
    meta = {
        "schema": "p196-main-maintenance-export-v1",
        "candidate": CANDIDATE, "parents": PARENTS,
        "input_tree": CANDIDATE_TREE,
        "checked_tree": run.result.get("checked_tree"),
        "maintenance_status": run.result["status"],
        "verification_mode": "changed-only",
        "full_build_success_claimed": False,
        "maintenance_result": identity(result_raw),
        "max_stdout_wire_bytes": MAX_STDOUT_WIRE_BYTES,
        "max_compressed_stdout_bytes": MAX_COMPRESSED_STDOUT_BYTES,
        "artifact_directory": "p196-root797-preparation-maintenance",
        "full_stage_logs_in_artifact": True,
        "complete_bundle_in_stdout": False,
        "parts": 0,
    }
    generated = run.result.get("generated_changes", [])
    raw_total = sum(row.get("bytes", 0) for row in generated)
    if raw_total > MAX_BUNDLE_RAW_BYTES:
        meta["export_status"] = "ARTIFACT_ONLY_RAW_SIZE_BOUND"
        meta["generated_raw_bytes"] = raw_total
    else:
        members = []
        for row in generated:
            entry = dict(row)
            if not row["deleted"]:
                raw, _ = exact_read(safe_file(run.out / "generated", row["path"]))
                require(all(identity(raw)[key] == row[key]
                            for key in ("bytes", "sha256", "git_blob_sha1")),
                        "Generated artifact bytes changed before export")
                if row["transport_encoding"] == "utf-8":
                    entry["body_utf8"] = raw.decode("utf-8", errors="strict")
                else:
                    entry["body_base64"] = base64.b64encode(raw).decode("ascii")
            members.append(entry)
        metadata_members = []
        for name in ("MAINTENANCE_RESULT.json", "INPUT_BINDING.json",
                     "PLANNED_COMMANDS.json", "PINNED_HISTORY_PLAN.json",
                     "CANDIDATE_ADDITIONS.json", "GENERATED_OUTPUT_ALLOWLIST.json",
                     "GENERATED_FILES.json", "CHECKED_TREE.json",
                     "reference-final.json"):
            path = run.out / name
            if path.exists():
                raw, _ = exact_read(path)
                metadata_members.append({
                    "path": name, **identity(raw), "encoding": "utf-8",
                    "body_utf8": raw.decode("utf-8", errors="strict"),
                })
        payload = {
            "schema": "p196-main-maintenance-exact-files-v1",
            "candidate": CANDIDATE, "parents": PARENTS,
            "input_tree": CANDIDATE_TREE,
            "checked_tree": run.result.get("checked_tree"),
            "maintenance_status": run.result["status"],
            "generated_files": members, "metadata_files": metadata_members,
            "stage_logs": "Complete raw logs are retained in the mandatory artifact.",
            "no_native_or_full_build_admission": True,
        }
        raw = canonical(payload)
        meta["uncompressed"] = identity(raw)
        if len(raw) > MAX_BUNDLE_RAW_BYTES:
            meta["export_status"] = "ARTIFACT_ONLY_JSON_SIZE_BOUND"
        else:
            (run.out / "MAINTENANCE_EXPORT.json").write_bytes(raw)
            packed = io.BytesIO()
            with gzip.GzipFile(filename="", fileobj=packed, mode="wb",
                               compresslevel=9, mtime=0) as stream:
                stream.write(raw)
            compressed = packed.getvalue()
            (run.out / "MAINTENANCE_EXPORT.json.gz").write_bytes(compressed)
            meta["compressed"] = identity(compressed)
            meta["compression"] = "gzip; mtime=0; filename empty"
            if len(compressed) > MAX_COMPRESSED_STDOUT_BYTES:
                meta["export_status"] = "ARTIFACT_ONLY_COMPRESSED_SIZE_BOUND"
            else:
                total = (len(compressed) + RAW_CHUNK_BYTES - 1) // RAW_CHUNK_BYTES
                parts = []
                for order in range(total):
                    chunk = compressed[order * RAW_CHUNK_BYTES:(order + 1) * RAW_CHUNK_BYTES]
                    part = {
                        "bundle_sha256": meta["compressed"]["sha256"],
                        "order": order + 1, "of": total,
                        "offset": order * RAW_CHUNK_BYTES,
                        "decoded": identity(chunk),
                        "base64": base64.b64encode(chunk).decode("ascii"),
                    }
                    parts.append(b"P196_MAIN_MAINTENANCE_EXPORT_PART " + canonical(part))
                meta.update({"export_status": "COMPLETE_STDOUT_BUNDLE",
                             "complete_bundle_in_stdout": True, "parts": total})
                meta_line = b"P196_MAIN_MAINTENANCE_EXPORT_META " + canonical(meta)
                wire = meta_line + b"".join(parts)
                if len(wire) <= MAX_STDOUT_WIRE_BYTES:
                    save_json(run.out / "EXPORT_META.json", meta)
                    (run.out / "EXPORT_STDOUT.txt").write_bytes(wire)
                    sys.stdout.write(wire.decode("ascii"))
                    sys.stdout.flush()
                    return
                meta.update({"export_status": "ARTIFACT_ONLY_STDOUT_WIRE_BOUND",
                             "complete_bundle_in_stdout": False, "parts": 0,
                             "would_be_wire_bytes": len(wire)})
    # A capped stdout transport never truncates a supposedly complete bundle.
    # The unchanged mandatory artifact contains exact generated files and logs.
    save_json(run.out / "EXPORT_META.json", meta)
    wire = b"P196_MAIN_MAINTENANCE_EXPORT_META " + canonical(meta)
    require(len(wire) <= MAX_STDOUT_WIRE_BYTES, "Unexpected oversized metadata")
    (run.out / "EXPORT_STDOUT.txt").write_bytes(wire)
    sys.stdout.write(wire.decode("ascii"))
    sys.stdout.flush()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    root, out = args.checkout.resolve(), args.evidence.resolve()
    require(root.is_dir() and not out.is_relative_to(root)
            and not root.is_relative_to(out), "Evidence must be outside the checkout")
    run = Runner(root, out)
    def stopped(signum, _frame):
        raise StopRequested("Termination signal " + str(signum))
    signal.signal(signal.SIGTERM, stopped)
    signal.signal(signal.SIGINT, stopped)
    passed = False
    try:
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
                and os.environ.get("GITHUB_REF") == "refs/heads/main"
                and os.environ.get("GITHUB_EVENT_NAME") == "push",
                "Only the reviewed main push job may use this worker")
        raw_script, _ = exact_read(Path(__file__).resolve())
        require(identity(raw_script)["sha256"]
                == os.environ.get("P196_MAINTENANCE_SCRIPT_SHA256"),
                "Worker source differs from the workflow pin")
        run.result["worker_source"] = identity(raw_script)
        run.internal("bind-frozen-candidate", lambda: bind_basic(run))
        fetch_history(run)
        run.internal("bind-exact-delta-and-output-contract",
                     lambda: bind_delta_and_allowlist(run))
        run_maintenance(run)
        run.finalizing = True
        snapshot_generated(run, attest=True)
        run.result["status"] = "PASS_CHANGED_ONLY_MAINTENANCE"
        passed = True
    except BaseException as exc:
        run.result.update({"status": "FAILED_OR_INTERRUPTED",
                           "failure_type": type(exc).__name__,
                           "failure_message": str(exc), "checked_tree": None})
        run.finalizing = True
        if run.allowed and run.result.get("input_bound"):
            try:
                snapshot_generated(run, attest=False)
            except BaseException as snapshot_error:
                run.result["failed_snapshot"] = {
                    "type": type(snapshot_error).__name__, "message": str(snapshot_error)}
    finally:
        run.result["finished_monotonic_ns"] = time.monotonic_ns()
        run.result["maintenance_before_export_elapsed_ns"] = (
            run.result["finished_monotonic_ns"] - run.started)
        elapsed = run.result["maintenance_before_export_elapsed_ns"]
        run.result["maintenance_before_export_seconds"] = (
            str(elapsed // 10**9) + "." + str(elapsed % 10**9).zfill(9))
        run.result["elapsed_measurement_scope"] = (
            "Worker entry through maintenance and local tree capture; "
            "stdout export and artifact upload are excluded.")
        run.result["maintenance_cost_is_separate_from_native_ledger"] = True
        run.save()
        save_json(out / "MAINTENANCE_RESULT.json", run.result)
    try:
        export_evidence(run)
    except BaseException as exc:
        save_json(out / "EXPORT_FAILURE.json", {
            "type": type(exc).__name__, "message": str(exc),
            "mandatory_artifact_still_required": True,
            "maintenance_result_unchanged": True,
        })
        passed = False
    return 0 if passed else 1

if __name__ == "__main__":
    sys.exit(main())
