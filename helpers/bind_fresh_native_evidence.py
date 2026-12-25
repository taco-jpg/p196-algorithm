#!/usr/bin/env python3
"""Stage fresh native evidence offline for one pinned successful provider run.

No Lean execution, workflow dispatch, Git fetch, ref update, or canonical record
installation occurs here. Provider JSON and the artifact ZIP must come from a
trusted authenticated acquisition; offline consistency cannot authenticate that
acquisition. Final organization gates remain separately mandatory.
"""
from __future__ import annotations

import argparse
import ctypes
import errno
import datetime as dt
import gzip
import hashlib
import types
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import zipfile

sys.dont_write_bytecode = True
PIN = json.loads(r'''{
  "schema": "p196.fresh-native-binding-producer-pins.v1",
  "repository": "taco-jpg/p196-algorithm",
  "candidate_commit": "f1456b7c541ac609c61e2124121ae82f9aeb8712",
  "candidate_tree": "442a418d6d6c27117a04800db6d00dfcf32f2279",
  "inventory": {
    "git_blob": "010e1675c005b978821313fbdc0481ebec825fc4",
    "bytes": 3378716,
    "sha256": "eba7471764c0486024d78e75c852906b095f59526d7a9a111625e403ae9129fd",
    "freeze_native_identity": "735ac8fe477be29aee2446a8998f81cd6dd1cf9382338073c643222be29db3e5"
  },
  "transport_manifest_sha256": "45d2212608233d9f3727c1b23632dfcd28d06984c152f86dd668855fae8f3e18",
  "counts": {
    "lean_modules": 7048,
    "native_repository_files": 7665,
    "registered_endpoint_entries": 12709,
    "registered_projects": 609,
    "registry_fragments": 609,
    "mathematical_inputs": 7661
  },
  "runtime_pins": {
    "CHECKER_COMMIT": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "LEAN_COMMIT": "6caaee842e9495688c1567e78c0e68dbb96942aa",
    "TOOLCHAIN": "leanprover/lean4:v4.19.0"
  },
  "consumer_sources": {
    "tools/check_lean_evidence.py": {
      "git_blob": "a74348d5a9be9a7099499c8db907f33efbfdc0af",
      "bytes": 2060,
      "sha256": "2589efb2139855ea8a2b6347b33a2285090d15ea3feaf5b72e337ca8c953eb71",
      "mode": "100644"
    },
    "tools/check_composed_evidence.py": {
      "git_blob": "a7a8153479ce84fbe05ee20d6d0dd693ddb132fb",
      "bytes": 178720,
      "sha256": "ff04626770086766d1b6a38e9ee80f216851fbaa3654e4f06564e3b71ba184f2",
      "mode": "100644"
    },
    "tools/verify.py": {
      "git_blob": "2febf68e0aa1ccde5729ab4adf01dc56aeb13ef4",
      "bytes": 26855,
      "sha256": "9df271b5403ae2cfe380c41c0556b66d90bc178ce8d15de30c782ce199748ffa",
      "mode": "100644"
    },
    "tools/registry_fragments.py": {
      "git_blob": "cd0b524a26a276719bf060535b98af0982169029",
      "bytes": 3107,
      "sha256": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790",
      "mode": "100644"
    },
    "tools/lean_source.py": {
      "git_blob": "e5be91155c1263d12742047dee17bfc1a831b411",
      "bytes": 2359,
      "sha256": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
      "mode": "100644"
    }
  },
  "historical_records": {
    "docs/audit/current_composition_validation.json": {
      "git_blob": "2094bf457b0d60e13f61c3cd061981c5ee762fcb",
      "bytes": 855229,
      "sha256": "1c40fa3cd269edbddaa3bd61181e690ed9f9215263af38ab2b931bab985503ca",
      "mode": "100644"
    },
    "docs/audit/lean_ci_verification.json": {
      "git_blob": "f2fc19a818fd43b34e3aa65e7eadb4c50e9d0e21",
      "bytes": 294365,
      "sha256": "bc198b907f806f91b075a136b82bfb8dc534163d9e5548fb5eb87b5e1602ffd3",
      "mode": "100644"
    },
    "docs/audit/lean_input_manifest.json": {
      "git_blob": "60ae30647c8a060a6199e87a160c237b735ee0a2",
      "bytes": 732031,
      "sha256": "b358a824fd224e271a1ecaf987bdb3384bb93a8857b83eabd3526b025fb5b762",
      "mode": "100644"
    }
  },
  "historical_absent": [
    "docs/audit/active_ci_report.json"
  ],
  "original_baseline": "517b895d18591aaa1fb7730d1e016de89cc23153",
  "scope": "Fresh native-only provider success is separate from mandatory final organization gates. The assembler itself executes no Lean or kernel checks.",
  "execution_helpers": {
    "docs/audit/migrations/source-transport/run_phase.py": {
      "git_blob": "97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4",
      "bytes": 15646,
      "sha256": "f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429"
    },
    "docs/audit/migrations/source-transport/prepare_runtime.py": {
      "git_blob": "a4016ccc054c2af560b0297f9b0ddb2f45c47c26",
      "bytes": 17593,
      "sha256": "b5391c06594fe39a38b56d2db21eff0c832265cbc6b8dbd0c2b3866ac1a5008f"
    },
    "docs/audit/migrations/source-transport/import_source_bundle.py": {
      "git_blob": "4f875a37348bba443506a2ec85028bff4d5d2a33",
      "bytes": 8946,
      "sha256": "fef5166229d013c017f47badb668729cff2808f16ef2d0c41df5f4d27f9ea386"
    },
    "docs/audit/migrations/source-transport/publish_candidate.py": {
      "git_blob": "39cc99a27dfb0eb805034de52c0cdb24b774df83",
      "bytes": 5343,
      "sha256": "3ecb1a5b8840051e12ed7dc86599b6c8d04683145b4c14cb81fc7b6b11fbe8f5"
    }
  },
  "historical_failed_attempts": [
    {
      "run_id": 51703794945,
      "run_attempt": 1,
      "native": "skipped",
      "failure": "candidate publication permission"
    },
    {
      "run_id": 51706442449,
      "run_attempt": 1,
      "job_id": 159839871499,
      "native": "canonical phases skipped",
      "failure": "unsupported elan which --toolchain during setup"
    }
  ]
}''')
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
CONTROL_DIR = "docs/audit/migrations/source-transport"
PHASES = (
    ("candidate-identity", 30), ("elan-install", 90), ("runtime-setup", 540),
    ("reproduction-regressions", 45), ("compiler-selector-check", 30),
    ("canonical-verification", None),
)
STEP_NAMES = (
    "Initialize evidence before checkout",
    "Check out immutable control scripts",
    "Check out the exact imported candidate",
    "Check candidate commit and tree identities",
    "Restore only this candidate's migrated-identity build progress",
    "Install the unpinned elan manager for exact toolchain preparation",
    "Prepare exact Lean 4.19.0 and the official pinned checker",
    "Run the relocated alert-checker reproduction regressions",
    "Run the full canonical compilation, kernel replay and axiom gate",
    "Save candidate-bound progress after success or failure",
    "Preserve step outcomes including setup failures",
    "Preserve all phase receipts and raw logs",
)
OUTCOME_IDS = (
    "initialize", "control_checkout", "candidate_checkout", "candidate_identity",
    "cache_restore", "elan_install", "runtime_prepare", "reproduction_tests",
    "canonical_gate", "cache_save",
)
CANDIDATE_SCRIPT = r'''
test "$(git rev-parse HEAD)" = "$P196_CANDIDATE_COMMIT"
test "$(git rev-parse HEAD^{tree})" = "$P196_CANDIDATE_TREE"
test -z "$(git status --porcelain=v1 --untracked-files=all)"
'''
ELAN_SCRIPT = r'''
curl --fail --silent --show-error --location --connect-timeout 30 --max-time 60 \
  https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | bash -s -- -y --default-toolchain none
printf "%s\n" "$ELAN_HOME/bin" >> "$GITHUB_PATH"
'''
SELECTOR_SCRIPT = r'''
import json, os
from pathlib import Path
selectors = ("LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN")
present = [name for name in selectors if name in os.environ]
expected = Path("lean/lean-toolchain").read_text().strip()
observed = os.environ.get("ELAN_TOOLCHAIN")
print(json.dumps({"alternate_selectors_present": present, "elan_toolchain": observed, "expected_toolchain": expected}))
if present or observed != expected:
    raise SystemExit("Compiler selection differs from the prepared runtime")
'''


class BindingError(ValueError):
    pass


def need(ok, message):
    if not ok:
        raise BindingError(message)


def exact_value(actual, expected):
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, dict):
        return actual.keys() == expected.keys() and all(
            exact_value(actual[key], expected[key]) for key in expected)
    if isinstance(expected, (list, tuple)):
        return len(actual) == len(expected) and all(
            exact_value(a, b) for a, b in zip(actual, expected))
    return actual == expected


def equal(actual, expected, label):
    need(exact_value(actual, expected), label + " differs")


def integer(value, label, minimum=0):
    need(type(value) is int and value >= minimum, label + " is not an integer in scope")
    return value


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON member: " + key)
        result[key] = value
    return result


def parse_json(raw, label):
    def bad_constant(value):
        raise BindingError(label + ": non-finite JSON number")
    value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                       parse_constant=bad_constant)
    need(type(value) is dict, label + " must contain a JSON object")
    return value


def relative(value):
    need(isinstance(value, str) and bool(value), "Empty or non-string relative path")
    need(not any(ord(c) < 32 or c == "\\" for c in value), "Unsafe relative path")
    parts = value.split("/")
    need(not value.startswith("/") and all(p not in ("", ".", "..") for p in parts),
         "Non-canonical relative path: " + value)
    need(":" not in value, "Colon is not allowed in this path")
    return value


def absolute_posix(value):
    need(isinstance(value, str) and value.startswith("/") and not value.startswith("//"),
         "Expected an absolute runner path")
    need(not any(ord(c) < 32 or c == "\\" for c in value), "Unsafe runner path")
    need(all(p not in ("", ".", "..") for p in value.split("/")[1:]),
         "Non-canonical runner path")
    return PurePosixPath(value)


def regular_bytes(path):
    path = Path(path)
    need(path.resolve(strict=True) == path.absolute(), "Symlink input: " + str(path))
    with path.open("rb") as stream:
        mode = os.fstat(stream.fileno()).st_mode
        need(stat.S_ISREG(mode), "Non-regular input: " + str(path))
        raw = stream.read()
    return raw, "100755" if mode & stat.S_IXUSR else "100644"


def checked_file(root, rel, identity):
    path = root / relative(rel)
    raw, mode = regular_bytes(path)
    equal(len(raw), identity["bytes"], rel + " byte count")
    equal(sha256(raw), identity["sha256"], rel + " SHA256")
    equal(git_blob(raw), identity["git_blob"], rel + " Git blob")
    if "mode" in identity:
        equal(mode, identity["mode"], rel + " mode")
    return raw


def timestamp(value, label):
    need(isinstance(value, str), label + " lacks a timestamp")
    parsed = dt.datetime.fromisoformat(value.replace("Z", "+00:00"))
    need(parsed.tzinfo is not None, label + " lacks a timezone")
    return parsed


def interval(record, start, end, label):
    a, b = timestamp(record[start], label), timestamp(record[end], label)
    need(a <= b, label + " has reversed times")
    return a, b


def within(inner, outer, label):
    need(outer[0] <= inner[0] <= inner[1] <= outer[1], label + " lies outside its parent")


def read_git(repo, *args):
    need(args and args[0] in {"cat-file", "rev-parse", "ls-tree"},
         "Only immutable Git reads are permitted")
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0",
               GIT_NO_REPLACE_OBJECTS="1", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_SYSTEM=os.devnull)
    command = [shutil.which("git") or "/usr/bin/git", "-C", str(repo), *args]
    result = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, env=env, timeout=90, check=False)
    need(result.returncode == 0, "Required local immutable Git object is unavailable")
    return result.stdout


def commit_tree(repo, commit, tree):
    need(bool(HEX40.fullmatch(commit)) and bool(HEX40.fullmatch(tree)), "Invalid Git pin")
    equal(read_git(repo, "cat-file", "-t", commit).strip(), b"commit", "Git object type")
    equal(read_git(repo, "rev-parse", "--verify", commit + "^{tree}").strip().decode(),
          tree, "Pinned commit tree")


def tree_rows(repo, commit, paths):
    raw = read_git(repo, "ls-tree", "-r", "-z", "--full-tree", commit, "--", *paths)
    result = {}
    for entry in raw.split(b"\0"):
        if not entry:
            continue
        head, name = entry.split(b"\t", 1)
        mode, kind, oid = head.decode("ascii").split()
        path = relative(name.decode("utf-8"))
        need(path not in result, "Duplicate Git tree path")
        result[path] = (mode, kind, oid)
    return result


def mathematical_path(path):
    p = PurePosixPath(path)
    return (path.startswith("lean/") and ".lake" not in p.parts
            and (p.suffix in {".lean", ".json", ".toml"} or p.name == "lean-toolchain"))


def current_mathematical_paths(root):
    base = root / "lean"
    need(base.resolve(strict=True) == base and base.is_dir(), "Invalid Lean root")
    result = set()
    for parent, directories, files in os.walk(base, followlinks=False):
        directories[:] = [d for d in directories if d != ".lake"]
        for name in directories:
            need(not (Path(parent) / name).is_symlink(), "Symlink in mathematical input tree")
        for name in files:
            path = (Path(parent) / name).relative_to(root).as_posix()
            if mathematical_path(path):
                result.add(relative(path))
    return result


def bind_repository(root, inventory):
    commit_tree(root, PIN["candidate_commit"], PIN["candidate_tree"])
    rows = inventory["repository_inputs"]
    equal(len(rows), PIN["counts"]["native_repository_files"], "Repository input count")
    identities = {}
    for row in rows:
        path = relative(row["path"])
        need(path not in identities, "Duplicate frozen input")
        equal(row["type"], "blob", path + " Git type")
        need(row["mode"] in {"100644", "100755"}, "Unsupported frozen mode")
        need(bool(HEX40.fullmatch(row["git_blob"])) and bool(HEX64.fullmatch(row["sha256"])),
             "Malformed frozen input hash")
        integer(row["bytes"], path + " bytes")
        identities[path] = row
    observed = tree_rows(root, PIN["candidate_commit"],
                         ["lean", ".gitattributes", "tools/verify.py",
                          "tools/lean_source.py", "tools/registry_fragments.py"])
    for path, row in identities.items():
        equal(observed.get(path), (row["mode"], "blob", row["git_blob"]), path + " source tuple")
        checked_file(root, path, row)
    math = {p: row["git_blob"] for p, row in identities.items() if mathematical_path(p)}
    equal(len(math), PIN["counts"]["mathematical_inputs"], "Mathematical input count")
    equal({p for p in observed if mathematical_path(p)}, set(math), "Candidate mathematical universe")
    equal(current_mathematical_paths(root), set(math), "Current mathematical universe")
    return math


def bind_sources(root, controls, execution):
    for path, identity in PIN["consumer_sources"].items():
        checked_file(root, path, identity)
    commit_tree(controls, execution["control_commit"], execution["control_tree"])
    rows = tree_rows(controls, execution["control_commit"], list(execution["control_sources"]))
    for path, identity in execution["control_sources"].items():
        entry = rows.get(path)
        need(entry is not None and entry[0] in {"100644", "100755"} and entry[1] == "blob",
             "Missing regular control source: " + path)
        equal(entry[2], identity["git_blob"], path + " control blob")
        raw = read_git(controls, "cat-file", "blob", entry[2])
        equal(len(raw), identity["bytes"], path + " control bytes")
        equal(sha256(raw), identity["sha256"], path + " control hash")
    workflow = read_git(controls, "cat-file", "blob",
                        execution["control_sources"][execution["workflow_path"]]["git_blob"])
    need(workflow.count(b"\n  native:\n") == 1, "Ambiguous native job boundary")
    suffix = b"  native:\n" + workflow.split(b"\n  native:\n", 1)[1]
    equal(len(suffix), execution["native_block"]["bytes"], "Native block bytes")
    equal(sha256(suffix), execution["native_block"]["sha256"], "Native block hash")


def preserve_preimages(root):
    records = {path: checked_file(root, path, identity)
               for path, identity in PIN["historical_records"].items()}
    for path in PIN["historical_absent"]:
        target = root / relative(path)
        need(not target.exists() and not target.is_symlink(), "Expected absent record now exists: " + path)
    return records


def import_consumer(root):
    # Compile the verified source bytes directly; never consult a cached .pyc.
    names = (("registry_fragments", "tools/registry_fragments.py"),
             ("_p196_pinned_composed_consumer", "tools/check_composed_evidence.py"))
    need(all(name not in sys.modules for name, _ in names), "A consumer module is already imported")
    loaded = []
    for name, path in names:
        raw = checked_file(root, path, PIN["consumer_sources"][path])
        module = types.ModuleType(name)
        module.__file__ = str(root / path)
        module.__package__ = ""
        sys.modules[name] = module
        exec(compile(raw, module.__file__, "exec"), module.__dict__)
        checked_file(root, path, PIN["consumer_sources"][path])
        loaded.append(module)
    # The unqualified registry_fragments import resolves to the exact module above.
    # verify.py is never imported: it performs native work at import.
    return loaded[-1]


def execution_profile(raw, approved_digest):
    need(bool(HEX64.fullmatch(approved_digest)), "An independently approved profile digest is required")
    equal(sha256(raw), approved_digest, "Approved execution profile")
    value = parse_json(raw, "execution profile")
    equal(value["schema"], "p196.fresh-native-execution-profile.v1", "Execution profile schema")
    equal(value["status"], "REVIEWED_EXECUTION_PROFILE", "Execution profile status")
    for key in ("repository", "candidate_commit", "candidate_tree"):
        equal(value[key], PIN[key], "Execution profile " + key)
    for key in ("control_commit", "control_tree", "source_review_git_blob"):
        need(bool(HEX40.fullmatch(value[key])), "Malformed execution pin: " + key)
    for key in ("run_id", "run_attempt", "workflow_id", "native_job_id"):
        integer(value[key], "Execution profile " + key, 1)
    need(value["run_id"] not in {51703794945, 51706442449},
         "Known failed original attempt cannot supply fresh native evidence")
    equal(value["workflow_path"], ".github/workflows/subject-migration.yml", "Workflow path")
    equal(value["workflow_name"], "Verify physical migration native inputs", "Workflow name")
    equal(value["branch"], "maintenance/subject-migration-runtime-20261224", "Workflow branch")
    equal(value["event"], "push", "Workflow event")
    equal(value["native_job_name"], "native", "Native job name")
    equal(value["scope"], "native-only; final organization gates remain mandatory", "Execution scope")
    expected_paths = {value["workflow_path"]} | {
        CONTROL_DIR + "/" + name for name in
        ("run_phase.py", "prepare_runtime.py", "import_source_bundle.py", "publish_candidate.py")}
    equal(set(value["control_sources"]), expected_paths, "Control source universe")
    for path, identity in value["control_sources"].items():
        relative(path)
        integer(identity["bytes"], path + " bytes", 1)
        need(bool(HEX40.fullmatch(identity["git_blob"])) and bool(HEX64.fullmatch(identity["sha256"])),
             "Malformed control source identity")
    for path, identity in PIN["execution_helpers"].items():
        equal(value["control_sources"][path], identity, "Reviewed runtime/helper bytes: " + path)
    equal(value["native_block"],
          {"bytes": 9436, "sha256": "4c012e57471b240dea2725e72cc7c848d4a847c3016ce1ff0c67db9fe2f1663a"},
          "Reviewed native job contract")
    return value


def load_inventory(raw):
    expected = PIN["inventory"]
    equal(len(raw), expected["bytes"], "Inventory bytes")
    equal(sha256(raw), expected["sha256"], "Inventory SHA256")
    equal(git_blob(raw), expected["git_blob"], "Inventory Git blob")
    value = parse_json(raw, "inventory")
    for key in ("candidate_commit", "candidate_tree", "runtime_pins"):
        equal(value[key], PIN[key], "Inventory " + key)
    payload = {"schema": 1, "repository_inputs": value["repository_inputs"],
               "controls": value["controls"], "runtime_pins": value["runtime_pins"],
               "dependency_definitions": value["dependency_definitions"]}
    equal(sha256(canonical(payload)), expected["freeze_native_identity"], "Historical freeze identity")
    equal(value["native_input_identity_sha256"], expected["freeze_native_identity"],
          "Retained historical identity")
    return value


def provider_context(run, jobs, artifact, execution, archive_raw):
    integer(run["id"], "Provider run ID", 1)
    for key, expected in (
        ("id", execution["run_id"]), ("run_attempt", execution["run_attempt"]),
        ("workflow_id", execution["workflow_id"]), ("head_sha", execution["control_commit"]),
        ("head_branch", execution["branch"]), ("path", execution["workflow_path"]),
        ("name", execution["workflow_name"]), ("event", execution["event"]),
        ("status", "completed"), ("conclusion", "success"),
    ):
        equal(run[key], expected, "Provider run " + key)
    equal(run["repository"]["full_name"], PIN["repository"], "Provider repository")
    equal(run["head_repository"]["full_name"], PIN["repository"], "Provider head repository")
    entries = jobs["jobs"]
    need(type(entries) is list, "Provider jobs must be an array")
    equal(jobs["total_count"], len(entries), "Complete provider jobs page")
    equal(len(entries), 1, "Native-only job count")
    job = entries[0]
    for key, expected in (
        ("id", execution["native_job_id"]), ("run_id", execution["run_id"]),
        ("run_attempt", execution["run_attempt"]), ("head_sha", execution["control_commit"]),
        ("name", execution["native_job_name"]), ("status", "completed"),
        ("conclusion", "success"),
    ):
        equal(job[key], expected, "Provider native job " + key)
    job_time = interval(job, "started_at", "completed_at", "Provider native job")
    need(timestamp(run["run_started_at"], "Provider workflow") <= job_time[0],
         "Native job predates provider workflow")
    for name in STEP_NAMES:
        matches = [step for step in job["steps"] if step.get("name") == name]
        equal(len(matches), 1, "Provider step uniqueness: " + name)
        equal(matches[0]["status"], "completed", "Provider step status: " + name)
        equal(matches[0]["conclusion"], "success", "Provider step conclusion: " + name)
        within(interval(matches[0], "started_at", "completed_at", name), job_time, name)
    artifact_id = integer(artifact["id"], "Provider artifact ID", 1)
    equal(artifact["name"],
          "physical-migration-native-%s-%s" % (execution["run_id"], execution["run_attempt"]),
          "Native artifact name")
    equal(artifact["expired"], False, "Provider artifact expiration")
    equal(artifact["workflow_run"]["id"], execution["run_id"], "Artifact run")
    equal(artifact["workflow_run"]["head_sha"], execution["control_commit"], "Artifact control")
    equal(artifact["workflow_run"]["head_branch"], execution["branch"], "Artifact branch")
    equal(artifact["digest"], "sha256:" + sha256(archive_raw), "Provider artifact digest")
    equal(artifact["size_in_bytes"], len(archive_raw), "Provider artifact size")
    return {"job": job, "job_time": job_time, "artifact_id": artifact_id}


class Artifact:
    """Read named members in memory; never extract paths from an untrusted ZIP."""

    def __init__(self, raw):
        self.zip = zipfile.ZipFile(io.BytesIO(raw), "r")
        self.members = {}
        total = 0
        for item in self.zip.infolist():
            equal(item.orig_filename, item.filename, "ZIP filename normalization")
            if item.is_dir():
                equal(item.file_size, 0, "Directory entry data size")
            name = relative(item.filename[:-1] if item.is_dir() else item.filename)
            need(name not in self.members, "Duplicate artifact member")
            need(not item.flag_bits & 1, "Encrypted artifact member")
            mode = item.external_attr >> 16
            kind = stat.S_IFMT(mode)
            need(kind in ({0, stat.S_IFDIR} if item.is_dir() else {0, stat.S_IFREG}),
                 "Non-regular artifact member")
            need(item.file_size <= 64 * 1024 * 1024, "Oversized artifact member")
            total += item.file_size
            need(total <= 512 * 1024 * 1024, "Oversized uncompressed native artifact")
            self.members[name] = item
        self.read_members = {}

    def raw(self, name):
        relative(name)
        need(name in self.members and not self.members[name].is_dir(),
             "Required artifact member is missing: " + name)
        raw = self.zip.read(self.members[name])
        self.read_members[name] = {"bytes": len(raw), "sha256": sha256(raw)}
        return raw

    def json(self, name):
        return parse_json(self.raw(name), name)

    def require_layout(self, required, optional=(), directories=("runtime",)):
        files = {name for name, member in self.members.items() if not member.is_dir()}
        dirs = set(self.members) - files
        need(set(required) <= files, "Required native artifact members are missing")
        need(files <= set(required) | set(optional), "Unexpected native artifact file")
        need(dirs <= set(directories), "Unexpected native artifact directory")
        return files

    def close(self):
        self.zip.close()


def phase_record(artifact, name, timeout, execution, job_time):
    receipt = artifact.json(name + ".json")
    for key, expected in (
        ("schema_version", 1), ("phase", name), ("status", "passed"),
        ("argv_exact", True), ("returncode", 0), ("runner_exit_code", 0),
        ("interruption_signal", None), ("native_acceptance", "not-assessed"),
    ):
        equal(receipt[key], expected, name + " " + key)
    observed_timeout = receipt["timeout_seconds"]
    if timeout is None:
        equal(observed_timeout, None, name + " timeout")
    else:
        need(type(observed_timeout) in (int, float) and observed_timeout == timeout,
             name + " timeout differs")
    need(not receipt.get("terminated_remaining_descendants")
         and not receipt.get("evidence_finalization_errors")
         and not receipt.get("error"), name + " has an execution/finalization error")
    expected_run = {
        "GITHUB_REPOSITORY": PIN["repository"], "GITHUB_SHA": execution["control_commit"],
        "GITHUB_RUN_ID": str(execution["run_id"]), "GITHUB_RUN_ATTEMPT": str(execution["run_attempt"]),
        "GITHUB_WORKFLOW": execution["workflow_name"], "GITHUB_JOB": "native",
        "GITHUB_EVENT_NAME": execution["event"],
        "P196_CANDIDATE_COMMIT": PIN["candidate_commit"], "P196_CANDIDATE_TREE": PIN["candidate_tree"],
    }
    equal(receipt["run"], expected_run, name + " run context")
    equal(receipt["source"], {
        "status": "git-head-identity", "commit": PIN["candidate_commit"], "tree": PIN["candidate_tree"],
        "scope": "Git HEAD identity; not an assertion that every working file equals HEAD.",
    }, name + " source context")
    absolute_posix(receipt["cwd"])
    need(type(receipt["argv"]) is list and all(isinstance(s, str) for s in receipt["argv"]),
         name + " argv is malformed")
    times = interval(receipt, "started_at", "finished_at", name)
    within(times, job_time, name)
    log = receipt["log"]
    equal(log["path"], name + ".log", name + " log path")
    raw = artifact.raw(name + ".log")
    for key, expected in (
        ("bytes", len(raw)), ("sha256", sha256(raw)), ("stream_bytes", len(raw)),
        ("stream_sha256", sha256(raw)), ("finalization", "completed"),
        ("file_fsync_succeeded", True),
    ):
        equal(log[key], expected, name + " log " + key)
    return receipt, times, raw


def normalized_script(value):
    need(isinstance(value, str), "Script argument must be text")
    return textwrap.dedent(value).strip()


def bind_phase_arguments(phases):
    cwd = absolute_posix(phases["canonical-verification"]["cwd"])
    equal(cwd.name, "repository", "Canonical checkout directory")
    workspace = cwd.parent
    control = workspace / ".migration-control" / CONTROL_DIR
    for name, _ in PHASES:
        equal(phases[name]["cwd"], str(cwd), name + " cwd")
    for name, script in (("candidate-identity", CANDIDATE_SCRIPT), ("elan-install", ELAN_SCRIPT)):
        argv = phases[name]["argv"]
        equal(argv[:-1], ["bash", "--noprofile", "--norc", "-e", "-o", "pipefail", "-c"],
              name + " shell argv")
        equal(normalized_script(argv[-1]), normalized_script(script), name + " script")
    argv = phases["compiler-selector-check"]["argv"]
    equal(argv[:-1], ["python3", "-c"], "Selector argv")
    equal(normalized_script(argv[-1]), normalized_script(SELECTOR_SCRIPT), "Selector script")
    argv = phases["canonical-verification"]["argv"]
    equal(argv[:3], ["python3", "tools/verify.py", "--report-json"], "Full verification argv")
    equal(len(argv), 4, "Full verification argv length")
    report_path = absolute_posix(argv[3])
    equal(report_path.name, "native-verification.json", "Native report output name")
    evidence_dir = report_path.parent
    equal(evidence_dir.name, "physical-migration-native", "Native evidence directory")
    need(not evidence_dir.is_relative_to(cwd), "Evidence directory lies in the source checkout")
    argv = phases["runtime-setup"]["argv"]
    equal(len(argv), 8, "Runtime setup argv length")
    equal(argv[:7], ["python3", str(control / "prepare_runtime.py"), "--repo", str(cwd),
                    "--evidence-dir", str(evidence_dir / "runtime"), "--github-env"],
          "Runtime setup argv")
    absolute_posix(argv[7])
    equal(phases["reproduction-regressions"]["argv"],
          ["python3", "calculation/certificates/trace-checking/two-epoch-alert-regressions/test_alert_check.py"],
          "Reproduction regression argv")
    return cwd, evidence_dir


def runtime_identity(value, label, minimum_bytes=1):
    need(type(value) is dict, label + " identity is missing")
    path = absolute_posix(value["path"])
    integer(value["bytes"], label + " byte count", minimum_bytes)
    need(bool(HEX64.fullmatch(value["sha256"])), label + " hash is malformed")
    need(isinstance(value["mode"], str) and re.fullmatch(r"0o[0-7]{3,4}", value["mode"]),
         label + " mode is malformed")
    return path


def wrapper_bytes(native):
    return ("#!/usr/bin/env bash\n# P196 job-local wall-bound wrapper v1\n"
            "set -euo pipefail\nulimit -v 8388608\nulimit -s 65536\nulimit -t 1200\n"
            "exec /usr/bin/timeout --signal=KILL 1200s "
            + shlex.quote(str(native)) + ' "$@"\n').encode()


def runtime_record(artifact, phase_times, cwd, evidence_dir, inventory):
    runtime = artifact.json("runtime/runtime-preparation.json")
    pins = PIN["runtime_pins"]
    for key, expected in (
        ("schema_version", 1), ("status", "tools-prepared"),
        ("native_verification", "not-run"), ("main_updated", False),
        ("toolchain", pins["TOOLCHAIN"]), ("lean_commit", pins["LEAN_COMMIT"]),
        ("checker_commit", pins["CHECKER_COMMIT"]), ("github_env_exported", True),
        ("checker_smoke_test", "Init.Prelude only"), ("wall_seconds", 1200),
        ("cpu_seconds", 1200), ("virtual_memory_kib", 8388608), ("stack_kib", 65536),
    ):
        equal(runtime[key], expected, "Runtime " + key)
    times = interval(runtime, "started_at", "finished_at", "Runtime preparation")
    within(times, phase_times["runtime-setup"], "Runtime preparation")
    equal(runtime["alternate_lean_selectors"]["required_absent_at_gate"],
          ["LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN"], "Alternate selector policy")
    lean = runtime["lean"]
    original = runtime_identity(lean["original"], "Original compiler")
    native = runtime_identity(lean["native"], "Native compiler")
    wrapped = runtime_identity(lean["wrapper"], "Compiler wrapper")
    equal(original, wrapped, "Original compiler location")
    equal(native, original.with_name("lean.p196-native-v419"), "Native compiler backup")
    equal(lean["githash"], pins["LEAN_COMMIT"], "Observed compiler Git hash")
    need("version 4.19.0," in lean["version"], "Observed compiler version differs")
    for key in ("bytes", "sha256", "mode"):
        equal(lean["original"][key], lean["native"][key], "Retained compiler " + key)
    checker = runtime_identity(runtime["checker_native"], "Native checker")
    checker_wrapper = runtime_identity(runtime["checker_wrapper"], "Checker wrapper")
    checker_source = absolute_posix(runtime["checker_source"]["path"])
    equal(checker, checker_source / ".lake/build/bin/lean4checker", "Native checker location")
    equal(runtime["checker_source"]["commit"], pins["CHECKER_COMMIT"], "Checker source commit")
    equal(runtime["checker_source"]["clean_before_and_after_build"], True, "Checker clean source")
    for identity, executable in ((lean["wrapper"], native),
                                 (runtime["checker_wrapper"], checker)):
        body = wrapper_bytes(executable)
        equal(identity["bytes"], len(body), "Bounded wrapper bytes")
        equal(identity["sha256"], sha256(body), "Bounded wrapper hash")
        equal(identity["mode"], "0o755", "Bounded wrapper mode")
    for identity in (lean["native"], runtime["checker_native"]):
        need(int(identity["mode"], 8) & 0o111, "Native tool is not executable")
    toolchain = runtime["toolchain_file"]
    equal(runtime_identity(toolchain, "Runtime toolchain file"), cwd / "lean/lean-toolchain",
          "Runtime toolchain path")
    frozen_toolchain = next(r for r in inventory["repository_inputs"] if r["path"] == "lean/lean-toolchain")
    for key in ("bytes", "sha256"):
        equal(toolchain[key], frozen_toolchain[key], "Runtime toolchain " + key)
    equal(runtime["exports"], {
        "LEAN4CHECKER": str(checker_wrapper), "LEAN_NUM_THREADS": "1",
        "ELAN_TOOLCHAIN": pins["TOOLCHAIN"], "KERNEL_REPLAY_JOBS": "1",
        "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1",
    }, "Prepared runtime exports")
    commands = runtime["commands"]
    need(type(commands) is list and bool(commands), "Runtime command evidence is missing")
    observed_commands = []
    for index, entry in enumerate(commands, 1):
        equal(entry["status"], "passed", "Runtime command status")
        equal(entry["returncode"], 0, "Runtime command result")
        equal(entry["log"], "runtime-command-%03d.log" % index, "Runtime command log")
        within(interval(entry, "started_at", "finished_at", "Runtime command"), times, "Runtime command")
        raw = artifact.raw("runtime/" + entry["log"])
        equal(entry["log_bytes"], len(raw), "Runtime command log bytes")
        equal(entry["log_sha256"], sha256(raw), "Runtime command log hash")
        observed_commands.append((entry["argv"], entry["cwd"], raw))
    lean_cwd = str(cwd / "lean")
    checker_cwd = str(checker_source)
    expected_commands = [
        (["elan", "toolchain", "install", pins["TOOLCHAIN"]], lean_cwd, 600),
        (["elan", "which", "lean"], lean_cwd, 60),
        ([str(original), "--version"], lean_cwd, 60),
        ([str(original), "--githash"], lean_cwd, 60),
        ([str(original), "--version"], lean_cwd, 60),
        ([str(original), "--githash"], lean_cwd, 60),
        (["git", "clone", "--depth", "1", "--branch", "v4.19.0",
          "https://github.com/leanprover/lean4checker", str(checker_source)],
         str(checker_source.parent), 180),
        (["git", "rev-parse", "HEAD"], checker_cwd, 60),
        (["git", "status", "--porcelain=v1", "--untracked-files=all"], checker_cwd, 60),
        (["lake", "build", "Lean4Checker"], checker_cwd, 1800),
        (["lake", "build", "lean4checker"], checker_cwd, 1800),
        (["git", "status", "--porcelain=v1", "--untracked-files=all"], checker_cwd, 60),
        (["git", "rev-parse", "HEAD"], checker_cwd, 60),
        (["lake", "env", str(checker_wrapper), "Init.Prelude"], lean_cwd, 1230),
    ]
    equal(len(commands), len(expected_commands), "Runtime command coverage")
    for entry, (argv, directory, timeout) in zip(commands, expected_commands):
        equal(entry["argv"], argv, "Runtime command argv")
        equal(entry["cwd"], directory, "Runtime command cwd")
        equal(entry["timeout_seconds"], timeout, "Runtime command timeout")
    equal(observed_commands[1][2].decode().strip(), str(original), "Elan selected executable")
    for index in (2, 4):
        equal(observed_commands[index][2].decode().strip(), lean["version"], "Compiler version log")
    for index in (3, 5):
        equal(observed_commands[index][2].decode().strip(), pins["LEAN_COMMIT"], "Compiler Git log")
    for index in (7, 12):
        equal(observed_commands[index][2].decode().strip(), pins["CHECKER_COMMIT"], "Checker Git log")
    for index in (8, 11):
        equal(observed_commands[index][2].strip(), b"", "Checker clean source log")
    cache = runtime["replay_cache"]
    expected_cache = {
        "schema_version": 1, "toolchain": pins["TOOLCHAIN"], "lean_commit": pins["LEAN_COMMIT"],
        "lean_native_sha256": lean["native"]["sha256"], "checker_commit": pins["CHECKER_COMMIT"],
        "checker_native_sha256": runtime["checker_native"]["sha256"],
        "verifier_sha256": PIN["consumer_sources"]["tools/verify.py"]["sha256"],
        "replay_key_contract": "sha256(toolchain + olean + optional Lake trace)",
    }
    equal(cache["expected"], expected_cache, "Runtime replay binding")
    equal(cache["canonical_ledger_entries_rewritten"], False, "Replay ledger preservation")
    equal(cache["binding_path"], str(cwd / "lean/.lake/p196-runtime-binding.json"), "Replay binding path")
    equal(runtime_identity(cache["binding"], "Replay binding"), absolute_posix(cache["binding_path"]),
          "Replay binding identity path")
    body = json_bytes(expected_cache)
    equal(cache["binding"]["sha256"], sha256(body), "Replay binding bytes hash")
    equal(cache["binding"]["bytes"], len(body), "Replay binding byte count")
    action = cache["action"]
    need(action in {"retained-exact-tool-bound-ledger", "quarantined-unbound-ledger",
                    "fresh-ledger-required"}, "Unknown replay cache action")
    if action == "retained-exact-tool-bound-ledger":
        equal(cache["previous_binding_matches"], True, "Retained replay tool binding")
        equal(cache["previous_binding_parse_error"], None, "Retained replay binding parsing")
        equal(artifact.json("runtime/previous-runtime-binding.json"), expected_cache,
              "Retained previous runtime binding")
        runtime_identity(cache["ledger_before"], "Retained replay ledger", minimum_bytes=0)
    elif action == "quarantined-unbound-ledger":
        equal(cache["previous_binding_matches"], False, "Quarantined replay binding")
        before, retained = cache["ledger_before"], cache["retained_ledger"]
        runtime_identity(before, "Original unbound ledger", minimum_bytes=0)
        equal(runtime_identity(retained, "Retained unbound ledger", minimum_bytes=0),
              evidence_dir / "runtime/unbound-kernel-replay-ok.json", "Quarantined ledger path")
        raw = artifact.raw("runtime/unbound-kernel-replay-ok.json")
        for value in (before, retained):
            equal(value["sha256"], sha256(raw), "Quarantined ledger hash")
            equal(value["bytes"], len(raw), "Quarantined ledger size")
    else:
        need("ledger_before" not in cache, "Fresh replay cache unexpectedly has a prior ledger")
    return runtime


def strict_report_counters(report):
    for phase, key in (("build", "returncode"), ("build", "selected_module_count"), ("kernel_replay", "module_count"),
                       ("kernel_replay", "accepted_unchanged_count"),
                       ("kernel_replay", "requested_replay_count"),
                       ("kernel_replay", "incomplete_count"), ("axioms", "endpoint_entries_checked")):
        integer(report["phases"][phase][key], "Native " + phase + " " + key)


def native_artifact_context(artifact, execution, provider, inventory, consumer):
    job_time = provider["job_time"]
    started, outcomes = artifact.json("job-started.json"), artifact.json("job-outcomes.json")
    for receipt, expected_status in (
        (started, "started-before-checkout"), (outcomes, "step-outcomes-recorded")
    ):
        for key, expected in (
            ("schema_version", 1), ("status", expected_status), ("job", "native"),
            ("control_commit", execution["control_commit"]), ("candidate_commit", PIN["candidate_commit"]),
            ("candidate_tree", PIN["candidate_tree"]),
            ("manifest_sha256", PIN["transport_manifest_sha256"]), ("main_updated", False),
        ):
            equal(receipt[key], expected, "Job artifact " + key)
    equal(started["run_id"], str(execution["run_id"]), "Job-started run")
    equal(started["run_attempt"], str(execution["run_attempt"]), "Job-started attempt")
    equal(started["native_verification"], "not-run", "Initialization scope")
    equal(outcomes["native_verification"], "see-canonical-report-and-phase-status", "Outcomes scope")
    equal(parse_json(artifact.raw("job-initialization.log"), "Initialization log"), started,
          "Initialization raw log")
    equal(parse_json(artifact.raw("job-outcomes.log"), "Outcomes log"), outcomes, "Outcomes raw log")
    for name in OUTCOME_IDS:
        equal(outcomes["steps"][name], {"outcome": "success", "conclusion": "success"},
              "Recorded step outcome " + name)
    phases, phase_times, phase_logs = {}, {}, {}
    previous_end = job_time[0]
    for name, timeout in PHASES:
        phases[name], phase_times[name], phase_logs[name] = phase_record(
            artifact, name, timeout, execution, job_time)
        need(previous_end <= phase_times[name][0], "Native phase ordering differs")
        previous_end = phase_times[name][1]
    cwd, evidence_dir = bind_phase_arguments(phases)
    runtime = runtime_record(artifact, phase_times, cwd, evidence_dir, inventory)
    selector = parse_json(phase_logs["compiler-selector-check"], "Selector log")
    equal(selector, {"alternate_selectors_present": [],
                     "elan_toolchain": PIN["runtime_pins"]["TOOLCHAIN"],
                     "expected_toolchain": PIN["runtime_pins"]["TOOLCHAIN"]}, "Compiler selector result")
    raw = artifact.raw("native-verification.json")
    report = parse_json(raw, "Native verification report")
    for key, expected in (("schema", 1), ("status", "passed"), ("mode", "full"),
                          ("base", None), ("errors", [])):
        equal(report[key], expected, "Native report " + key)
    for key, expected in inventory["expected_native_report_identity_fields"].items():
        equal(report[key], expected, "Runtime-observed report " + key)
    equal(report["compiler_version"], runtime["lean"]["version"], "Report compiler version")
    strict_report_counters(report)
    equal(report["phases"]["build"]["selected_module_count"], PIN["counts"]["lean_modules"],
          "Full compiler module count")
    equal(report["phases"]["kernel_replay"]["module_count"], PIN["counts"]["lean_modules"],
          "Full kernel module count")
    equal(report["phases"]["axioms"]["endpoint_entries_checked"],
          PIN["counts"]["registered_endpoint_entries"], "Full endpoint count")
    equal(report["requested_build_modules"], sorted(report["source_modules_sha256"]),
          "Full requested module list")
    equal(len(report["requested_audit_projects"]), PIN["counts"]["registered_projects"],
          "Full requested project count")
    for audit in report["endpoint_audits"].values():
        for axioms in audit["observed_axioms"].values():
            need(type(axioms) is list and all(isinstance(a, str) for a in axioms),
                 "Observed axioms are not an explicit list")
    consumer.validate_phases(report, "fresh pinned native report")
    if runtime["replay_cache"]["action"] != "retained-exact-tool-bound-ledger":
        equal(report["phases"]["kernel_replay"]["accepted_unchanged_count"], 0,
              "Fresh or quarantined ledger reused unbound acceptance")
    within(interval(report, "started_at_utc", "updated_at_utc", "Native report"),
           phase_times["canonical-verification"], "Native report")
    need(b"ALL CHECKS PASSED" in phase_logs["canonical-verification"].splitlines(),
         "Canonical raw log lacks the verifier's terminal success line")
    bind_artifact_layout(artifact, runtime)
    return {"report": report, "raw_report": raw, "runtime": runtime,
            "phases": phases, "job_started": started, "job_outcomes": outcomes,
            "runner_checkout": str(cwd), "runner_evidence": str(evidence_dir)}


def bind_artifact_layout(artifact, runtime):
    required = {"job-started.json", "job-initialization.log", "job-outcomes.json",
                "job-outcomes.log", "native-verification.json", "runtime/runtime-preparation.json"}
    required |= {name + suffix for name, _ in PHASES for suffix in (".json", ".log")}
    required |= {"runtime/" + command["log"] for command in runtime["commands"]}
    cache = runtime["replay_cache"]
    previous = "runtime/previous-runtime-binding.json"
    optional = set()
    if cache["previous_binding_matches"] is True or cache["previous_binding_parse_error"] is not None:
        required.add(previous)
    else:
        # Absent or parsed nonmatching bindings share these metadata fields.
        optional.add(previous)
    if cache["action"] == "quarantined-unbound-ledger":
        required.add("runtime/unbound-kernel-replay-ok.json")
    files = artifact.require_layout(required, optional)
    if previous in files:
        raw = artifact.raw(previous)
        try:
            old = json.loads(raw)
        except (ValueError, UnicodeError) as error:
            parse_error, matches = type(error).__name__, False
        else:
            parse_error, matches = None, old == cache["expected"]
        equal(parse_error, cache["previous_binding_parse_error"], "Preserved binding parse observation")
        equal(matches, cache["previous_binding_matches"], "Preserved binding match observation")
        if matches:
            equal(parse_json(raw, previous), cache["expected"], "Strict retained replay binding")
    else:
        equal(cache["previous_binding_matches"], False, "Absent previous binding match")
        equal(cache["previous_binding_parse_error"], None, "Absent previous binding parse error")
    equal(set(artifact.read_members), files, "Every accepted artifact file is accounted for")


def assembled_records(inventory, math, execution, profile_digest, provider_raw,
                      provider, artifact, native, archive_raw):
    report = native["report"]
    binding = {
        "schema": "p196.fresh-native-binding.v1", "status": "VALIDATED_FRESH_NATIVE_BINDING",
        "repository": PIN["repository"],
        "candidate": {"commit": PIN["candidate_commit"], "tree": PIN["candidate_tree"]},
        "execution_profile_sha256": profile_digest, "execution": execution,
        "trusted_acquisition_premise": (
            "Provider JSON and artifact ZIP were obtained through an authenticated provider channel. "
            "This offline assembler checks consistency and immutable digests, not API authenticity."),
        "provider_json": {name: {"bytes": len(raw), "sha256": sha256(raw)}
                          for name, raw in provider_raw.items()},
        "artifact": {"id": provider["artifact_id"], "bytes": len(archive_raw),
                     "sha256": sha256(archive_raw), "validated_members": dict(artifact.read_members)},
        "freeze_inventory": PIN["inventory"],
        "historical_freeze_controls": inventory["controls"],
        "historical_freeze_controls_scope": "Original preparation identity only; not the executed controller.",
        "repository_input_scope": (
            "All 7665 tuples match the candidate Git tree and current local bytes/modes. "
            "The passed candidate-identity phase checked a clean native checkout before runtime setup. "
            "These are not 7665 separately emitted runtime hash observations."),
        "runtime_observed_report_fields": inventory["expected_native_report_identity_fields"],
        "runtime": native["runtime"],
        "canonical_phase": native["phases"]["canonical-verification"],
        "candidate_identity_phase": native["phases"]["candidate-identity"],
        "compiler_selector_phase": native["phases"]["compiler-selector-check"],
        "native_report": {"original_member": "native-verification.json",
                          "retained_member": "active_ci_report.json",
                          "bytes": len(native["raw_report"]), "sha256": sha256(native["raw_report"]),
                          "bytes_unchanged": True},
        "replay": report["phases"]["kernel_replay"],
        "historical_preimages": PIN["historical_records"],
        "assembler_scope": "Metadata/identity validation only; no Lean compilation or kernel replay here.",
        "organization_acceptance": "Not claimed; final organization gates remain mandatory.",
        "library_file_hash_inventory": "Not emitted by this runtime producer; no complete library-hash claim.",
    }
    binding_raw = json_bytes(binding)
    manifest = {
        "schema": 4, "status": report["status"],
        "scope": "Every .lean/.json/.toml and lean-toolchain input under lean/, excluding every .lake subtree.",
        "baseline_commit": PIN["candidate_commit"], "verified_ci_commit": report["source_commit"],
        "verified_ci_run": execution["run_id"], "verification_mode": report["mode"],
        "input_count": len(math), "input_git_blob_sha1": math,
        "inputs_fingerprint_sha256": sha256(canonical(math)),
        "working_copy_matches_verified_inputs": True, "mismatched_paths": [],
        "single_full_ci_run_claimed": True, "single_verified_checkout_matches_all_current_inputs": True,
        "verified_lean_tree": inventory["observed_lean_tree"],
        "execution_binding_sha256": sha256(binding_raw),
        "repository_input_binding": {
            "candidate_commit": PIN["candidate_commit"], "candidate_tree": PIN["candidate_tree"],
            "count": len(inventory["repository_inputs"]), "entries": inventory["repository_inputs"],
            "tuple_fingerprint_sha256": sha256(canonical(inventory["repository_inputs"])),
            "scope": binding["repository_input_scope"],
            "excluded_readme": "lean/README.md", "runtime_per_file_observations_claimed": False,
        },
    }
    manifest_raw = json_bytes(manifest)
    receipt = {
        "schema": 4, "status": report["status"], "repository": PIN["repository"],
        "audited_commit": PIN["candidate_commit"], "verified_ci_commit": report["source_commit"],
        "evidence_type": "single-full-native-run-with-exact-source-and-execution-binding",
        "claim": "The retained full native report passed for this exact frozen candidate and current input universe.",
        "report": {"path": "active_ci_report.json", "sha256": sha256(native["raw_report"])},
        "identity": {"input_manifest": "lean_input_manifest.json",
                     "input_manifest_sha256": sha256(manifest_raw),
                     "input_fingerprint_sha256": manifest["inputs_fingerprint_sha256"],
                     "execution_binding_sha256": sha256(binding_raw),
                     "candidate_tree": PIN["candidate_tree"]},
        "ci": {"conclusion": "success", "mode": report["mode"],
               "run_id": execution["run_id"], "run_attempt": execution["run_attempt"],
               "workflow_head_sha": execution["control_commit"],
               "workflow_path": execution["workflow_path"], "workflow_name": execution["workflow_name"],
               "job_id": execution["native_job_id"], "job_conclusion": "success",
               "artifact_id": provider["artifact_id"], "workflow_scope": "native-only"},
        "scope": {"active_project_only": True, "archives_included": False,
                  "allowed_axioms": report["allowed_axioms"], "lean_toolchain": report["toolchain"],
                  "compiler_version": report["compiler_version"]},
        "counts": {"active_lean_modules": len(report["source_modules_sha256"]),
                   "registered_projects": report["registered_projects"],
                   "endpoint_entries": report["registered_endpoint_entries"],
                   "mathematical_inputs": len(math),
                   "native_repository_inputs": len(inventory["repository_inputs"])},
        "limits": [
            "This assembler performed metadata and identity checks; it did not run Lean.",
            "The successful workflow covers native verification only. Final organization gates remain mandatory.",
            "Retained tool-bound replay entries keep their observed cached-acceptance scope.",
            "Runtime receipts do not provide a complete builtin-library file-hash inventory.",
            "Old reports and preparation controls remain historical; no original-path acceptance was renamed.",
            "Provider acquisition is trusted explicitly; offline consistency is not independent API authentication.",
            "Active-source compilation does not settle P196 or supply unstated mathematical hypotheses.",
        ],
    }
    return binding_raw, manifest_raw, json_bytes(receipt)


def put(root, relative_path, raw):
    path = root / relative(relative_path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return {"bytes": len(raw), "sha256": sha256(raw), "git_blob": git_blob(raw)}


def three_member_archive(path, members):
    equal(set(members), {"active_ci_report.json", "lean_ci_verification.json",
                         "lean_input_manifest.json"}, "Full archive member universe")
    with path.open("xb") as destination:
        with gzip.GzipFile(fileobj=destination, mode="wb", filename="", mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode="w", format=tarfile.PAX_FORMAT) as archive:
                for name in sorted(members):
                    raw = members[name]
                    info = tarfile.TarInfo(name)
                    info.size, info.mode, info.mtime = len(raw), 0o644, 0
                    info.uid, info.gid, info.uname, info.gname = 0, 0, "", ""
                    archive.addfile(info, io.BytesIO(raw))
        destination.flush()
        os.fsync(destination.fileno())


def publish_no_replace(stage, output):
    """Atomically publish without replacing any pre-existing file or directory."""
    need(sys.platform.startswith("linux"), "Atomic no-replace publication requires Linux renameat2")
    try:
        library = ctypes.CDLL(None, use_errno=True)
        renameat2 = library.renameat2
    except (OSError, AttributeError) as error:
        raise BindingError("Atomic no-replace publication is unavailable; no fallback is permitted") from error
    renameat2.argtypes = (ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint)
    renameat2.restype = ctypes.c_int
    ctypes.set_errno(0)
    result = renameat2(-100, os.fsencode(stage), -100, os.fsencode(output), 1)
    if result != 0:
        code = ctypes.get_errno() or errno.EIO
        raise OSError(code, os.strerror(code), str(output))


def assemble(args):
    root, controls = args.root.resolve(strict=True), args.control_repo.resolve(strict=True)
    need(root.is_dir() and controls.is_dir(), "Source and control roots must be directories")
    parent = args.output.absolute().parent.resolve(strict=True)
    output = parent / args.output.name
    relative(output.name)
    need(not output.exists() and not output.is_symlink(), "Output must be a new path")
    for protected in (root, controls):
        need(not output.is_relative_to(protected) and not protected.is_relative_to(output),
             "Output must be outside both source/control checkouts")
    profile_raw, _ = regular_bytes(args.execution_profile.absolute())
    execution = execution_profile(profile_raw, args.execution_profile_sha256)
    provider_raw = {
        "provider-run.json": regular_bytes(args.provider_run.absolute())[0],
        "provider-jobs.json": regular_bytes(args.provider_jobs.absolute())[0],
        "provider-artifact.json": regular_bytes(args.provider_artifact.absolute())[0],
    }
    archive_raw, _ = regular_bytes(args.native_artifact.absolute())
    provider = provider_context(
        parse_json(provider_raw["provider-run.json"], "Provider run"),
        parse_json(provider_raw["provider-jobs.json"], "Provider jobs"),
        parse_json(provider_raw["provider-artifact.json"], "Provider artifact"),
        execution, archive_raw)
    inventory_raw, _ = regular_bytes(args.inventory.absolute())
    inventory = load_inventory(inventory_raw)
    bind_sources(root, controls, execution)
    history = preserve_preimages(root)
    math = bind_repository(root, inventory)
    consumer = import_consumer(root)
    artifact = Artifact(archive_raw)
    try:
        native = native_artifact_context(artifact, execution, provider, inventory, consumer)
        binding_raw, manifest_raw, receipt_raw = assembled_records(
            inventory, math, execution, args.execution_profile_sha256, provider_raw,
            provider, artifact, native, archive_raw)
    finally:
        artifact.close()
    members = {"active_ci_report.json": native["raw_report"],
               "lean_ci_verification.json": receipt_raw,
               "lean_input_manifest.json": manifest_raw}
    with tempfile.TemporaryDirectory(prefix=".p196-native-binding-", dir=parent) as temporary:
        stage = Path(temporary) / "packet"
        stage.mkdir(mode=0o700)
        index = {}
        for name, raw in members.items():
            index["docs/audit/" + name] = put(stage, "docs/audit/" + name, raw)
        index["binding.json"] = put(stage, "binding.json", binding_raw)
        archive_path = stage / "fresh-native-evidence.tar.gz"
        three_member_archive(archive_path, members)
        summary = consumer.validate_composition(root, baseline=archive_path,
                                                extension=[], include_inputs=True)
        equal(summary["status"], "passed", "Unchanged full-evidence consumer status")
        equal(summary["mode"], "full-evidence", "Unchanged full-evidence consumer mode")
        equal(summary["input_git_blob_sha1"], math, "Unchanged full-evidence input map")
        summary_path = "docs/audit/current_composition_validation.json"
        index[summary_path] = put(stage, summary_path, json_bytes(summary))
        archive_bytes, _ = regular_bytes(archive_path)
        index[archive_path.name] = {"bytes": len(archive_bytes), "sha256": sha256(archive_bytes)}
        preserved = {
            "execution-profile.json": profile_raw, "native-input-inventory.json": inventory_raw,
            "native-artifact.zip": archive_raw, **provider_raw,
        }
        for name, raw in preserved.items():
            index["provenance/" + name] = put(stage, "provenance/" + name, raw)
        for name, raw in history.items():
            path = "history/original517/" + name
            index[path] = put(stage, path, raw)
        # Recheck the current source universe, metadata preimages, and reader/control
        # identities immediately before publishing this isolated staging directory.
        equal(bind_repository(root, inventory), math, "Final repository input readback")
        bind_sources(root, controls, execution)
        equal(preserve_preimages(root), history, "Final historical preimage readback")
        for path, identity in index.items():
            raw, _ = regular_bytes(stage / path)
            equal(sha256(raw), identity["sha256"], "Staged output readback: " + path)
            equal(len(raw), identity["bytes"], "Staged output bytes: " + path)
        put(stage, "OUTPUT_INDEX.json", json_bytes({
            "schema": "p196.fresh-native-binding-output.v1",
            "status": "STAGED_FOR_REVIEW_NOT_INSTALLED", "files": index,
            "candidate_commit": PIN["candidate_commit"], "candidate_tree": PIN["candidate_tree"],
            "execution_profile_sha256": args.execution_profile_sha256,
            "run_id": execution["run_id"], "run_attempt": execution["run_attempt"],
            "native_execution_by_this_process": False,
            "organization_acceptance": "Not claimed; separate final gates remain mandatory.",
            "source_or_ref_mutation_by_this_process": False,
        }))
        need(not output.exists() and not output.is_symlink(), "Output appeared during validation")
        publish_no_replace(stage, output)
    return output


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("root", "control-repo", "inventory", "execution-profile", "provider-run",
                 "provider-jobs", "provider-artifact", "native-artifact", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--execution-profile-sha256", required=True,
                        help="Approved digest obtained independently from the profile; not a trust bootstrap")
    args = parser.parse_args(argv)
    try:
        output = assemble(args)
    except (BindingError, OSError, KeyError, TypeError, ValueError, subprocess.SubprocessError,
            zipfile.BadZipFile, tarfile.TarError) as error:
        print("Fresh native binding refused: " + str(error), file=sys.stderr)
        return 1
    print(json.dumps({"status": "STAGED_FOR_REVIEW_NOT_INSTALLED", "output": str(output)}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
