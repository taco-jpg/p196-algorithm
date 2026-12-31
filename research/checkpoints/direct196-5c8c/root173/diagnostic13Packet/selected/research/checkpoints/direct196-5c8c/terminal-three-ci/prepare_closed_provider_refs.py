#!/usr/bin/env python3
"""Prepare only the exact reviewed closed-provider commit trees, never payloads."""
import argparse
import copy
import importlib
import json
from pathlib import Path
import re
import stat
import sys
import unittest
from native_common import require, unique_json, identity, atomic_json, VerificationError

DATA_NAME = "closed_provider_metadata.json"
DATA_PIN = {"bytes":117155,"sha256":"c1fece61d2f250b2c2f4e2e961bf8d0283fad5f28c8d90468ed25c57467cfdb3","git_blob":"44d456281f8ca2429c27eb4688f12b48bc62b873"}
SCHEMA = "p196.terminal.exact-closed-provider-metadata.v1"
MAX_DATA_BYTES = 1 << 20
MAX_COMMITS = 55
MAX_REFS = 256
COUNTS = {"manifests": 21, "unique_explicit_references": 256, "commits": 55}

def safe_path(value):
    require(isinstance(value, str) and value.startswith("research/checkpoints/")
            and not re.search(r"[:\\\x00-\x1f\x7f]", value)
            and all(x and x not in (".", "..") and x.lower() != ".git"
                    for x in value.split("/")), "Unsafe exact metadata path")
    return value

def normalized(row):
    return {key: row.get(key, "100644") if key == "mode" else row[key]
            for key in ("commit", "path", "mode", "bytes", "sha256", "git_blob_sha1")}

def validate_data(value):
    require(value["schema"] == SCHEMA and value["counts"] == COUNTS,
            "Fixed metadata schema/counts differ")
    require(len(value["manifest_bindings"]) == COUNTS["manifests"],
            "Exact original manifest set differs")
    entries, commits = value["entries"], value["commits"]
    require(isinstance(entries, list) and len(entries) == MAX_REFS,
            "Exact reference count differs")
    seen = set()
    for row in entries:
        require(set(row) == {"commit", "path", "mode", "bytes", "sha256", "git_blob_sha1"},
                "Unexpected exact reference fields")
        safe_path(row["path"])
        require(re.fullmatch(r"[0-9a-f]{40}", row["commit"]) is not None
                and row["mode"] == "100644" and type(row["bytes"]) is int
                and 0 < row["bytes"] <= 64 * 1024**2
                and re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is not None
                and re.fullmatch(r"[0-9a-f]{40}", row["git_blob_sha1"]) is not None,
                "Malformed exact metadata identity")
        key = (row["commit"], row["path"])
        require(key not in seen, "Duplicate exact metadata path")
        seen.add(key)
    require(entries == sorted(entries, key=lambda row: (row["commit"], row["path"])),
            "Exact reference order differs")
    require(isinstance(commits, list) and len(commits) == MAX_COMMITS
            and commits == sorted({row["commit"] for row in entries}),
            "Fixed commit set differs")
    return value

def read_data():
    path = Path(__file__).resolve().with_name(DATA_NAME)
    require(path.resolve() == path and not path.is_symlink(), "Aliased metadata inventory")
    info = path.stat()
    require(stat.S_ISREG(info.st_mode) and not info.st_mode & 0o111
            and info.st_size == DATA_PIN["bytes"] <= MAX_DATA_BYTES,
            "Metadata inventory mode/length differs")
    with path.open("rb") as stream:
        raw = stream.read(DATA_PIN["bytes"] + 1)
    require(identity(raw) == DATA_PIN, "Exact metadata inventory bytes differ")
    return validate_data(unique_json(raw))

def selected_declarations(root, data, closed, original):
    require({name: binding["pin"] for name, binding in closed.BINDINGS.items()}
            == data["manifest_bindings"], "Selected original manifest bindings differ")
    selected = {}
    for name, binding in closed.BINDINGS.items():
        raw = closed.read_fixed(root, name, binding["pin"])
        value = closed.parse(raw)
        closed.validate_graph(value, binding)
        for row in original.declarations(value):
            exact = normalized(row)
            key = (exact["commit"], exact["path"])
            require(key not in selected or selected[key] == exact,
                    "Conflicting original path identities")
            selected[key] = exact
    rows = sorted(selected.values(), key=lambda row: (row["commit"], row["path"]))
    require(rows == data["entries"], "Whole original declaration inventory differs")
    return rows

def prepare_exact(root, data, existing, original_git, save):
    commits = data["commits"]
    missing = [commit for commit in commits
               if not existing.check_object(root, commit + "^{commit}")]
    result = {"status": "RUNNING", "exact_commit_count": len(commits),
              "missing_commits_before": missing, "fetch_attempts": 0,
              "requested_filter": "blob:none", "requested_depth": 1,
              "explicit_reference_count": len(data["entries"]),
              "payload_bytes_rehashed": False, "native_actions": 0,
              "remote_ref_mutations": 0, "proof_acceptance_credit": 0}
    save(result)
    if missing:
        result["fetch_attempts"] = 1
        save(result)
        # Same unchanged approved-origin fetch API as the mandatory evidence step.
        # Exact commit IDs only: no tag/refspec, force, history expansion or push.
        existing.fetch(root, "--depth=1", "--filter=blob:none", "origin", *missing)
    for commit in commits:
        require(existing.check_object(root, commit + "^{commit}"),
                "Exact historical commit metadata remains unavailable")
    for row in data["entries"]:
        require(original_git.lookup(root, row["commit"], row["path"])
                == ("100644", row["git_blob_sha1"]), "Historical path/mode/blob differs")
    result["status"] = "PASS_EXACT_HISTORICAL_TREE_METADATA_ONLY"
    result["verified_reference_count"] = len(data["entries"])
    save(result)
    return result

def run(root, out):
    from guard import load_activation, read_exact_tree_file
    root, out = Path(root).resolve(), Path(out).resolve()
    require(not out.exists(), "Exact metadata preparation evidence already exists")
    out.mkdir(parents=True)
    result = {"status": "STARTING", "native_actions": 0, "remote_ref_mutations": 0}
    def save(value):
        snapshot = dict(value)
        result.clear()
        result.update(snapshot)
        atomic_json(out / "RESULT.json", result)
    atomic_json(out / "RESULT.json", result)
    try:
        cached = out.parent / "control" / "ACTIVATION.detached.json"
        require(cached.is_file() and not cached.is_symlink()
                and cached.resolve() == cached, "Original checked activation is unavailable")
        require(cached.stat().st_size <= 512 * 1024, "Cached activation exceeds bound")
        control = out / "control"
        control.mkdir()
        (control / "ACTIVATION.detached.json").write_bytes(cached.read_bytes())
        load_activation(root, control)
        data = read_data()
        for name, pin in data["unchanged_apis"].items():
            read_exact_tree_file(root, name, pin)
        read_exact_tree_file(root, data["selected_inspector"]["path"],
                             {key: data["selected_inspector"][key]
                              for key in ("mode", "bytes", "sha256", "git_blob")})
        sys.path.insert(0, str(root / "tools"))
        closed = importlib.import_module("audit_closed_provider_archives")
        original = importlib.import_module("audit_root797_original254")
        existing = importlib.import_module("prepare_git_evidence_refs")
        original_git = importlib.import_module("git_evidence_reuse")
        selected_declarations(root, data, closed, original)
        result = prepare_exact(root, data, existing, original_git, save)
        print("CLOSED_PROVIDER_METADATA_RESULT " + json.dumps(result, sort_keys=True), flush=True)
        return 0
    except BaseException as error:
        failed = {**result, "status": "FAILED_METADATA_PREPARATION",
                  "failure_type": type(error).__name__, "failure": str(error),
                  "native_actions": 0, "remote_ref_mutations": 0}
        atomic_json(out / "RESULT.json", failed)
        print("CLOSED_PROVIDER_METADATA_RESULT " + json.dumps(failed, sort_keys=True), flush=True)
        return 1

class MetadataPreparationTests(unittest.TestCase):
    def setUp(self):
        self.data = copy.deepcopy(read_data())

    def test_complete_fixed_inventory(self):
        self.assertEqual(len(validate_data(self.data)["entries"]), 256)
        self.assertEqual(len(self.data["commits"]), 55)

    def test_extra_commit_is_rejected(self):
        self.data["commits"].append("f" * 40)
        with self.assertRaises(VerificationError):
            validate_data(self.data)

    def test_traversal_path_is_rejected(self):
        self.data["entries"][0]["path"] = "research/checkpoints/../escape"
        with self.assertRaises(VerificationError):
            validate_data(self.data)

    def test_changed_mode_is_rejected(self):
        self.data["entries"][0]["mode"] = "100755"
        with self.assertRaises(VerificationError):
            validate_data(self.data)

    def test_duplicate_reference_is_rejected(self):
        self.data["entries"][1] = copy.deepcopy(self.data["entries"][0])
        with self.assertRaises(VerificationError):
            validate_data(self.data)

    def test_existing_metadata_uses_no_fetch(self):
        class Existing:
            @staticmethod
            def check_object(root, expression):
                return True
            @staticmethod
            def fetch(*args):
                raise AssertionError("unexpected fetch")
        class Git:
            @staticmethod
            def lookup(root, commit, path):
                return "100644", next(row["git_blob_sha1"] for row in self.data["entries"]
                                     if row["commit"] == commit and row["path"] == path)
        result = prepare_exact(None, self.data, Existing, Git, lambda value: None)
        self.assertEqual(result["fetch_attempts"], 0)
        self.assertEqual(result["verified_reference_count"], 256)
        self.assertFalse(result["payload_bytes_rehashed"])

    def test_missing_metadata_is_one_exact_bounded_fetch(self):
        missing = self.data["commits"][:2]
        present = set(self.data["commits"]) - set(missing)
        calls = []
        class Existing:
            @staticmethod
            def check_object(root, expression):
                return expression.removesuffix("^{commit}") in present
            @staticmethod
            def fetch(root, *args):
                calls.append(args)
                present.update(missing)
        class Git:
            @staticmethod
            def lookup(root, commit, path):
                return "100644", next(row["git_blob_sha1"] for row in self.data["entries"]
                                     if row["commit"] == commit and row["path"] == path)
        result = prepare_exact(None, self.data, Existing, Git, lambda value: None)
        self.assertEqual(calls, [("--depth=1", "--filter=blob:none", "origin", *missing)])
        self.assertEqual(result["fetch_attempts"], 1)

    def test_wrong_historical_tree_identity_fails(self):
        class Existing:
            @staticmethod
            def check_object(root, expression):
                return True
        class Git:
            @staticmethod
            def lookup(root, commit, path):
                return "100755", "0" * 40
        with self.assertRaises(VerificationError):
            prepare_exact(None, self.data, Existing, Git, lambda value: None)

    def test_failed_fetch_is_not_retried(self):
        calls = []
        class Existing:
            @staticmethod
            def check_object(root, expression):
                return False
            @staticmethod
            def fetch(root, *args):
                calls.append(args)
                raise RuntimeError("synthetic fetch failure")
        with self.assertRaisesRegex(RuntimeError, "synthetic fetch failure"):
            prepare_exact(None, self.data, Existing, None, lambda value: None)
        self.assertEqual(len(calls), 1)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--checkout")
    parser.add_argument("--evidence")
    args = parser.parse_args()
    if args.self_test:
        require(args.checkout is None and args.evidence is None, "Synthetic test scope differs")
        result = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(MetadataPreparationTests))
        return 0 if result.wasSuccessful() else 1
    require(args.checkout is not None and args.evidence is not None,
            "Exact checkout and evidence paths are required")
    return run(args.checkout, args.evidence)

if __name__ == "__main__":
    raise SystemExit(main())
