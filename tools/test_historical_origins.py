"""Real Git/file fixtures for exact many-origin history and reference contexts.

Fixture commits are local test data. No research payload is executed and no
historical result is promoted to current mathematical or native acceptance.
"""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile
import unittest
from unittest import mock

import check_references
from checkpoint_history import (
    post_baseline_origins, selected_manifests, selected_manifest_origins,
    required_commits,
)
from checkpoint_migration import (
    _post_baseline_contexts, _post_context_entries,
    _release_post_context_entries, _build_post_baseline_view,
)
from historical_origins import (
    HistoricalOrigins, HistoricalGit, derive_historical_origins,
    frozen_historical_origin_sets, measure_current, verify_source_tuples,
    local_git, local_git_environment, original_git_context,
)
from physical_migration import PhysicalMigration, git_blob


class HistoricalOriginTests(unittest.TestCase):
    page = "research/dynamics/origin-fixture/report.md"
    first = "research/dynamics/origin-fixture/evidence/first.txt"
    second = "research/dynamics/origin-fixture/evidence/second.txt"
    packet = "research/dynamics/origin-fixture/records/packet.json"
    document_path = "docs/history/physical_migration.json"

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.git("init", "-q")
        self.git("config", "core.autocrlf", "false")
        self.git("config", "core.filemode", "true")
        self.put("README.md", b"# Base\n")
        self.base = self.commit("base")
        page = b"# Scope\n[Witness](witness.txt#L1)\n[Self](#scope)\n"
        packet = b'{"schema_version":1,"files":[]}\n'
        self.put("old/page.md", page)
        self.put("old/witness.txt", b"first exact witness\n")
        self.put("old/source_manifest.json", packet)
        self.one = self.commit("first original context")
        self.put("old/witness.txt", b"second exact witness\n", "100755")
        self.put("other/page.md", page)
        self.put("other/witness.txt", b"second exact witness\n", "100755")
        self.put("other/manifest.json", packet)
        self.two = self.commit("second original context")
        shutil.rmtree(self.root / "old")
        shutil.rmtree(self.root / "other")
        self.put(self.page, page)
        self.put(self.first, b"first exact witness\n")
        self.put(self.second, b"second exact witness\n", "100755")
        self.put(self.packet, packet)
        self.requests = [
            self.request(self.page, [(self.one, "old/page.md"),
                                     (self.two, "old/page.md"),
                                     (self.two, "other/page.md")]),
            self.request(self.first, [(self.one, "old/witness.txt")]),
            self.request(self.second, [(self.two, "old/witness.txt"),
                                       (self.two, "other/witness.txt")]),
            self.request(self.packet, [(self.one, "old/source_manifest.json"),
                                       (self.two, "other/manifest.json")]),
        ]
        self.document = {
            "schema_version": 1, "base_commit": self.base, "moves": [], "edits": [],
            "new_files": [{"path": row["path"], "blob": row["blob"], "mode": row["mode"],
                           "reason": "Exact immutable fixture payload."}
                          for row in self.requests],
        }
        self.rows = derive_historical_origins(self.root, self.requests,
                                             migration=self.document)
        self.document["historical_origins"] = self.rows
        self.install()

    def git(self, *arguments):
        return subprocess.check_output(
            ["git", *arguments], cwd=self.root, stderr=subprocess.PIPE)

    def put(self, name, raw, mode="100644"):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        path.chmod(0o755 if mode == "100755" else 0o644)
        return path

    def commit(self, message):
        self.git("add", "-A")
        self.git("-c", "user.name=Historical origin fixture",
                 "-c", "user.email=fixture@example.invalid", "commit", "-qm", message)
        return self.git("rev-parse", "HEAD").decode("ascii").strip()

    def request(self, name, origins):
        actual = measure_current(self.root, name)
        return {
            "path": name, "blob": actual["git_blob_sha1"], "mode": actual["mode"],
            "bytes": actual["bytes"], "reference_policy": "historical",
            "immutable_evidence": True,
            "origins": [{"source_commit": commit, "source_path": source,
                         "source_blob": actual["git_blob_sha1"],
                         "source_mode": actual["mode"], "bytes": actual["bytes"],
                         "reference_policy": "historical"} for commit, source in origins],
        }

    def install(self):
        self.put(self.document_path, (json.dumps(self.document) + "\n").encode())
        self.git("add", "-A")

    def row(self, name):
        return next(row for row in self.rows if row["path"] == name)

    def current(self):
        return {row["path"]: measure_current(self.root, row["path"]) for row in self.rows}

    def test_derivation_measures_every_digest_and_preserves_requests(self):
        before = deepcopy(self.requests)
        rows = derive_historical_origins(
            self.root, {"schema": "p196.historical-origin-requests.v1",
                        "historical_origin_requests": self.requests},
            current=self.current(), migration=self.document)
        self.assertEqual(self.requests, before)
        self.assertEqual(rows, self.rows)
        for row in rows:
            self.assertEqual(row["sha256"], hashlib.sha256((self.root / row["path"]).read_bytes()).hexdigest())
            self.assertTrue(all(origin["sha256"] == row["sha256"] for origin in row["origins"]))
        self.assertEqual(sum(len(row["origins"]) for row in rows), 8)
        self.assertEqual(PhysicalMigration(self.root, self.document).validate(), [])

    def test_qualified_same_path_versions_resolve_to_distinct_canonical_payloads(self):
        migration = PhysicalMigration(self.root, self.document)
        self.assertEqual(migration.resolve_historical("old/witness.txt", source_commit=self.one), self.first)
        self.assertEqual(migration.resolve_historical("old/witness.txt", source_commit=self.two), self.second)
        self.assertEqual(migration.resolve("old/witness.txt"), "old/witness.txt")
        self.assertEqual(migration.path_aliases(), {})
        self.assertEqual(migration.original_path(self.page), self.page)

    def test_unqualified_and_partially_qualified_ambiguity_is_refused(self):
        index = HistoricalOrigins(self.document)
        for kwargs in ({}, {"source_commit": self.one}, {"source_commit": self.two},
                       {"source_path": "old/page.md"}, {"source_path": "other/page.md"}):
            with self.subTest(kwargs=kwargs), self.assertRaisesRegex(ValueError, "ambiguous"):
                index.origin(self.page, **kwargs)
        self.assertEqual(index.origin(self.page, source_commit=self.two,
                                      source_path="other/page.md")["source_blob"],
                         self.row(self.page)["blob"])
        self.assertIsNone(index.resolve("old/missing.txt", source_commit=self.one))

    def test_returned_rows_and_origins_are_independent_copies(self):
        index = HistoricalOrigins(self.document)
        rows, sets = index.rows(), index.sets()
        rows[0]["origins"][0]["source_path"] = "changed"
        sets[self.page][0]["source_path"] = "changed"
        self.assertEqual(index.rows(), self.rows)
        self.assertEqual(self.document["historical_origins"], self.rows)

    def test_legacy_singular_origin_is_unioned_without_rewriting_old_fields(self):
        document = deepcopy(self.document)
        row = next(entry for entry in document["new_files"] if entry["path"] == self.page)
        first = self.row(self.page)["origins"][0]
        row.update(bytes=self.row(self.page)["bytes"], sha256=self.row(self.page)["sha256"],
                   reference_policy="historical", immutable_evidence=True,
                   post_baseline_origin={key: first[key] for key in (
                       "source_commit", "source_path", "source_blob", "source_mode", "reference_policy")})
        operative = next(entry for entry in document["historical_origins"] if entry["path"] == self.page)
        operative["origins"] = [origin for origin in operative["origins"] if origin != first]
        before = deepcopy(document)
        combined = HistoricalOrigins(document)
        self.assertEqual(combined.rows(), self.rows)
        self.assertEqual(document, before)
        old = post_baseline_origins(document, frozen_only=True)
        self.assertEqual(set(old), {self.page})
        self.assertEqual(old[self.page], row["post_baseline_origin"])

    def test_legacy_source_or_current_tuple_conflict_is_refused(self):
        document = deepcopy(self.document)
        row = next(entry for entry in document["new_files"] if entry["path"] == self.page)
        first = self.row(self.page)["origins"][0]
        row.update(bytes=self.row(self.page)["bytes"], sha256="f" * 64,
                   reference_policy="historical", immutable_evidence=True,
                   post_baseline_origin={key: first[key] for key in (
                       "source_commit", "source_path", "source_blob", "source_mode", "reference_policy")})
        with self.assertRaises(ValueError):
            HistoricalOrigins(document)

    def test_one_qualified_source_cannot_name_two_canonical_destinations(self):
        document = deepcopy(self.document)
        duplicate = deepcopy(self.row(self.page))
        duplicate["path"] = "research/dynamics/duplicate.md"
        document["historical_origins"].append(duplicate)
        with self.assertRaisesRegex(ValueError, "multiple canonical"):
            HistoricalOrigins(document)

    def test_duplicate_canonical_and_duplicate_origin_rows_are_refused(self):
        for kind in ("canonical", "origin"):
            document = deepcopy(self.document)
            if kind == "canonical":
                document["historical_origins"].append(deepcopy(document["historical_origins"][0]))
            else:
                document["historical_origins"][0]["origins"].append(
                    deepcopy(document["historical_origins"][0]["origins"][0]))
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                HistoricalOrigins(document)

    def test_request_digest_cannot_be_injected_or_guessed(self):
        for value in (None, "0" * 64, self.row(self.page)["sha256"]):
            requests = deepcopy(self.requests)
            requests[0]["sha256"] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                derive_historical_origins(self.root, requests)

    def test_operative_digest_missing_null_or_nonhex_is_refused(self):
        for value in (None, "", "z" * 64, ["0" * 64]):
            document = deepcopy(self.document)
            document["historical_origins"][0]["sha256"] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                HistoricalOrigins(document)
        document = deepcopy(self.document)
        del document["historical_origins"][0]["sha256"]
        with self.assertRaises(ValueError):
            HistoricalOrigins(document)

    def test_exact_scalar_types_and_ordinary_modes_are_required(self):
        changes = [("bytes", True), ("bytes", -1), ("bytes", "1"),
                   ("mode", "120000"), ("mode", ["100644"]),
                   ("blob", ["0" * 40]), ("immutable_evidence", 1)]
        for key, value in changes:
            document = deepcopy(self.document)
            document["historical_origins"][0][key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                HistoricalOrigins(document)

    def test_unsafe_paths_and_noncommit_selectors_are_refused(self):
        for value in ("../escape", "/absolute", "a//b", "a/./b", ".git/config", "a\\b"):
            document = deepcopy(self.document)
            document["historical_origins"][0]["path"] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                HistoricalOrigins(document)
        index = HistoricalOrigins(self.document)
        for value in ("HEAD", self.one + "^{tree}", [self.one]):
            with self.subTest(value=value), self.assertRaises(ValueError):
                index.resolve("old/page.md", source_commit=value)

    def test_extra_fields_or_nonhistorical_policy_are_refused(self):
        for mutate in (
                lambda row: row.update(authority="accepted"),
                lambda row: row.update(reference_policy="live"),
                lambda row: row["origins"][0].update(extra=True),
                lambda row: row["origins"][0].update(reference_policy="live")):
            document = deepcopy(self.document)
            mutate(document["historical_origins"][0])
            with self.assertRaises(ValueError):
                HistoricalOrigins(document)

    def test_wrong_requested_blob_size_or_mode_is_refused(self):
        for key, value in (("blob", "0" * 40), ("bytes", 0), ("mode", "100755")):
            requests = deepcopy(self.requests)
            row = requests[0]
            row[key] = value
            origin_key = {"blob": "source_blob", "bytes": "bytes", "mode": "source_mode"}[key]
            for origin in row["origins"]:
                origin[origin_key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                derive_historical_origins(self.root, requests)

    def test_current_executable_mode_is_bound_and_changes_are_rejected(self):
        self.assertEqual(self.row(self.second)["mode"], "100755")
        (self.root / self.second).chmod(0o644)
        with self.assertRaises(ValueError):
            derive_historical_origins(self.root, self.requests)
        self.assertTrue(PhysicalMigration(self.root, self.document).validate())

    def test_changed_current_bytes_are_rejected_before_origin_acceptance(self):
        (self.root / self.page).write_bytes(b"new stronger claim\n")
        with self.assertRaises(ValueError):
            frozen_historical_origin_sets(self.root, self.document)
        with self.assertRaisesRegex(ValueError, "Invalid physical migration"):
            check_references.check(self.root)

    def test_symlink_leaf_and_symlink_parent_are_not_ordinary_payloads(self):
        page = self.root / self.page
        original = page.read_bytes()
        page.unlink()
        other = self.put("copy.md", original)
        page.symlink_to(other)
        with self.assertRaises(ValueError):
            derive_historical_origins(self.root, self.requests)
        page.unlink()
        page.write_bytes(original)
        parent = page.parent
        renamed = parent.with_name("moved-fixture")
        parent.rename(renamed)
        parent.symlink_to(renamed, target_is_directory=True)
        with self.assertRaises(ValueError):
            derive_historical_origins(self.root, self.requests)

    def test_available_commit_with_missing_source_path_is_refused(self):
        requests = deepcopy(self.requests)
        requests[0]["origins"][0]["source_commit"] = self.base
        with self.assertRaises(ValueError):
            derive_historical_origins(self.root, requests)

    def test_source_identity_must_be_an_existing_commit_not_blob_or_tree(self):
        for value in ("f" * 40, self.row(self.page)["blob"],
                      self.git("rev-parse", self.one + "^{tree}").decode().strip()):
            requests = deepcopy(self.requests)
            requests[0]["origins"][0]["source_commit"] = value
            with self.subTest(value=value), self.assertRaises((ValueError, subprocess.SubprocessError)):
                derive_historical_origins(self.root, requests)

    def test_source_mode_is_verified_even_when_requested_current_mode_matches(self):
        requests = deepcopy(self.requests)
        first = next(row for row in requests if row["path"] == self.first)
        (self.root / self.first).chmod(0o755)
        first["mode"] = "100755"
        for origin in first["origins"]:
            origin["source_mode"] = "100755"
        with self.assertRaisesRegex(ValueError, "source tuple mismatch"):
            derive_historical_origins(self.root, requests)

    def test_optional_inventory_is_an_additional_exact_constraint(self):
        current = self.current()
        current[self.page]["sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            derive_historical_origins(self.root, self.requests, current=current)
        current = self.current()
        current[self.page]["bytes"] = str(current[self.page]["bytes"])
        with self.assertRaises(ValueError):
            derive_historical_origins(self.root, self.requests, current=current)

    def test_derivation_detects_change_after_original_source_checks(self):
        def changed(root, rows):
            verify_source_tuples(root, rows)
            (root / self.page).write_bytes(b"changed during derivation\n")
        with mock.patch("historical_origins.verify_source_tuples", side_effect=changed):
            with self.assertRaisesRegex(ValueError, "changed during origin derivation"):
                derive_historical_origins(self.root, self.requests)

    def test_local_git_reader_preserves_versions_and_rejects_unselected_commits(self):
        self.git("replace", self.one, self.two)
        self.assertEqual(self.git("show", self.one + ":old/witness.txt"), b"second exact witness\n")
        verify_source_tuples(self.root, self.rows)
        reader = HistoricalGit(self.root, HistoricalOrigins(self.document))
        first = reader.entry(self.one, "old/witness.txt")
        second = reader.entry(self.two, "old/witness.txt")
        self.assertEqual(reader.read_blob(first), b"first exact witness\n")
        self.assertEqual(reader.read_blob(second), b"second exact witness\n")
        self.assertEqual(reader.entry(self.two, "old")["kind"], "tree")
        self.assertEqual(reader.entry(self.two, ".")["kind"], "tree")
        self.assertIsNone(reader.entry(self.two, "absent"))
        with self.assertRaises(ValueError):
            reader.entry(self.base, "README.md")
        changed = dict(first, bytes=0)
        with self.assertRaises(ValueError):
            reader.read_blob(changed)

    def test_every_original_manifest_role_survives_one_canonical_filename(self):
        tracked = {row["path"] for row in self.rows}
        self.assertEqual(selected_manifests(self.document, tracked), {})
        rows = selected_manifest_origins(self.document, tracked)
        self.assertEqual({(name, origin["source_commit"], origin["source_path"])
                          for name, origin in rows},
                         {(self.packet, self.one, "old/source_manifest.json"),
                          (self.packet, self.two, "other/manifest.json")})
        with self.assertRaises(ValueError):
            selected_manifest_origins(self.document, tracked - {self.packet})

    def test_original_manifest_views_are_separate_and_trees_release_between_commits(self):
        migration = PhysicalMigration(self.root, self.document)
        current = self.current()
        contexts = _post_baseline_contexts(
            self.root, migration, current, "docs/audit/generated.json")
        self.assertEqual(set(contexts), {self.one, self.two})
        self.assertTrue(all(context["entries"] is None for context in contexts.values()))
        self.assertEqual(contexts[self.one]["manifests"], {"old/source_manifest.json"})
        self.assertEqual(contexts[self.two]["manifests"], {"other/manifest.json"})
        for commit, expected in ((self.one, b"first exact witness\n"),
                                 (self.two, b"second exact witness\n")):
            context = contexts[commit]
            _post_context_entries(context)
            with tempfile.TemporaryDirectory() as directory:
                view = Path(directory)
                with original_git_context():
                    identities = _build_post_baseline_view(
                        self.root, view, context, migration, current, set())
                self.assertEqual((view / "old/witness.txt").read_bytes(), expected)
                self.assertEqual(identities["old/witness.txt"]["git_blob_sha1"], git_blob(expected))
            _release_post_context_entries(context)
            self.assertIsNone(context["entries"])
            self.assertIsNone(context["source"]._baseline)
        self.assertTrue(all(context["entries"] is None for context in contexts.values()))
        with mock.patch.dict(os.environ, {"GIT_DIR": "/unselected-git-dir",
                                         "GIT_NO_LAZY_FETCH": "0",
                                         "GIT_TRACE": "/unselected-trace"}):
            before = dict(os.environ)
            with self.assertRaisesRegex(RuntimeError, "fixture interruption"):
                with original_git_context():
                    self.assertNotIn("GIT_DIR", os.environ)
                    self.assertNotIn("GIT_TRACE", os.environ)
                    self.assertEqual(os.environ["GIT_NO_REPLACE_OBJECTS"], "1")
                    self.assertEqual(os.environ["GIT_NO_LAZY_FETCH"], "1")
                    self.assertEqual(os.environ["GIT_ALLOW_PROTOCOL"], "")
                    raise RuntimeError("fixture interruption")
            self.assertEqual(dict(os.environ), before)

    def test_required_history_enumerates_all_qualified_owner_commits(self):
        self.put("tools/audit_checkpoints.py", (
            "COMPACT21_RECOVERY_SOURCE = '" + self.base + "'\n"
            "HISTORICAL_TRANSPORT_BINDINGS = {}\n"
            "HISTORICAL_CHECKPOINT_DOCUMENTS = {}\n"
            "STRICT_PACKET_SCHEMAS = {'fixture'}\n"
            "GENERATED_MANIFEST = 'docs/audit/generated.json'\n").encode())
        self.git("add", "-A")
        required = required_commits(self.root)
        self.assertTrue({self.base, self.one, self.two}.issubset(required))

    def test_reference_report_keeps_every_commit_and_path_context(self):
        result = check_references.check(self.root)
        rows = [row for row in result["references"] if row["source"] == self.page]
        self.assertEqual(result["errors"], [])
        self.assertEqual(len(rows), 6)
        witnesses = [row for row in rows if row["target"] == "witness.txt#L1"]
        self.assertEqual({(row["historical_origin"]["source_commit"],
                           row["historical_origin"]["source_path"],
                           row["snapshot_path"], row["resolved"]) for row in witnesses},
                         {(self.one, "old/page.md", "old/witness.txt", self.first),
                          (self.two, "old/page.md", "old/witness.txt", self.second),
                          (self.two, "other/page.md", "other/witness.txt", self.second)})
        self.assertTrue(all(row["status"] == "historical-migration-reference" for row in rows))
        self.assertTrue(all("historical provenance only" in row["reference_context_scope"] for row in rows))

    def test_reference_does_not_guess_an_unmapped_identical_content_alias(self):
        self.document["historical_origins"] = [
            row for row in self.document["historical_origins"] if row["path"] != self.first]
        self.install()
        result = check_references.check(self.root)
        errors = [row for row in result["errors"] if row["source"] == self.page]
        self.assertEqual(len(errors), 1)
        self.assertEqual(errors[0]["historical_origin"]["source_commit"], self.one)
        self.assertEqual(errors[0]["status"], "missing-path")
        self.assertTrue((self.root / self.first).is_file())

    def test_reference_cannot_borrow_the_later_current_version_of_an_old_path(self):
        self.document["historical_origins"] = [
            row for row in self.document["historical_origins"] if row["path"] != self.first]
        self.put("old/witness.txt", b"second exact witness\n", "100755")
        self.install()
        result = check_references.check(self.root)
        errors = [row for row in result["errors"] if row["source"] == self.page]
        self.assertEqual(len(errors), 1)
        self.assertEqual(errors[0]["snapshot_commit"], self.one)
        self.assertIn("different original version", errors[0]["detail"])

    def test_live_document_does_not_receive_unqualified_multi_origin_aliases(self):
        self.put("docs/live.md", b"[Old](../old/page.md)\n")
        self.install()
        result = check_references.check(self.root)
        errors = [row for row in result["errors"] if row["source"] == "docs/live.md"]
        self.assertEqual(len(errors), 1)
        self.assertEqual(errors[0]["status"], "missing-path")
        self.assertNotIn("historical_origin", errors[0])

    def test_old_relocation_chain_guard_remains_connected_and_separate(self):
        document = deepcopy(self.document)
        row = next(row for row in document["new_files"] if row["path"] == self.page)
        first = {"old_path": "legacy/a.md", "new_path": "legacy/b.md",
                 "source_commit": self.one, "target_commit": self.two,
                 "mode": row["mode"], "bytes": self.row(self.page)["bytes"],
                 "git_blob": row["blob"]}
        second = {**first, "old_path": "unconnected.md", "new_path": self.page}
        row["path_relocations"] = [first, second]
        with self.assertRaisesRegex(ValueError, "Disconnected"):
            PhysicalMigration(self.root, document)
        row["path_relocations"] = [{**first, "new_path": self.page}]
        migration = PhysicalMigration(self.root, document)
        self.assertEqual(migration.path_aliases(), {"legacy/a.md": self.page})
        self.assertEqual(migration.historical_origin_sets(), HistoricalOrigins(self.document).sets())

    def test_derivation_changes_no_git_ref_index_payload_or_old_manifest_fields(self):
        head = self.git("rev-parse", "HEAD")
        status = self.git("status", "--porcelain=v1", "-z")
        manifest = (self.root / self.document_path).read_bytes()
        old = deepcopy(self.document)
        before = self.current()
        with mock.patch.dict(os.environ, {
                "GIT_DIR": "/unselected-git-dir", "GIT_WORK_TREE": "/unselected-work-tree",
                "GIT_NO_LAZY_FETCH": "0", "GIT_NO_REPLACE_OBJECTS": "",
                "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "core.repositoryFormatVersion",
                "GIT_CONFIG_VALUE_0": "999", "GIT_TRACE": "/unselected-trace"}):
            environment = local_git_environment()
            self.assertNotIn("GIT_DIR", environment)
            self.assertNotIn("GIT_CONFIG_COUNT", environment)
            self.assertNotIn("GIT_TRACE", environment)
            original_run = subprocess.run
            with mock.patch("historical_origins.subprocess.run", wraps=original_run) as calls:
                result = derive_historical_origins(
                    self.root, self.requests, migration=self.document)
            self.assertTrue(calls.call_args_list)
            for call in calls.call_args_list:
                self.assertEqual(call.args[0][:4],
                                 ["git", "--no-replace-objects", "--no-lazy-fetch",
                                  "--no-optional-locks"])
                self.assertEqual(call.kwargs["env"]["GIT_ALLOW_PROTOCOL"], "")
                self.assertNotIn("GIT_DIR", call.kwargs["env"])
        self.assertEqual(result, self.rows)
        self.assertEqual(self.git("rev-parse", "HEAD"), head)
        self.assertEqual(self.git("status", "--porcelain=v1", "-z"), status)
        self.assertEqual((self.root / self.document_path).read_bytes(), manifest)
        self.assertEqual(self.document, old)
        self.assertEqual(self.current(), before)


    def test_self_consistent_unmeasured_digest_is_not_accepted(self):
        document = deepcopy(self.document)
        row = document["historical_origins"][0]
        row["sha256"] = "0" * 64
        for origin in row["origins"]:
            origin["sha256"] = "0" * 64
        index = HistoricalOrigins(document)
        with self.assertRaises(ValueError):
            index.bind_current(self.root)
        self.assertTrue(PhysicalMigration(self.root, document).validate())

    def test_generated_current_manifest_cannot_be_frozen_under_an_alias(self):
        migration = PhysicalMigration(self.root, self.document)
        with self.assertRaisesRegex(ValueError, "Generated inputs"):
            _post_baseline_contexts(self.root, migration, self.current(), self.packet)

    def test_repeated_original_manifest_role_keeps_each_source_commit(self):
        document = deepcopy(self.document)
        row = next(row for row in document["historical_origins"] if row["path"] == self.packet)
        origin = next(origin for origin in row["origins"] if origin["source_commit"] == self.one)
        row["origins"].append({**origin, "source_commit": self.two})
        index = HistoricalOrigins(document)
        verify_source_tuples(self.root, index.rows())
        contexts = _post_baseline_contexts(
            self.root, PhysicalMigration(self.root, document), self.current(),
            "docs/audit/generated.json")
        self.assertEqual(contexts[self.one]["manifests"], {"old/source_manifest.json"})
        self.assertEqual(contexts[self.two]["manifests"],
                         {"old/source_manifest.json", "other/manifest.json"})
        self.assertEqual(len(selected_manifest_origins(document, set(self.current()))), 3)

    def test_zero_byte_failed_evidence_remains_an_exact_ordinary_payload(self):
        self.put("original-empty.log", b"")
        commit = self.commit("zero-byte historical evidence")
        (self.root / "original-empty.log").unlink()
        name = "research/dynamics/origin-fixture/evidence/empty.log"
        self.put(name, b"")
        request = self.request(name, [(commit, "original-empty.log")])
        rows = derive_historical_origins(self.root, [request])
        self.assertEqual(rows[0]["bytes"], 0)
        self.assertEqual(rows[0]["sha256"], hashlib.sha256(b"").hexdigest())
        self.assertEqual(rows[0]["origins"][0]["source_commit"], commit)


if __name__ == "__main__":
    unittest.main()
