"""Reject data loss, undeclared substitutions, and invalid provenance in moves."""
import copy
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import audit_preservation
from physical_migration import (PhysicalMigration, git_blob, load_migration,
                                repository_path, restore_edits)


class MigrationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.git("init", "--quiet")
        self.document = {"schema_version": 1, "base_commit": "0" * 40,
                         "scope": "fixture", "moves": [], "edits": []}

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.root, check=True,
                              capture_output=True).stdout

    def fixture(self, files, executable=()):
        for name, data in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            if name in executable:
                path.chmod(0o755)
        self.git("add", "--all")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit", "--quiet", "-m", "immutable fixture")
        self.document["base_commit"] = self.git("rev-parse", "HEAD").decode().strip()

    def move(self, old, new, after=None, hunks=None):
        source, destination = self.root / old, self.root / new
        before = source.read_bytes()
        mode = "100755" if source.stat().st_mode & 0o100 else "100644"
        destination.parent.mkdir(parents=True, exist_ok=True)
        source.rename(destination)
        after = before if after is None else after
        destination.write_bytes(after)
        row = {"old_path": old, "new_path": new, "old_blob": git_blob(before),
               "new_blob": git_blob(after), "old_mode": mode, "new_mode": mode,
               "reason": "Group the exact result by mathematical subject."}
        self.document["moves"].append(row)
        if before != after:
            edit = {"path": new, "old_blob": git_blob(before), "new_blob": git_blob(after),
                    "reason": "Reviewed exact reference changes."}
            if hunks is not None:
                edit["content_edits"] = hunks
            self.document["edits"].append(edit)
        return row

    def migration(self):
        return PhysicalMigration(self.root, self.document)

    @staticmethod
    def baseline(name, data):
        return {"original_path": name, "git_blob_sha1": git_blob(data), "git_mode": "100644"}

    def preservation(self, baseline, receipt):
        with patch.object(audit_preservation, "ROOT", self.root):
            return audit_preservation.audit(baseline, receipt, self.migration())

    def assert_failure(self, text):
        errors = self.migration().validate()
        self.assertTrue(any(text in e for e in errors), errors)

    def addition(self, name, data=b"new evidence\n", mode="100644"):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        path.chmod(0o755 if mode == "100755" else 0o644)
        row = {"path": name, "blob": git_blob(data), "mode": mode,
               "reason": "Separately declared migration evidence."}
        self.document.setdefault("new_files", []).append(row)
        return row

    def test_declared_addition_requires_exact_current_bytes(self):
        self.fixture({"baseline.md": b"old\n"})
        self.addition("evidence/new.json")
        self.assertEqual(self.migration().validate(), [])
        (self.root / "evidence/new.json").write_bytes(b"altered\n")
        self.assert_failure("new-file bytes differ")

    def test_declared_addition_must_exist(self):
        self.fixture({"baseline.md": b"old\n"})
        self.addition("evidence/new.json")
        (self.root / "evidence/new.json").unlink()
        self.assert_failure("destination is missing")

    def test_declared_addition_requires_its_exact_mode(self):
        self.fixture({"baseline.md": b"old\n"})
        self.addition("check.py", mode="100755")
        (self.root / "check.py").chmod(0o644)
        self.assert_failure("new-file mode differs")

    def test_addition_cannot_relabel_a_baseline_or_move_destination(self):
        self.fixture({"old.md": b"old\n"})
        self.move("old.md", "subject/result.md")
        self.addition("subject/result.md", b"old\n")
        self.assert_failure("collides with a baseline or migrated source")
        self.document["new_files"] = []
        self.addition("old.md", b"old\n")
        self.assert_failure("collides with a baseline or migrated source")

    def test_duplicate_or_malformed_addition_declarations_fail(self):
        self.fixture({"baseline.md": b"old\n"})
        row = self.addition("new.md")
        self.document["new_files"].append(dict(row))
        with self.assertRaisesRegex(ValueError, "Duplicate declared new file"):
            self.migration()
        self.document["new_files"] = [dict(row, blob="not-a-blob")]
        with self.assertRaisesRegex(ValueError, "new-file blob"):
            self.migration()
        self.document["new_files"] = {"new.md": row}
        with self.assertRaisesRegex(ValueError, "must be a list"):
            self.migration()

    def test_declared_addition_cannot_traverse_a_symlink(self):
        self.fixture({"baseline.md": b"old\n"})
        self.addition("actual/new.md")
        (self.root / "alias").symlink_to(self.root / "actual", target_is_directory=True)
        self.document["new_files"][0]["path"] = "alias/new.md"
        self.assert_failure("symbolic link")

    def test_exact_move_resolves_to_a_real_preserved_file(self):
        body = b"Conditional result; original hypothesis remains open.\n"
        self.fixture({"results/Agent7.md": body})
        self.move("results/Agent7.md", "results/caps/FiniteReturn.md")
        migration = self.migration()
        self.assertEqual(migration.validate(), [])
        self.assertEqual(migration.resolve("results/Agent7.md"), "results/caps/FiniteReturn.md")
        self.assertEqual(migration.original_path("results/caps/FiniteReturn.md"), "results/Agent7.md")
        self.assertEqual(migration.read_before("results/Agent7.md"), body)
        entry = migration.baseline_entries()["results/Agent7.md"]
        self.assertEqual(entry, {"git_blob_sha1": git_blob(body), "git_mode": "100644", "kind": "blob"})

    def test_exact_executable_move_keeps_mode(self):
        self.fixture({"run.sh": b"#!/bin/sh\nexit 0\n"}, executable=("run.sh",))
        self.move("run.sh", "calculation/caps/run.sh")
        self.assertEqual(self.migration().validate(), [])

    def test_missing_destination_is_not_supplied_by_a_map(self):
        self.fixture({"old.txt": b"research\n"})
        self.move("old.txt", "subject/new.txt")
        (self.root / "subject/new.txt").unlink()
        self.assert_failure("missing")

    def test_changed_target_does_not_pass_a_move_hash(self):
        self.fixture({"old.txt": b"research\n"})
        self.move("old.txt", "subject/new.txt")
        (self.root / "subject/new.txt").write_bytes(b"different\n")
        self.assert_failure("reviewed new blob")

    def test_old_copy_remaining_fails_physical_migration(self):
        self.fixture({"old.txt": b"research\n"})
        self.move("old.txt", "subject/new.txt")
        (self.root / "old.txt").write_bytes(b"research\n")
        self.assert_failure("remains at its old path")

    def test_old_blob_must_belong_to_named_base_tree_path(self):
        self.fixture({"old.txt": b"original\n", "other.txt": b"different\n"})
        row = self.move("old.txt", "subject/new.txt", after=b"different\n")
        row["old_blob"] = row["new_blob"]
        self.document["edits"] = []
        self.assert_failure("baseline Git tree")

    def test_unavailable_baseline_is_not_accepted(self):
        self.fixture({"old.txt": b"original\n"})
        self.move("old.txt", "subject/new.txt")
        self.document["base_commit"] = "f" * 40
        self.assert_failure("baseline Git tree is unavailable")

    def test_modes_are_bound_to_both_original_tree_and_current_file(self):
        self.fixture({"old.txt": b"original\n"})
        row = self.move("old.txt", "subject/new.txt")
        row["old_mode"] = "100755"
        self.assert_failure("old mode")
        row["old_mode"] = "100644"
        os.chmod(self.root / "subject/new.txt", 0o755)
        self.assert_failure("unrecorded file mode")
        row["new_mode"] = "100755"
        self.assert_failure("may not change executable modes")

    def test_symlink_is_not_preserved_research(self):
        self.fixture({"old.txt": b"original\n", "payload.txt": b"original\n"})
        self.move("old.txt", "subject/new.txt")
        (self.root / "subject/new.txt").unlink()
        (self.root / "subject/new.txt").symlink_to(self.root / "payload.txt")
        self.assert_failure("symbolic link")

    def test_symlinked_parent_is_rejected_even_inside_the_repository(self):
        self.fixture({"old.txt": b"original\n"})
        self.move("old.txt", "subject/new.txt")
        (self.root / "subject").rename(self.root / "actual")
        (self.root / "subject").symlink_to(self.root / "actual", target_is_directory=True)
        self.assert_failure("symbolic link")

    def test_many_to_one_map_and_duplicate_sources_are_rejected(self):
        self.fixture({"first.txt": b"first\n", "second.txt": b"second\n"})
        self.move("first.txt", "subject/new.txt")
        row = copy.deepcopy(self.document["moves"][0])
        row.update(old_path="second.txt", old_blob=git_blob(b"second\n"))
        self.document["moves"].append(row)
        with self.assertRaisesRegex(ValueError, "share a destination"):
            self.migration()
        self.document["moves"][1] = copy.deepcopy(self.document["moves"][0])
        with self.assertRaisesRegex(ValueError, "Duplicate migration source"):
            self.migration()

    def test_collision_with_unchanged_baseline_path_fails_even_for_identical_bytes(self):
        self.fixture({"old.txt": b"same\n", "subject/new.txt": b"same\n"})
        self.move("old.txt", "subject/new.txt")
        self.assert_failure("Multiple baseline files")

    def test_unlisted_baseline_deletion_is_rejected(self):
        self.fixture({"omitted.txt": b"unique late research\n"})
        (self.root / "omitted.txt").unlink()
        self.assert_failure("missing")

    def test_unlisted_baseline_edit_is_rejected(self):
        self.fixture({"omitted.txt": b"unique late research\n"})
        (self.root / "omitted.txt").write_bytes(b"different claim\n")
        self.assert_failure("Undeclared edit")

    def test_unlisted_mode_change_is_rejected(self):
        self.fixture({"omitted.py": b"print(1)\n"})
        (self.root / "omitted.py").chmod(0o755)
        self.assert_failure("Unpreserved baseline file mode")

    def test_missing_manifest_is_allowed_only_for_legacy_loading(self):
        self.assertFalse(load_migration(self.root).present)
        with self.assertRaisesRegex(ValueError, "manifest is missing"):
            load_migration(self.root, required=True)
        with self.assertRaisesRegex(ValueError, "missing"):
            load_migration(self.root).read_before("unavailable.txt")

    def test_changed_move_needs_a_separate_reviewed_edit_record(self):
        self.fixture({"old.md": b"See old.lean.\n"})
        self.move("old.md", "docs/new.md", after=b"See new.lean.\n")
        self.document["edits"] = []
        self.assert_failure("no reviewed edit record")

    def test_git_bound_review_keeps_original_bytes_recoverable(self):
        self.fixture({"old.md": b"See old.lean.\n"})
        self.move("old.md", "docs/new.md", after=b"See new.lean.\n")
        self.assertEqual(self.migration().validate(), [])
        self.assertEqual(self.migration().read_before("old.md"), b"See old.lean.\n")

    def test_exact_hunks_reject_an_unlisted_theorem_edit_even_after_hash_refresh(self):
        before = b"import P196.Old\ntheorem t : True := True.intro\n"
        after = before.replace(b"P196.Old", b"P196.Caps.New")
        self.fixture({"Proof.lean": before})
        self.move("Proof.lean", "lean/P196/Caps/Proof.lean", after=after,
                  hunks=[{"offset": 7, "old": "P196.Old", "new": "P196.Caps.New"}])
        self.assertEqual(self.migration().validate(), [])
        tampered = after.replace(b"True := True.intro", b"False := False.elim (by contradiction)")
        (self.root / "lean/P196/Caps/Proof.lean").write_bytes(tampered)
        self.document["moves"][0]["new_blob"] = git_blob(tampered)
        self.document["edits"][0]["new_blob"] = git_blob(tampered)
        self.assert_failure("recover the original blob")

    def test_move_and_edit_identity_disagreement_fails(self):
        self.fixture({"old.md": b"old\n"})
        self.move("old.md", "docs/new.md", after=b"new\n")
        self.document["edits"][0]["old_blob"] = git_blob(b"wrong\n")
        with self.assertRaisesRegex(ValueError, "identity disagreement"):
            self.migration()

    def test_edit_without_move_is_bound_to_the_original_path(self):
        before, after = b"See old.lean.\n", b"See subject/new.lean.\n"
        self.fixture({"README.md": before})
        (self.root / "README.md").write_bytes(after)
        self.document["edits"].append({"path": "README.md", "old_blob": git_blob(before),
                                        "new_blob": git_blob(after), "reason": "Repair reference."})
        self.assertEqual(self.migration().validate(), [])
        self.assertEqual(self.migration().read_before("README.md"), before)

    def test_immutable_archive_cannot_receive_a_reviewed_hash_refresh(self):
        self.fixture({"release.zip": b"immutable archive bytes"})
        self.move("release.zip", "archives/release.zip", after=b"rewritten archive bytes")
        self.assert_failure("Immutable archive")

    def test_historical_reference_policy_rejects_reconstructed_source(self):
        self.fixture({"checkpoint/manifest.json": b'{"source":"old.lean"}\n'})
        row = self.move("checkpoint/manifest.json", "history/manifest.json", after=b'{"source":"new.lean"}\n')
        row["reference_policy"] = "historical"
        self.assert_failure("Immutable archive")

    def test_empty_hunks_cannot_waive_a_content_difference(self):
        self.fixture({"old.md": b"old\n"})
        self.move("old.md", "docs/new.md", after=b"new\n", hunks=[])
        self.assert_failure("nonempty list")

    def test_prior_prefix_mapping_composes_with_exact_per_file_mapping(self):
        body = b"cohesive computation\n"
        self.fixture({"calculation/old-run/run.py": body})
        self.move("calculation/old-run/run.py", "calculation/bands/carry-front/run.py")
        receipt = {"changes": [], "path_mappings": [{"original_prefix": "old-run/",
                   "current_prefix": "calculation/old-run/", "reason": "Earlier relocation."}]}
        errors, counts = self.preservation([self.baseline("old-run/run.py", body)], receipt)
        self.assertEqual(errors, [])
        self.assertEqual(counts["mapped_moves"], 1)
        self.assertEqual(counts["byte_identical"], 1)

    def test_prior_review_guard_cannot_be_silently_refreshed(self):
        original = b"Historical incorrect statement.\n"
        before = b"Corrected scoped statement; see old.lean.\n"
        after = before.replace(b"old.lean", b"subject/new.lean")
        self.fixture({"reports/Claim.md": before})
        self.move("reports/Claim.md", "reports/caps/Claim.md", after=after)
        receipt = {"changes": [{"path": "reports/Claim.md", "current_path": "reports/Claim.md",
                   "original_git_blob": git_blob(original), "current_sha256": hashlib.sha256(before).hexdigest(),
                   "reason": "Previously reviewed correction."}]}
        errors, counts = self.preservation([self.baseline("reports/Claim.md", original)], receipt)
        self.assertEqual(errors, [])
        self.assertEqual(counts["reviewed_edits"], 1)
        self.assertEqual(counts["migration_content_edits"], 1)
        receipt["changes"][0]["current_sha256"] = hashlib.sha256(after).hexdigest()
        errors, _ = self.preservation([self.baseline("reports/Claim.md", original)], receipt)
        self.assertTrue(any("Unreviewed pre-migration bytes" in e for e in errors))

    def test_reference_reconstruction_is_not_called_byte_identity(self):
        before = b"See old.lean.\n"
        self.fixture({"old.md": before})
        self.move("old.md", "docs/new.md", after=b"See new.lean.\n")
        errors, counts = self.preservation([self.baseline("old.md", before)], {"changes": []})
        self.assertEqual(errors, [])
        self.assertEqual(counts["byte_identical"], 0)
        self.assertEqual(counts["reconstructed_original_payloads"], 1)

    def test_prior_unreviewed_correction_cannot_hide_behind_a_valid_move(self):
        self.fixture({"old.md": b"unreviewed stronger claim\n"})
        self.move("old.md", "docs/new.md")
        errors, _ = self.preservation([self.baseline("old.md", b"original claim\n")], {"changes": []})
        self.assertTrue(any("Undocumented content edit" in e for e in errors))


    @staticmethod
    def relocation(old, new, data=b"old\n", source="a" * 40, target="b" * 40):
        return {"old_path": old, "new_path": new, "source_commit": source,
                "target_commit": target, "mode": "100644",
                "bytes": len(data), "git_blob": git_blob(data)}

    def test_baseline_historical_alias_recovers_the_original_owner(self):
        self.fixture({"original.md": b"old\n"})
        row = self.move("original.md", "research/dynamics/result.md")
        row["path_relocations"] = [self.relocation("reports/intermediate.md", row["new_path"])]
        migration = self.migration()
        self.assertEqual(migration.validate(), [])
        self.assertEqual(migration.resolve("reports/intermediate.md"), row["new_path"])
        self.assertEqual(migration.original_path(row["new_path"]), "original.md")
        self.assertEqual(migration.read_before("reports/intermediate.md"), b"old\n")
        aliases = migration.path_aliases()
        aliases["reports/intermediate.md"] = "elsewhere.md"
        self.assertEqual(migration.resolve("reports/intermediate.md"), row["new_path"])

    def test_new_file_alias_does_not_create_a_baseline_payload(self):
        self.fixture({"baseline.md": b"old\n"})
        row = self.addition("research/dynamics/new.md", b"new evidence\n")
        row["path_relocations"] = [
            self.relocation("reports/prior.md", row["path"], b"new evidence\n")]
        migration = self.migration()
        self.assertEqual(migration.validate(), [])
        self.assertEqual(migration.resolve("reports/prior.md"), row["path"])
        with self.assertRaisesRegex(ValueError, "No pre-migration payload"):
            migration.read_before("reports/prior.md")

    def test_chained_aliases_preserve_intermediate_locations(self):
        self.fixture({"baseline.md": b"old\n"})
        row = self.addition("research/dynamics/final.md", b"new evidence\n")
        row["path_relocations"] = [
            self.relocation("reports/first.md", "reports/middle.md", b"new evidence\n"),
            self.relocation("reports/middle.md", row["path"], b"new evidence\n",
                            source="c" * 40, target="d" * 40)]
        migration = self.migration()
        self.assertEqual(migration.validate(), [])
        self.assertEqual(migration.path_aliases(), {
            "reports/first.md": row["path"], "reports/middle.md": row["path"]})

    def test_malformed_relocation_histories_are_rejected(self):
        self.fixture({"baseline.md": b"old\n"})
        row = self.addition("research/dynamics/final.md")
        valid = [self.relocation("reports/old.md", row["path"], b"new evidence\n")]
        for change in ("empty", "not-list", "missing-field", "unsafe", "self", "wrong-final",
                       "bad-blob", "bad-commit", "same-commit", "negative-bytes", "bool-bytes", "mode",
                       "numeric-blob", "numeric-source-commit", "numeric-target-commit"):
            with self.subTest(change=change):
                history = copy.deepcopy(valid)
                step = history[0]
                if change == "empty":
                    history = []
                elif change == "not-list":
                    history = {"wrong": True}
                elif change == "missing-field":
                    del step["git_blob"]
                elif change == "unsafe":
                    step["old_path"] = "../escape"
                elif change == "self":
                    step["new_path"] = step["old_path"]
                elif change == "wrong-final":
                    step["new_path"] = "research/wrong.md"
                elif change == "bad-blob":
                    step["git_blob"] = "x" * 40
                elif change == "bad-commit":
                    step["target_commit"] = "short"
                elif change.startswith("numeric-"):
                    field = {"numeric-blob": "git_blob", "numeric-source-commit": "source_commit",
                             "numeric-target-commit": "target_commit"}[change]
                    step[field] = int("1" * 40)
                elif change == "same-commit":
                    step["target_commit"] = step["source_commit"]
                elif change == "negative-bytes":
                    step["bytes"] = -1
                elif change == "bool-bytes":
                    step["bytes"] = True
                else:
                    step["mode"] = "100755"
                row["path_relocations"] = history
                with self.assertRaises(ValueError):
                    self.migration()

    def test_disconnected_or_cyclic_history_is_not_a_path_alias(self):
        self.fixture({"baseline.md": b"old\n"})
        row = self.addition("research/final.md")
        for old, new in (("reports/disconnected.md", row["path"]),
                         ("reports/middle.md", "reports/first.md")):
            with self.subTest(old=old, new=new):
                row["path_relocations"] = [
                    self.relocation("reports/first.md", "reports/middle.md", b"new evidence\n"),
                    self.relocation(old, new, b"new evidence\n", "c" * 40, "d" * 40)]
                with self.assertRaisesRegex(ValueError, "Disconnected|Cyclic"):
                    self.migration()

    def test_alias_cannot_steal_a_current_file_or_another_baseline_owner(self):
        self.fixture({"untouched.md": b"old\n", "original.md": b"other\n"})
        self.move("original.md", "research/existing.md")
        row = self.addition("research/new.md")
        for old in ("research/existing.md", "original.md"):
            with self.subTest(old=old):
                row["path_relocations"] = [self.relocation(old, row["path"], b"new evidence\n")]
                with self.assertRaisesRegex(ValueError, "alias collides"):
                    self.migration()
        row["path_relocations"] = [self.relocation("untouched.md", row["path"], b"new evidence\n")]
        migration = self.migration()
        self.assertTrue(any("alias collides with a baseline owner" in e for e in migration.validate()))
        with self.assertRaisesRegex(ValueError, "alias collides with a baseline owner"):
            migration.read_before("untouched.md")

    def test_one_historical_path_cannot_claim_two_destinations(self):
        self.fixture({"baseline.md": b"old\n"})
        for name in ("research/one.md", "research/two.md"):
            row = self.addition(name)
            row["path_relocations"] = [self.relocation("reports/one-old.md", name, b"new evidence\n")]
        with self.assertRaisesRegex(ValueError, "Ambiguous historical path alias"):
            self.migration()

    def test_later_reviewed_content_edit_does_not_rewrite_relocation_history(self):
        self.fixture({"old.md": b"old\n"})
        row = self.move("old.md", "research/current.md", b"new\n",
                        hunks=[{"offset": 0, "old": "old", "new": "new"}])
        row["path_relocations"] = [self.relocation("reports/middle.md", row["new_path"])]
        migration = self.migration()
        self.assertEqual(migration.validate(), [])
        self.assertEqual(migration.read_before("reports/middle.md"), b"old\n")
        self.assertNotEqual(row["path_relocations"][0]["git_blob"], row["new_blob"])
        (self.root / row["new_path"]).write_bytes(b"unreviewed\n")
        self.assertTrue(migration.validate())

    def test_a_retained_duplicate_at_a_historical_location_is_reported(self):
        self.fixture({"baseline.md": b"old\n"})
        row = self.addition("research/new.md")
        row["path_relocations"] = [self.relocation("reports/old.md", row["path"], b"new evidence\n")]
        path = self.root / "reports/old.md"
        path.parent.mkdir(parents=True)
        path.write_bytes(b"new evidence\n")
        self.assert_failure("Relocated source remains at its historical path")



class EditAndPathTests(unittest.TestCase):
    def test_unicode_offsets_and_preexisting_destination_strings(self):
        before, after = "π old new old\n".encode(), "π new new subject/path\n".encode()
        edits = [{"offset": 3, "old": "old", "new": "new"},
                 {"offset": 11, "old": "old", "new": "subject/path"}]
        self.assertEqual(restore_edits(after, edits), before)

    def test_deletion_and_insertion_round_trip(self):
        edits = [{"offset": 3, "old": "DROP", "new": ""},
                 {"offset": 10, "old": "", "new": "ADD"}]
        self.assertEqual(restore_edits(b"abcdefADD\n", edits), b"abcDROPdef\n")

    def test_overlapping_edits_are_rejected(self):
        edits = [{"offset": 0, "old": "abc", "new": "abcde"},
                 {"offset": 2, "old": "c", "new": "x"}]
        with self.assertRaisesRegex(ValueError, "Overlapping"):
            restore_edits(b"abcdex", edits)

    def test_wrong_replacement_bytes_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "declared replacement"):
            restore_edits(b"unexpected", [{"offset": 0, "old": "old", "new": "new"}])

    def test_unsafe_and_noncanonical_paths_are_rejected(self):
        for name in ("", ".", "../escape", "/absolute", "a/../b", "a//b", "a/./b", "a\\b", "x\0y"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                repository_path(name)


if __name__ == "__main__":
    unittest.main()
