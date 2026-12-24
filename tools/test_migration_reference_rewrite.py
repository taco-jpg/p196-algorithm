"""Reference migration must preserve provenance and use original coordinates."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from migration_reference_rewrite import MoveTable, apply_plan, plan_rewrites, rewrite_bytes
from physical_migration import git_blob, restore_edits


class TextRewriteTests(unittest.TestCase):
    def setUp(self):
        self.moves = {
            "reports/Old.md": "reports/bands/UniformNineBand.md",
            "reports/Companion.md": "research/bands/companions/CarryTransport.md",
            "calculation/old/check.py": "calculation/bands/check.py",
            "lean/P196/Agent7.lean": "lean/P196/Bands/CarryTransport.lean",
        }
        self.known = set(self.moves) | {"lean/P196/Core.lean", "reports/Unmoved.md"}

    def rewrite(self, text, source="README.md", destination="README.md", original=None, moves=None):
        data = text.encode() if isinstance(text, str) else text
        original = original.encode() if isinstance(original, str) else original
        after, edits = rewrite_bytes(data, source, destination, self.moves if moves is None else moves,
                                      self.known, original_bytes=original)
        if edits:
            self.assertEqual(restore_edits(after, edits), data)
        return after.decode(), edits

    def declared_block_moves(self, block):
        return [{"old_path":old,"new_path":new} for old,new in self.moves.items()] + [{
            "old_path":"README.md", "new_path":"README.md", "reference_policy":"live",
            "historical_reference_blocks":[{"text":block,
                "sha256":hashlib.sha256(block.encode()).hexdigest(),
                "reason":"Preserve the exact previously recorded build output"}]}]

    def test_declared_exact_output_block_preserves_only_its_original_text(self):
        block="Built output:\nreports/Old.md\n"
        source=block+"\nCurrent [result](reports/Old.md).\n"
        after,_=self.rewrite(source,moves=self.declared_block_moves(block))
        self.assertTrue(after.startswith(block))
        self.assertTrue(after.endswith("Current [result](reports/bands/UniformNineBand.md).\n"))

    def test_declared_block_requires_correct_digest(self):
        block="Built output:\nreports/Old.md\n"
        moves=self.declared_block_moves(block)
        moves[-1]["historical_reference_blocks"][0]["sha256"]="0"*64
        with self.assertRaisesRegex(ValueError,"exact identity"):
            self.rewrite(block,moves=moves)

    def test_declared_block_cannot_be_changed_missing_or_duplicated(self):
        block="Built output:\nreports/Old.md\n"
        for current in (block.replace("Built", "Rebuilt"), "Current text\n", block+block):
            with self.subTest(current=current):
                with self.assertRaisesRegex(ValueError,"changed, disappeared, or was duplicated"):
                    self.rewrite(current,original=block,moves=self.declared_block_moves(block))

    def test_hash_bound_historical_section_preserves_its_original_paths(self):
        historical = "## Historical snapshot\n\nCommit `" + "a" * 40 + "`.\n\nOriginal source: `reports/Old.md`.\n\n"
        live = "## Current navigation\n\n[result](reports/Old.md)\n"
        after, _ = self.rewrite(historical + live)
        self.assertTrue(after.startswith(historical))
        self.assertIn("[result](reports/bands/UniformNineBand.md)", after)

    def test_hash_bound_historical_paragraph_does_not_freeze_later_live_prose(self):
        historical = "Retained original snapshot `" + "b" * 40 + "`:\n`reports/Old.md`.\n\n"
        after, _ = self.rewrite(historical + "Current: `reports/Old.md`.\n")
        self.assertTrue(after.startswith(historical))
        self.assertTrue(after.endswith("Current: `reports/bands/UniformNineBand.md`.\n"))

    def test_live_section_with_digest_does_not_implicitly_become_historical(self):
        text = "## Current sources\n\nDigest `" + "c" * 40 + "`.\n\n[result](reports/Old.md)\n"
        after, _ = self.rewrite(text)
        self.assertIn("[result](reports/bands/UniformNineBand.md)", after)

    def test_sibling_links_use_old_source_then_final_target_coordinates(self):
        text = "[companion](Companion.md#exact-scope)\n"
        actual, _ = self.rewrite(text, "reports/Old.md", self.moves["reports/Old.md"])
        self.assertEqual(actual, "[companion](../../research/bands/companions/CarryTransport.md#exact-scope)\n")

    def test_moved_source_rebases_links_to_unchanged_dependencies(self):
        text = "[core](../lean/P196/Core.lean) [sibling](Unmoved.md)\n"
        actual, _ = self.rewrite(text, "reports/Old.md", self.moves["reports/Old.md"])
        self.assertEqual(actual, "[core](../../lean/P196/Core.lean) [sibling](../Unmoved.md)\n")

    def test_root_markdown_and_reference_definitions_keep_titles_and_fragments(self):
        text = '[proof](reports/Old.md?plain=1#hypothesis "title")\n[run]: <calculation/old/check.py> "runner"\n'
        actual, _ = self.rewrite(text)
        self.assertEqual(actual, '[proof](reports/bands/UniformNineBand.md?plain=1#hypothesis "title")\n[run]: <calculation/bands/check.py> "runner"\n')

    def test_images_and_parenthesized_paths_remain_valid_markdown(self):
        moves = {"docs/old/Figure(1).png": "docs/bands/Diagram(1).png"}
        text = '![diagram](old/Figure(1).png "caption")\n'
        actual, _ = self.rewrite(text, "docs/Guide.md", "docs/Guide.md", moves=moves)
        self.assertEqual(actual, '![diagram](bands/Diagram(1).png "caption")\n')

    def test_main_urls_change_but_commit_tag_and_other_repo_urls_do_not(self):
        urls = [
            "https://github.com/taco-jpg/p196-algorithm/blob/main/reports/Old.md#L3",
            "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/main/reports/Old.md",
            "https://github.com/taco-jpg/p196-algorithm/blob/" + "a" * 40 + "/reports/Old.md",
            "https://github.com/taco-jpg/p196-algorithm/blob/v1.2.3/reports/Old.md",
            "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/v1.2.3/reports/Old.md",
            "https://github.com/elsewhere/repository/blob/main/reports/Old.md",
        ]
        actual, _ = self.rewrite("\n".join(urls) + "\n")
        lines = actual.splitlines()
        self.assertEqual(lines[0], urls[0].replace("reports/Old.md", self.moves["reports/Old.md"]))
        self.assertEqual(lines[1], urls[1].replace("reports/Old.md", self.moves["reports/Old.md"]))
        self.assertEqual(lines[2:], urls[2:])

    def test_main_url_inside_markdown_is_rewritten_once(self):
        text = "[result](https://github.com/taco-jpg/p196-algorithm/blob/main/reports/Old.md).\n"
        actual, edits = self.rewrite(text)
        self.assertEqual(actual, text.replace("reports/Old.md", self.moves["reports/Old.md"]))
        self.assertEqual(len(edits), 1)

    def test_contents_api_updates_only_explicit_main_ref(self):
        base = "https://api.github.com/repos/taco-jpg/p196-algorithm/contents/reports/Old.md"
        text = base + "?ref=main#part\n" + base + "?ref=v1\n" + base + "\n"
        actual, _ = self.rewrite(text)
        self.assertEqual(actual.splitlines()[0], base.replace("reports/Old.md", self.moves["reports/Old.md"]) + "?ref=main#part")
        self.assertEqual(actual.splitlines()[1:], text.splitlines()[1:])

    def test_directory_move_requires_complete_suffix_preserving_descendants(self):
        moves = {"calculation/old/a.py": "calculation/bands/a.py", "calculation/old/data/x.csv": "calculation/bands/data/x.csv"}
        known = set(moves)
        text = b"[programs](calculation/old/)\nhttps://github.com/taco-jpg/p196-algorithm/tree/main/calculation/old/\n"
        after, _ = rewrite_bytes(text, "README.md", "README.md", moves, known)
        self.assertEqual(after, text.replace(b"calculation/old", b"calculation/bands"))
        table = MoveTable(moves); table.bind_known(known | {"calculation/old/unmoved.txt"})
        self.assertNotIn("calculation/old", table.directory_moves)
        unchanged, _ = rewrite_bytes(text, "README.md", "README.md", moves, known | {"calculation/old/unmoved.txt"})
        self.assertEqual(unchanged, text)

    def test_split_or_renamed_descendants_do_not_invent_a_directory_mapping(self):
        for moves in ({"old/a.py": "new/a.py", "old/b.py": "elsewhere/b.py"},
                      {"old/a.py": "new/renamed.py", "old/b.py": "new/b.py"}):
            with self.subTest(moves=moves):
                table = MoveTable(moves); table.bind_known(set(moves))
                self.assertNotIn("old", table.directory_moves)

    def test_inferred_directory_identity_chains_require_manual_review(self):
        moves = {"old/a.py": "middle/a.py", "middle/b.py": "final/b.py"}
        table = MoveTable(moves); table.bind_known(set(moves))
        self.assertEqual(table.directory_conflicts, {"old", "middle"})
        self.assertEqual(table.directory_moves, {})

    def test_historical_git_commands_and_continuations_are_preserved(self):
        text = 'git show abcdef:reports/Old.md\ngit -C repo show \\\n  HEAD:calculation/old/check.py\npython3 calculation/old/check.py\n'
        actual, _ = self.rewrite(text, "tools/run.sh", "tools/run.sh")
        self.assertEqual(actual, text.rsplit("calculation/old/check.py", 1)[0] + "calculation/bands/check.py\n")

    def test_historical_git_fence_is_preserved_as_one_record(self):
        text = "```sh\ngit show old:reports/Old.md\ncat reports/Old.md\n```\nRun `calculation/old/check.py`.\n"
        actual, _ = self.rewrite(text)
        self.assertEqual(actual, text.replace("`calculation/old/check.py`", "`calculation/bands/check.py`"))

    def test_c_includes_are_left_for_the_same_target_include_repair(self):
        text = '#include "calculation/old/check.py"\n#include \\\n "calculation/old/check.py"\nconst char *path = "calculation/old/check.py";\n'
        actual, _ = self.rewrite(text, "calculation/code.cpp", "calculation/bands/code.cpp")
        expected = text.rsplit('"calculation/old/check.py"', 1)
        self.assertEqual(actual, expected[0] + '"calculation/bands/check.py"' + expected[1])

    def test_boundaries_prevent_substring_and_prefix_replacement(self):
        text = "prefix/reports/Old.md reports/Old.md.backup reports/Old.md/child reports/Old.md_extra\n(reports/Old.md), ./reports/Old.md\n"
        actual, _ = self.rewrite(text)
        self.assertEqual(actual.splitlines()[0], text.splitlines()[0])
        self.assertEqual(actual.splitlines()[1], "(reports/bands/UniformNineBand.md), ./reports/bands/UniformNineBand.md")

    def test_public_namespaces_are_not_module_path_substitutions(self):
        text = "P196.Agent7.exact_statement and namespace P196.Agent7 remain public. `lean/P196/Agent7.lean`\n"
        actual, _ = self.rewrite(text)
        self.assertEqual(actual, text.replace("lean/P196/Agent7.lean", self.moves["lean/P196/Agent7.lean"]))

    def test_lean_files_are_skipped_entirely(self):
        text = 'import P196.Agent7\nnamespace P196.Agent7\n-- reports/Old.md\n'
        actual, edits = self.rewrite(text, "lean/P196/Agent7.lean", self.moves["lean/P196/Agent7.lean"])
        self.assertEqual((actual, edits), (text, []))

    def test_frozen_receipts_snapshots_maps_and_test_fixtures_are_untouched(self):
        text = "reports/Old.md\n"
        for path in ("docs/history/Note.md", "research/checkpoints/run/README.md", "reports/run-receipt.md",
                     "docs/preservation.json", "docs/audit/original-tree.tsv", "docs/history/physical_migration.json",
                     "release.zip", "data.json", "tools/test_paths.py", "saved.lean.txt", "run.log"):
            with self.subTest(path=path):
                self.assertEqual(self.rewrite(text, path, path), (text, []))

    def test_explicit_historical_policy_overrides_live_filename(self):
        moves = [{"old_path": "README.md", "new_path": "Guide.md", "reference_policy": "historical"},
                 {"old_path": "reports/Old.md", "new_path": "reports/bands/UniformNineBand.md"}]
        self.assertEqual(self.rewrite("reports/Old.md\n", "README.md", "Guide.md", moves=moves), ("reports/Old.md\n", []))

    def test_nested_source_and_target_repair_is_idempotent_with_baseline_bytes(self):
        baseline = "π [companion](Companion.md) and `calculation/old/check.py`.\r\n"
        once, edits = self.rewrite(baseline, "reports/Old.md", self.moves["reports/Old.md"], original=baseline)
        twice, later = self.rewrite(once, "reports/Old.md", self.moves["reports/Old.md"], original=baseline)
        self.assertEqual(twice, once)
        self.assertEqual(later, [])
        self.assertTrue(edits)
        self.assertTrue(once.endswith("\r\n"))

    def test_owner_repaired_relative_link_is_not_rebased_twice(self):
        before = "[core](../lean/P196/Core.lean)\n"
        repaired = "[core](../../lean/P196/Core.lean)\n"
        self.assertEqual(self.rewrite(repaired, "reports/Old.md", self.moves["reports/Old.md"], original=before), (repaired, []))

    def test_owner_retargeted_link_is_preserved(self):
        before = "[core](../lean/P196/Core.lean)\n"
        repaired = "[core](https://example.org/new-source)\n"
        self.assertEqual(self.rewrite(repaired, "reports/Old.md", self.moves["reports/Old.md"], original=before), (repaired, []))

    def test_new_duplicate_label_does_not_shift_old_link_correspondence(self):
        before = "[source](Companion.md)\n"
        changed = "[source](https://example.org/)\n" + before
        self.assertEqual(self.rewrite(changed, "reports/Old.md", self.moves["reports/Old.md"], original=before), (changed, []))

    def test_missing_complete_known_paths_is_explicit_for_moved_markdown(self):
        with self.assertRaisesRegex(ValueError, "complete baseline"):
            rewrite_bytes(b"[core](../lean/P196/Core.lean)", "reports/Old.md", "reports/bands/New.md", self.moves)

    def test_old_new_identity_chain_is_not_guessed(self):
        with self.assertRaisesRegex(ValueError, "Overlapping old/new"):
            MoveTable({"reports/A.md": "reports/B.md", "reports/B.md": "reports/C.md"})


class PlanTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(); self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.git("init", "--quiet")
        (self.root / "reports").mkdir()
        (self.root / "reports/A.md").write_text("[other](B.md)\n")
        (self.root / "reports/B.md").write_text("Conditional claim.\n")
        self.git("add", "--all")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "--quiet", "-m", "base")
        self.manifest = {"schema_version": 1, "base_commit": self.git("rev-parse", "HEAD").decode().strip(),
                         "scope": "fixture", "moves": [], "edits": []}
        for old, new in (("reports/A.md", "reports/bands/A.md"), ("reports/B.md", "research/bands/B.md")):
            source, target = self.root / old, self.root / new
            blob = git_blob(source.read_bytes()); target.parent.mkdir(parents=True, exist_ok=True); source.rename(target)
            self.manifest["moves"].append({"old_path": old, "new_path": new, "old_blob": blob, "new_blob": blob,
                                           "old_mode": "100644", "new_mode": "100644", "reason": "Topic move."})

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True).stdout

    def test_dry_run_emits_exact_diff_without_modifying_files(self):
        before = (self.root / "reports/bands/A.md").read_bytes()
        plan = plan_rewrites(self.root, self.manifest)
        self.assertEqual(plan["errors"], [])
        self.assertFalse(plan["applied"])
        self.assertEqual(len(plan["changes"]), 1)
        change = plan["changes"][0]
        self.assertEqual(change["input_blob"], git_blob(before))
        self.assertIn("-[other](B.md)", change["diff"])
        self.assertIn("+[other](../../research/bands/B.md)", change["diff"])
        self.assertEqual((self.root / "reports/bands/A.md").read_bytes(), before)

    def test_write_preserves_union_and_provides_recoverable_delta(self):
        saved_manifest = copy.deepcopy(self.manifest)
        plan = plan_rewrites(self.root, self.manifest)
        apply_plan(self.root, plan)
        self.assertTrue(plan["applied"])
        self.assertTrue(plan["union_manifest_update_required"])
        self.assertEqual(self.manifest, saved_manifest)
        change = plan["changes"][0]; after = (self.root / change["path"]).read_bytes()
        self.assertEqual(git_blob(after), change["new_blob"])
        self.assertEqual(git_blob(restore_edits(after, change["content_edits"])), change["input_blob"])

    def test_after_union_reconciliation_second_plan_is_empty(self):
        plan = plan_rewrites(self.root, self.manifest); apply_plan(self.root, plan)
        for change in plan["changes"]:
            move = next(row for row in self.manifest["moves"] if row["old_path"] == change["old_path"])
            move["new_blob"] = change["new_blob"]
            self.manifest["edits"].append({"path": change["path"], "old_blob": change["old_blob"],
                "new_blob": change["new_blob"], "reason": "Reviewed path repair.", "content_edits": change["content_edits"]})
        second = plan_rewrites(self.root, self.manifest)
        self.assertEqual(second["errors"], [])
        self.assertEqual(second["changes"], [])

    def test_invalid_old_identity_fails_dry_run_before_any_edits(self):
        self.manifest["moves"][0]["old_blob"] = "f" * 40
        plan = plan_rewrites(self.root, self.manifest)
        self.assertTrue(plan["errors"])
        self.assertEqual(plan["changes"], [])

    def test_live_bytes_must_match_union_new_blob(self):
        (self.root / "reports/bands/A.md").write_text("Concurrent edit.\n")
        plan = plan_rewrites(self.root, self.manifest)
        self.assertTrue(any("union binding" in e for e in plan["errors"]))
        with self.assertRaisesRegex(ValueError, "containing errors"):
            apply_plan(self.root, plan)

    def test_apply_rejects_concurrent_bytes_without_overwriting_them(self):
        plan = plan_rewrites(self.root, self.manifest)
        target = self.root / "reports/bands/A.md"; target.write_text("Concurrent edit.\n")
        with self.assertRaisesRegex(ValueError, "changed after planning"):
            apply_plan(self.root, plan)
        self.assertEqual(target.read_text(), "Concurrent edit.\n")

    def test_apply_rejects_a_crafted_delta_for_a_protected_manifest(self):
        plan = plan_rewrites(self.root, self.manifest)
        plan["changes"][0]["path"] = "docs/history/physical_migration.json"
        with self.assertRaisesRegex(ValueError, "protected payload"):
            apply_plan(self.root, plan)

    def test_cli_cannot_overwrite_input_manifest_with_delta_output(self):
        manifest = self.root / "docs/history/physical_migration.json"
        manifest.parent.mkdir(parents=True); manifest.write_text(json.dumps(self.manifest))
        before = manifest.read_bytes()
        result = subprocess.run(["python3", str(Path(__file__).with_name("migration_reference_rewrite.py")),
            "--root", str(self.root), "--manifest", str(manifest), "--output", str(manifest)], capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b"outside the repository", result.stderr)
        self.assertEqual(manifest.read_bytes(), before)


if __name__ == "__main__":
    unittest.main()
