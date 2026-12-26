"""Ambiguous registry layouts must fail before any Lean verification begins."""
import json
from pathlib import Path
import tempfile
import unittest

from registry_fragments import RegistryError, decode_registry, fragment_paths, parse_fragment


class RegistryFragmentTests(unittest.TestCase):
    def test_subject_path_and_descriptive_filename_preserve_explicit_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / "dynamics/carries/local-transition.json"
            target.parent.mkdir(parents=True)
            entry = {"modules": ["P196.Dynamics.Carry.Transition"], "endpoints": ["Legacy.transition"]}
            target.write_text(json.dumps({"LegacyAgent57": entry}))
            self.assertEqual(fragment_paths(root), [target])
            self.assertEqual(parse_fragment(target.read_text(), target), ("LegacyAgent57", entry))

    def test_duplicate_basenames_across_subjects_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for subject in ("carries", "automata"):
                target = root / subject / "contract.json"
                target.parent.mkdir()
                target.write_text(json.dumps({subject: {}}))
            with self.assertRaisesRegex(RegistryError, "Duplicate registry fragment basename"):
                fragment_paths(root)

    def test_duplicate_project_or_contract_fields_are_not_silently_overwritten(self):
        for text in ('{"Case": {}, "Case": {"modules": []}}',
                     '{"Case": {"endpoints": ["old"], "endpoints": ["new"]}}'):
            with self.subTest(text=text), self.assertRaisesRegex(RegistryError, "Duplicate JSON key"):
                parse_fragment(text, "subject/case.json")

    def test_legacy_registry_duplicate_keys_are_rejected(self):
        with self.assertRaisesRegex(RegistryError, "Duplicate JSON key"):
            decode_registry('{"projects": {"Case": {}, "Case": {}}}', "lean/registry.json")

    def test_fragment_must_have_one_project_with_an_object_contract(self):
        for text in ('{}', '[]', '{"A": {}, "B": {}}', '{"A": []}', '{"": {}}'):
            with self.subTest(text=text), self.assertRaises(RegistryError):
                parse_fragment(text, "subject/case.json")

    def test_lake_cache_is_excluded_but_regular_nested_fragments_are_inputs(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            cache = root / "subject/.lake/cache.json"
            cache.parent.mkdir(parents=True)
            cache.write_text("not registry JSON")
            target = root / "subject/case.json"
            target.write_text('{"Case": {}}')
            self.assertEqual(fragment_paths(root), [target])

    def test_symlinked_fragment_or_subject_is_rejected(self):
        for directory_link in (False, True):
            with self.subTest(directory_link=directory_link), tempfile.TemporaryDirectory() as directory:
                root = Path(directory) / "registry"
                root.mkdir()
                source = Path(directory) / "payload"
                if directory_link:
                    source.mkdir()
                    (source / "case.json").write_text('{"Case": {}}')
                    (root / "subject").symlink_to(source, target_is_directory=True)
                else:
                    source.write_text('{"Case": {}}')
                    (root / "case.json").symlink_to(source)
                with self.assertRaises(RegistryError):
                    fragment_paths(root)


if __name__ == "__main__":
    unittest.main()
