"""Regression cases for the verifier's comment/string boundary handling."""
import unittest

from lean_source import BANNED, META, banned_matches, meta_matches, imports, strip


class LeanSourceTests(unittest.TestCase):
    def test_nested_comments_do_not_hide_later_declarations(self):
        src = '/- sorry /- axiom x : False -/ native_decide -/\naxiom bad : False'
        clean = strip(src)
        self.assertEqual(clean, '\naxiom bad : False')
        self.assertIsNotNone(BANNED.search(clean))

    def test_strings_and_line_comments_are_not_code(self):
        src = 'def s := "unsafe \\"sorry\\"" -- axiom\n theorem ok : True := by trivial'
        self.assertIsNone(BANNED.search(strip(src)))
        self.assertIsNone(META.search(strip(src)))

    def test_escaped_backslash_before_string_end(self):
        src = 'def s := "\\\\"\nset_option debug.skipKernelTC true'
        self.assertIsNotNone(META.search(strip(src)))

    def test_comment_newlines_preserve_diagnostics(self):
        src = '/- a\n/- b\n-/\nc -/\nby sorry'
        self.assertEqual(strip(src).count('\n'), src.count('\n'))
        self.assertIsNotNone(BANNED.search(strip(src)))

    def test_imports_ignore_documentation_examples(self):
        src = '/- import P196.Wrong -/\nimport P196.A P196.B\n-- import P196.Wrong\n'
        self.assertEqual(imports(src), ['P196.A', 'P196.B'])

    def test_imports_after_blank_comment_lines_and_public_import(self):
        src = '/-' + '\n' * 5000 + '-/\n\tpublic import P196.A\n  import P196.B\n'
        self.assertEqual(imports(src), ['P196.A', 'P196.B'])

    def test_names_containing_banned_substrings_remain_names(self):
        self.assertIsNone(BANNED.search('theorem sorry_count : True := by trivial'))
        self.assertIsNotNone(BANNED.search('theorem x : True := by sorry'))

    def test_candidate_filter_preserves_all_forbidden_token_families(self):
        cases = ['by sorry', 'by admit', 'by native_decide', 'private axiom bad : False',
                 'set_option\n debug.skipKernelTC true', 'run_cmd x', 'run_elab x', 'run_meta x',
                 'addDecl x', 'addAndCompile x', 'implemented_by x', 'unsafe def x := 0',
                 'modifyEnv x', 'setEnv x', 'initialize x', 'builtin_initialize x',
                 'elab_rules x', 'elab x', '#eval x', '@[extern "x"]', 'theorem ok : True := by trivial']
        for src in cases:
            with self.subTest(source=src):
                self.assertEqual([m.span() for m in banned_matches(src)],
                                 [m.span() for m in BANNED.finditer(src)])
                self.assertEqual([m.span() for m in meta_matches(src)],
                                 [m.span() for m in META.finditer(src)])


if __name__ == '__main__':
    unittest.main()
