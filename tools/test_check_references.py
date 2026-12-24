"""Boundary tests for static navigation and provenance reference checks."""
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import check_references as references
import research_catalog as catalog


class ReferenceTests(unittest.TestCase):
    def test_code_math_and_valid_indented_list_links(self):
        text = ('[real](chapter_(one).md)\n`[example](missing.md)`\n'
                '```markdown\n[example](also-missing.md)\n```\n'
                '\\([A\\ I](z,s)=b\\) and $q[R](x)$\n\n'
                '    q[R](1-b)\n\n- A list item\n\n    [continuation](list.md)\n')
        self.assertEqual({u for _, u, _ in references.destinations(text)}, {'chapter_(one).md', 'list.md'})

    def test_bare_and_inline_urls_are_deduplicated(self):
        text = 'Source: https://example.org/paper.\n[Paper](https://example.org/(paper))\n`https://example.org/code`'
        self.assertEqual([u for _, u, _ in references.destinations(text)],
                         ['https://example.org/paper', 'https://example.org/(paper)', 'https://example.org/code'])

    def test_inline_punctuation_does_not_create_phantom_external_urls(self):
        text = ('[Root](https://example.org/root): '
                '**[Issue](https://example.org/issue).**\n'
                '[Paper](https://example.org/(paper)):\n'
                'Bare: https://example.org/x:y\n'
                '`https://example.org/code`')
        self.assertEqual([url for _, url, _ in references.destinations(text)],
                         ['https://example.org/issue', 'https://example.org/root',
                          'https://example.org/(paper)', 'https://example.org/x:y',
                          'https://example.org/code'])

    def test_dotted_registry_keys_use_actual_heading_slug(self):
        for key in ('Drafts.Agent100GroupIIOverflowSharpness', 'Sprint.Agent05', 'Word_With_Underscores'):
            self.assertIn(catalog.anchor(key), references.heading_anchors('## ' + key))
        self.assertEqual(references.heading_anchors('# Result\n## Result\n'), {'result', 'result-1'})

    def test_html_examples_in_scripts_are_not_live_links(self):
        text = '<a href="paper.html#claim">Proof</a><script>const sample = \'<a href="missing.html">\';</script><h2 id="claim">Claim</h2>'
        parsed = references.html_references(text)
        self.assertEqual(parsed.links, [(1, 'paper.html#claim', 'html-href')])
        self.assertEqual(parsed.anchors, {'claim'})

    def test_live_main_links_and_both_literal_path_resolutions(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / 'sprint/agent-05/REPORT.md'
            source.parent.mkdir(parents=True)
            (source.parent / 'tools').mkdir()
            (source.parent / 'tools/delays.cpp').write_text('// reproduction source\n')
            target = root / 'lean/P196/Actual.lean'
            target.parent.mkdir(parents=True)
            target.write_text('theorem actual : True := True.intro\n')
            source.write_text('[actual](https://github.com/taco-jpg/p196-algorithm/blob/main/lean/P196/Actual.lean#L1)\n'
                              '`tools/delays.cpp` and `lean/P196/Actual.lean` and `lean/P196/Historical.lean`\n'
                              'https://example.org/source\n')
            with mock.patch.object(references, 'markdown_files', return_value=[source]): report = references.check(root)
            self.assertEqual(report['errors'], [])
            self.assertEqual(report['local_links'], 1)
            self.assertEqual(report['resolved_literal_paths'], 2)
            self.assertEqual([p['path'] for p in report['unresolved_literal_paths']], ['lean/P196/Historical.lean'])
            self.assertEqual(report['external_links_not_network_checked'], 1)

    def test_missing_paths_fragments_and_nonportable_links_are_errors(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / 'README.md'; target = root / 'paper.md'
            source.write_text('[missing](missing.md) [fragment](paper.md#no) [escape](../outside.md) [file](file:///tmp/private)\n')
            target.write_text('# Yes\n')
            with mock.patch.object(references, 'markdown_files', return_value=[source, target]): report = references.check(root)
            self.assertEqual({row['problem'] for row in report['errors']},
                             {'missing path', 'missing document heading/id', 'path escapes repository', 'nonportable file URI'})


if __name__ == '__main__': unittest.main()
