"""Boundary tests for static navigation and provenance reference checks."""
from pathlib import Path
import contextlib
import hashlib
import io
import json
import tempfile
import unittest
from unittest import mock
import zipfile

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
        text = ('Source: https://example.org/paper.\n[Paper](https://example.org/(paper))\n`https://example.org/code`'
                '\n**[Issue](https://example.org/issue).**\n[Root](https://example.org/path_):')
        self.assertEqual([u for _, u, _ in references.destinations(text)],
                         ['https://example.org/paper', 'https://example.org/(paper)', 'https://example.org/code',
                          'https://example.org/issue', 'https://example.org/path_'])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'README.md').write_text(text)
            report = references.check(root)
            self.assertEqual({row['url'] for row in report['external_urls']},
                             {'https://example.org/paper', 'https://example.org/(paper)', 'https://example.org/code',
                              'https://example.org/issue', 'https://example.org/path_'})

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

    def test_tex_keys_and_archived_local_references_keep_their_scope(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'paper.tex').write_text(
                r'\bibitem{known} Source. \cite{known} \cite{missing}' + '\n'
                + r'\label{claim} \ref{claim} \ref{absent}' + '\n')
            with zipfile.ZipFile(root / 'release.zip', 'w') as archive:
                archive.writestr('release/README.md', '# Release\n[Source](source.txt)\n[Missing](lost.txt)\n')
                archive.writestr('release/source.txt', 'Original release bytes.\n')
            report = references.check(root)
            self.assertEqual({row['target'] for row in report['errors']}, {'missing', 'absent', 'lost.txt'})
            self.assertEqual(report['status_counts']['archive-resolved'], 1)
            self.assertEqual(report['archived_document_count'], 1)

    def test_historical_disposition_is_source_scoped_and_cli_rejects_unresolved_literals(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'docs').mkdir()
            (root / 'one.md').write_text('Historical output: `results/old.json`\n')
            (root / 'two.md').write_text('Unexplained output: `results/old.json`\n')
            (root / 'docs/REFERENCE_DISPOSITIONS.json').write_text(json.dumps({'references': [{
                'id': 'old-output', 'source': 'one.md', 'initial_reference': 'results/old.json',
                'disposition': 'historical_output_not_committed', 'explanation': 'Original run output is unavailable.'
            }]}))
            report = references.check(root)
            self.assertEqual(report['status_counts']['documented-unavailable'], 1)
            self.assertEqual([row['source'] for row in report['unresolved_literal_paths']], ['two.md'])
            self.assertEqual(report['active_failure_count'], 1)
            with mock.patch('sys.argv', ['check_references.py', '--root', str(root), '--check']):
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(references.main(), 1)

    def test_plain_text_records_include_explicit_links_and_repository_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for folder in ('docs', 'tools', 'lean/P196'):
                (root / folder).mkdir(parents=True)
            (root / 'docs/guide.md').write_text('# Claim\n')
            (root / 'tools/reproduce.py').write_text('# Existing reproduction source.\n')
            (root / 'lean/P196/Actual.lean').write_text('theorem actual : True := True.intro\n')
            (root / 'notes.txt').write_text(
                '[Guide](docs/guide.md#claim)\n'
                'Run tools/reproduce.py.\n'
                'tools/reproduce.py:NOTICE saved diagnostic output\n'
                'Formalization: `lean/P196/Actual.lean`.\n'
                'Source: https://example.org/results/remote.json\n'
                'Numerical notation: q[R](x), q[R](1-b), [0](1/2).\n')
            report = references.check(root)
            self.assertEqual(report['errors'], [])
            self.assertEqual(report['unresolved_literal_paths'], [])
            self.assertEqual(report['plain_text_files'], 1)
            self.assertEqual({row['resolved'] for row in report['references'] if row['status'] == 'resolved'},
                             {'docs/guide.md', 'tools/reproduce.py', 'lean/P196/Actual.lean'})
            self.assertEqual([row['url'] for row in report['external_urls']],
                             ['https://example.org/results/remote.json'])

    def test_plain_text_missing_references_fail_without_parsing_binary_or_csv_data(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'notes.txt').write_text(
                '[Line](numbers.txt#L1) [Bad heading](numbers.txt#heading)\n'
                '[Missing](missing.md)\n'
                'Historical output: results/not-retained.json\n'
                'Numerical notation: q[R](x), [0](1/2).\n')
            (root / 'numbers.txt').write_text('1 2 3\n')
            (root / 'binary.txt').write_bytes(b'\0[not prose](binary-missing.md)\n')
            (root / 'legacy.txt').write_bytes(b'\xff[not UTF-8](encoding-missing.md)\n')
            (root / 'data.csv').write_text('value\n"[not prose](csv-missing.md)"\n')
            report = references.check(root)
            self.assertEqual({row['target'] for row in report['errors']},
                             {'numbers.txt#heading', 'missing.md'})
            self.assertEqual([row['path'] for row in report['unresolved_literal_paths']],
                             ['results/not-retained.json'])
            self.assertEqual(report['plain_text_files'], 2)
            self.assertEqual({row['path'] for row in report['skipped_prose_files']},
                             {'binary.txt', 'legacy.txt'})
            self.assertEqual(report['active_failure_count'], 3)

    def test_conditional_output_disposition_requires_unchanged_producer_evidence(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'docs').mkdir()
            producer = root / 'producer.py'
            producer.write_text('# A conditional output producer.\n')
            (root / 'notes.txt').write_text('Conditional output: results/FOUND.jsonl\n')
            (root / 'docs/REFERENCE_DISPOSITIONS.json').write_text(json.dumps({'references': [{
                'id': 'conditional-output', 'source': 'notes.txt',
                'initial_reference': 'results/FOUND.jsonl',
                'disposition': 'conditional_generated_output',
                'supporting_files': [{'path': 'producer.py', 'sha256': hashlib.sha256(producer.read_bytes()).hexdigest()}],
                'explanation': 'This output exists only after the documented success condition.'
            }]}))
            report = references.check(root)
            self.assertEqual(report['status_counts']['conditional-output'], 1)
            self.assertEqual(report['active_failure_count'], 0)
            self.assertFalse((root / 'results/FOUND.jsonl').exists())
            producer.write_text('# The reviewed producer changed.\n')
            report = references.check(root)
            self.assertEqual(report['active_failure_count'], 1)
            self.assertEqual(report['errors'][0]['target'], 'results/FOUND.jsonl')

    def test_research_paths_and_colon_labeled_branches_keep_distinct_roles(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'research/topic').mkdir(parents=True)
            (root / 'research/topic/CHECKPOINT.md').write_text('# Retained checkpoint\n')
            (root / 'README.md').write_text(
                'Checkpoint: `research/topic/CHECKPOINT.md`\n'
                'Research branch: `research/historical-topic`\n'
                'Missing input: `research/missing.txt`\n')
            (root / 'notes.txt').write_text(
                'Input: research/topic/CHECKPOINT.md\n'
                'Branch: research/another-historical-topic\n')
            report = references.check(root)
            self.assertEqual(report['errors'], [])
            self.assertEqual(report['status_counts']['historical-git-ref'], 2)
            self.assertEqual(report['status_counts']['resolved'], 2)
            self.assertEqual([row['path'] for row in report['unresolved_literal_paths']],
                             ['research/missing.txt'])
            self.assertEqual(report['active_failure_count'], 1)

    def checkpoint_reference_fixture(self, root):
        ledger = Path(references.__file__).resolve().parents[1] / 'docs/REFERENCE_DISPOSITIONS.json'
        rows = [row for row in json.loads(ledger.read_text())['references']
                if row['id'].startswith('REF-SEROTINE11-FIVE-README-')
                or row['id'] == 'REF-SEROTINE10-NINE-RUN-PROFILES-RETAINED']
        self.assertEqual(len(rows), 8)
        expected = {'verification/checked-five-module-manifest.json'} | {
            'P196/Direct196Nongrowth/' + name + '.lean.txt'
            for name in ('Actual', 'FirstHitReduction', 'LastGrowthWindow',
                         'GlobalFrontier', 'ProfiledFrontier', 'ActualFour')}
        self.assertEqual({row['initial_reference'] for row in rows
                          if row['id'].startswith('REF-SEROTINE11-')}, expected)
        documents = {}
        for row in rows:
            target = root / row['resolved_path']
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text('Retained reference fixture.\n')
            literal = row['id'].startswith('REF-SEROTINE10-')
            target_text = row['initial_reference']
            documents.setdefault(row['source'], []).append(
                '`' + target_text + '`\n' if literal else '[Original](' + target_text + ')\n')
        for name, lines in documents.items():
            source = root / name
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text(''.join(lines))
        return rows, {name: (root / name).read_bytes() for name in documents}

    def test_checkpoint_context_mappings_require_every_retained_target(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            rows, original_documents = self.checkpoint_reference_fixture(root)
            self.assertEqual(references.check(root)['active_failure_count'], 8)
            (root / 'docs').mkdir()
            (root / 'docs/REFERENCE_DISPOSITIONS.json').write_text(json.dumps({'references': rows}))
            report = references.check(root)
            self.assertEqual(report['active_failure_count'], 0)
            self.assertEqual(report['status_counts']['historical-path-mapped'], 8)
            self.assertEqual({row['resolved'] for row in report['references']},
                             {row['resolved_path'] for row in rows})
            for row in rows:
                with self.subTest(target=row['resolved_path']):
                    target = root / row['resolved_path']
                    original = target.read_bytes()
                    try:
                        target.unlink()
                        self.assertEqual(references.check(root)['active_failure_count'], 1)
                    finally:
                        target.write_bytes(original)
            self.assertEqual({name: (root / name).read_bytes() for name in original_documents},
                             original_documents)

    def test_checkpoint_context_mappings_do_not_exempt_other_documents(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            rows, _ = self.checkpoint_reference_fixture(root)
            (root / 'docs').mkdir()
            (root / 'docs/REFERENCE_DISPOSITIONS.json').write_text(json.dumps({'references': rows}))
            retained = next(row for row in rows if row['id'].startswith('REF-SEROTINE10-'))
            (root / 'unrelated.md').write_text(
                '[Unmapped](verification/checked-five-module-manifest.json)\n'
                + '`' + retained['initial_reference'] + '`\n')
            report = references.check(root)
            self.assertEqual(report['status_counts']['historical-path-mapped'], 8)
            self.assertEqual(report['active_failure_count'], 2)
            self.assertEqual({row['source'] for row in report['errors']}, {'unrelated.md'})
            self.assertEqual({row['source'] for row in report['unresolved_literal_paths']}, {'unrelated.md'})

    def test_later_html_redirect_does_not_certify_the_old_pdf(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'docs/audit').mkdir(parents=True)
            url = 'https://example.org/source.pdf'
            (root / 'README.md').write_text(f'[Historical PDF]({url})\n')
            (root / 'docs/audit/external_link_checks.json').write_text(json.dumps({
                'checked_date': '2026-12-23', 'checks': [{'url': url, 'status': 'tool-inaccessible'}]
            }))
            (root / 'docs/audit/external_citations.json').write_text(json.dumps({
                'checked_on': '2026-12-23', 'checks': [{'url': url, 'status': 200, 'content_type': 'text/html'}]
            }))
            report = references.check(root)
            self.assertEqual(report['references'][0]['recorded_online_status'], 'redirect-is-not-cited-pdf')


if __name__ == '__main__': unittest.main()
