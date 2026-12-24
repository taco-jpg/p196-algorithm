#!/usr/bin/env python3
"""Generate/check the complete research inventory. This is not a proof checker.

python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
"""
from __future__ import annotations
import argparse
import collections
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUTPUTS = ('docs/catalog/files.csv', 'docs/catalog/sources.json',
           'docs/catalog/projects.json', 'docs/catalog/archives.csv',
           'docs/catalog/duplicates.json', 'docs/catalog/summary.json',
           'docs/RESEARCH_INDEX.md', 'docs/DRAFT_INDEX.md', 'docs/FORMALIZATION_BACKLOG.md',
           'docs/FILE_INDEX.md', 'docs/ARCHIVE_CONTENTS.md')
GENERATED = set(OUTPUTS)
LABELS = ('LEAN-VERIFIED', 'PAPER PROOF', 'COMPUTED', 'UNDECIDED')

def git(*args):
    return subprocess.check_output(['git', '-C', str(ROOT), *args])

def module_path(module):
    return 'lean/' + module.replace('.', '/') + '.lean'

def load_registry():
    data = json.loads((ROOT / 'lean/registry.json').read_text())
    projects = dict(data['projects'])
    origins = {name: 'lean/registry.json' for name in projects}
    for path in sorted((ROOT / 'lean/registry.d').glob('*.json')):
        fragment = json.loads(path.read_text())
        if list(fragment) != [path.stem]:
            raise ValueError(f'{path}: fragment must contain its own project')
        for name, entry in fragment.items():
            if name in projects:
                raise ValueError(f'Duplicate registered project: {name}')
            projects[name] = entry
            origins[name] = path.relative_to(ROOT).as_posix()
    return projects, origins

def kind(path):
    p = Path(path)
    if path in GENERATED: return 'generated-index'
    if p.suffix == '.lean': return 'lean-source'
    if path.startswith('lean/registry'): return 'endpoint-registry'
    if path.endswith(('.zip', '.tgz', '.tar.gz', '.gz')): return 'archive'
    if path in ('lean/README.md', 'results/README.md', 'reports/README.md', 'calculation/README.md'): return 'project-guide'
    if '/' not in path and p.suffix == '.md': return 'project-guide'
    if path.startswith('results/') and p.suffix == '.md': return 'result-note'
    if p.suffix in ('.md', '.rst', '.tex', '.pdf'):
        if any(w in p.name.lower() for w in ('checkpoint', 'handoff', 'status', 'focus', 'morning', 'ledger')):
            return 'checkpoint-or-ledger'
        return 'report' if path.startswith('reports/') else 'research-document'
    if p.suffix in ('.py', '.sh', '.c', '.cpp', '.h', '.js', '.cu', '.in'):
        return 'verification-tool' if path.startswith('tools/') else 'computation-source'
    if path.startswith(('.github/', 'tools/')) or p.name in ('lakefile.toml', 'lean-toolchain', '.gitignore', '.gitattributes'):
        return 'project-configuration'
    if p.suffix in ('.html', '.htm'): return 'engine-or-web-document'
    return 'data-or-support'

def clean(text): return re.sub(r'\s+', ' ', str(text)).strip()
def escape(text): return clean(text).replace('|', '\\|')
def link(path, label=None): return f'[{escape(label or path)}](<../{path}>)'
def anchor(name): return re.sub(r'[^a-z0-9_-]', '', name.lower())
def project_link(name):
    page = 'DRAFT_INDEX.md' if name.startswith('Drafts.') else 'RESEARCH_INDEX.md'
    return f'[{name}]({page}#{anchor(name)})'
def json_text(value): return json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + '\n'
def csv_text(rows, fields):
    output = io.StringIO(newline='')
    writer = csv.DictWriter(output, fieldnames=fields, lineterminator='\n')
    writer.writeheader(); writer.writerows(rows)
    return output.getvalue()

def existing_coverage():
    """Use the existing maintained statement table, not a competing copy."""
    out = {}
    for line in (ROOT / 'reports/PaperProofCoverage.md').read_text().splitlines():
        if not line.startswith('| ['): continue
        cells = re.split(r'(?<!\\)\|', line)[1:-1]
        if len(cells) < 3: continue
        match = re.search(r'\]\(\.\./(results/[^)]+\.md)\)', cells[0])
        if match:
            out[match.group(1)] = {'assessment': clean(cells[1]), 'hints': clean(cells[2]),
                                  'evidence': 'reports/PaperProofCoverage.md'}
    return out

def scan_archives(paths, hashes):
    rows = []
    def add(archive, member, payload):
        digest = hashlib.sha256(payload).hexdigest()
        rows.append({'archive': archive, 'member': member, 'bytes': len(payload), 'sha256': digest,
                     'kind': 'lean-source' if member.endswith('.lean') else 'archive-material',
                     'identical_active_files': ';'.join(hashes.get(digest, [])),
                     'verification': 'frozen release; outside active lake build'})
    for path in paths:
        if path.endswith('.zip'):
            print(f'[archive] {path}', flush=True)
            with zipfile.ZipFile(ROOT / path) as z:
                for entry in sorted(z.infolist(), key=lambda e: e.filename):
                    if not entry.is_dir(): add(path, entry.filename, z.read(entry))
        elif path.endswith(('.tgz', '.tar.gz')):
            print(f'[archive] {path}', flush=True)
            # Stream tar members in storage order. Sorting before extraction
            # repeatedly rewinds gzip and can make an inventory quadratic.
            with tarfile.open(ROOT / path, 'r|gz') as archive:
                for entry in archive:
                    if entry.isfile():
                        with archive.extractfile(entry) as f: add(path, entry.name, f.read())
        elif path.endswith('.gz'):
            with gzip.open(ROOT / path, 'rb') as f: add(path, Path(path).name[:-3], f.read())
    return sorted(rows, key=lambda row: (row['archive'], row['member']))

def source_status(path, text, mapped, coverage, projects):
    labels = [label for label in LABELS if label in text]
    name = Path(path).stem
    assessment = coverage.get('assessment', '')
    if path.startswith(('docs/', 'tools/', '.github/')) or path in ('README.md', 'ARCHIVE.md', 'RESULTS.md', 'AGENTS.md', 'lean/README.md', 'results/README.md', 'reports/README.md', 'calculation/README.md'):
        return 'navigation-or-maintenance', labels
    if path == 'OPEN_PROBLEMS.md': return 'open-problems', labels
    if 'Unmapped' in assessment or 'Audited open' in assessment: return 'unformalized-or-unmatched', labels
    if '**Computed source**' in assessment: return 'computation-without-lean-mapping', labels
    if '**Cross-reference**' in assessment: return 'source-cross-reference', labels
    if assessment: return 'documented-formalized-subset', labels
    if name in projects and path.startswith('results/') and 'LEAN-VERIFIED' in labels:
        status = 'registered-draft' if projects[name].get('draft') else 'registered-result'
        if len(labels) > 1 or re.search(r'\b(conjecture|unproved|unproven|remaining|missing bridge|still open)\b', text, re.I):
            status += '-with-separate-claims'
        return status, labels
    if mapped: return 'linked-lean-coverage-needs-review', labels
    if labels == ['COMPUTED']: return 'computation-without-lean-mapping', labels
    if 'PAPER PROOF' in labels: return 'paper-without-lean-mapping', labels
    if 'UNDECIDED' in labels: return 'open-or-mixed-research', labels
    if path.startswith(('reports/', 'results/', 'calculation/', 'sprint/', 'chain_hunt_')):
        return 'unclassified-research-needs-review', labels
    return 'navigation-or-maintenance', labels

def inventory():
    projects, origins = load_registry()
    print(f'[registry] {len(projects)} groups', flush=True)
    listed = set(git('ls-files', '--cached', '--others', '--exclude-standard', '-z').decode().split('\0')) - {''}
    paths = sorted({p for p in listed if (ROOT / p).is_file()} | GENERATED)
    print(f'[files] {len(paths)} paths', flush=True)
    hashes = collections.defaultdict(list)
    files, texts = [], {}
    owners = collections.defaultdict(list)
    for name, entry in projects.items():
        for module in entry['modules']: owners[module].append(name)
        for module in entry['modules'] + entry['roots']:
            if not (ROOT / module_path(module)).is_file(): raise ValueError(f'{name}: missing {module}')
    active = {p for p in paths if p.endswith('.lean')}
    registered = {module_path(m) for m in owners}
    if active != registered:
        raise ValueError(f'Lean registry mismatch: unregistered={sorted(active-registered)}, missing={sorted(registered-active)}')
    for i, path in enumerate(paths):
        if i % 2000 == 0: print(f'[files] hashing {i}/{len(paths)}', flush=True)
        row = {'path': path, 'kind': kind(path), 'bytes': '', 'sha256': '', 'registered_projects': ''}
        if path not in GENERATED:
            raw = (ROOT / path).read_bytes()
            row.update(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())
            hashes[row['sha256']].append(path)
            if path.endswith(('.md', '.rst', '.tex')): texts[path] = raw.decode('utf-8')
            if path.endswith('.lean'):
                row['registered_projects'] = ';'.join(sorted(owners.get(path[5:-5].replace('/', '.'), [])))
        files.append(row)
    coverage = existing_coverage()
    print(f'[sources] {len(texts)} text documents; {len(coverage)} existing assessments', flush=True)
    pattern = re.compile(r'\b(?:Drafts\.)?[A-Za-z][A-Za-z0-9_]*\b')
    sources = []
    for path, text in sorted(texts.items()):
        assessed = coverage.get(path, {})
        mapped = set(pattern.findall(text + ' ' + assessed.get('assessment', '') + ' ' + assessed.get('hints', ''))) & projects.keys()
        if Path(path).stem in projects: mapped.add(Path(path).stem)
        status, labels = source_status(path, text, mapped, assessed, projects)
        heading = re.search(r'^#{1,3}\s+(.+)', text, re.M)
        sources.append({'path': path, 'title': heading.group(1).strip() if heading else Path(path).stem,
                        'status': status, 'author_labels': labels, 'candidate_projects': sorted(mapped),
                        'coverage_assessment': assessed,
                        'failure_or_correction_mentioned': bool(re.search(r'\b(refuted|counterexample|incorrect|failed|unsound|superseded|historical)\b', text, re.I)),
                        'open_obligation_mentioned': bool(re.search(r'\b(conjecture|unproved|unproven|remaining|missing bridge|still open)\b', text, re.I))})
    project_rows = []
    for name, entry in sorted(projects.items()):
        project_rows.append({'name': name, 'registry': origins[name], 'title': entry.get('title') or name,
                             'scope': entry['scope'], 'draft': bool(entry.get('draft')),
                             'status': 'registered-draft' if entry.get('draft') else 'registered-result',
                             'roots': entry['roots'], 'modules': entry['modules'], 'endpoints': entry['endpoints'],
                             'endpoint_modules': entry.get('endpoint_modules', {}), 'claims': entry.get('claims', []),
                             'related_sources': [s['path'] for s in sources if name in s['candidate_projects'] and s['status'] != 'navigation-or-maintenance']})
    print('[archives] inventorying compressed members', flush=True)
    archives = scan_archives(paths, hashes)
    duplicates = [{'sha256': d, 'canonical': sorted(v, key=lambda x: (x.count('/'), x))[0], 'paths': sorted(v)}
                  for d, v in sorted(hashes.items()) if len(v) > 1]
    backlog = [s for s in sources if s['status'] not in ('registered-result', 'registered-draft', 'navigation-or-maintenance')]
    summary = {'schema': 1, 'source_files': len(paths)-len(GENERATED), 'generated_indexes': len(GENERATED),
               'all_accounted_files': len(paths), 'active_lean_modules': len(active),
               'registered_projects': len(projects), 'registered_draft_projects': sum(bool(p.get('draft')) for p in projects.values()),
               'endpoint_registrations_including_shared': sum(len(p['endpoints']) for p in projects.values()),
               'unique_endpoint_names': len({e for p in projects.values() for e in p['endpoints']}),
               'source_documents': len(sources), 'source_review_queue': len(backlog),
               'source_status_counts': dict(sorted(collections.Counter(s['status'] for s in sources).items())),
               'file_kind_counts': dict(sorted(collections.Counter(f['kind'] for f in files).items())),
               'archive_files': len({a['archive'] for a in archives}), 'archive_members': len(archives),
               'archive_lean_members': sum(a['kind'] == 'lean-source' for a in archives),
               'exact_duplicate_groups': len(duplicates),
               'counting_note': 'Files, groups and endpoint registrations are not counts of distinct proved theorems.',
               'verification_note': 'Inventory is not a Lean verification; see docs/VERIFICATION.md.'}
    return files, project_rows, sources, backlog, archives, duplicates, summary

def render():
    files, projects, sources, backlog, archives, duplicates, summary = inventory()
    outputs = {
        'docs/catalog/files.csv': csv_text(files, ['path', 'kind', 'bytes', 'sha256', 'registered_projects']),
        'docs/catalog/sources.json': json_text(sources),
        'docs/catalog/projects.json': json_text(projects),
        'docs/catalog/archives.csv': csv_text(archives, ['archive', 'member', 'bytes', 'sha256', 'kind', 'identical_active_files', 'verification']),
        'docs/catalog/duplicates.json': json_text(duplicates),
        'docs/catalog/summary.json': json_text(summary),
    }
    header = '<!-- Generated by tools/research_catalog.py. Edit source documents, then run --write. -->\n'
    lines = [header, '# Research index\n',
             '[Start here](RESEARCH_GUIDE.md) · [Current state](CURRENT_STATE.md) · [Formalization backlog](FORMALIZATION_BACKLOG.md) · [Every file](FILE_INDEX.md) · [Verification](VERIFICATION.md)\n',
             f'{len(projects):,} registered groups; {summary["active_lean_modules"]:,} distinct active Lean modules; '
             f'{summary["endpoint_registrations_including_shared"]:,} endpoint registrations, including shared endpoints. '
             f'{summary["registered_draft_projects"]} groups are explicitly marked as drafts. These are different units, not counts of distinct theorems.\n',
             'Each group appears once. The registry scope and exact endpoints define its formalized result. Mention in a paper does not establish coverage of the whole paper. Build evidence is recorded separately in [VERIFICATION.md](VERIFICATION.md).\n']
    draft_lines = [header, '# Registered draft index\n',
                   '[Active research index](RESEARCH_INDEX.md) · [Formalization backlog](FORMALIZATION_BACKLOG.md) · [Verification](VERIFICATION.md)\n',
                   'These groups are explicitly marked as drafts in the registry. Their declarations are in the active build, but scientific review status remains distinct. The exact scope and endpoint contracts are preserved.\n']
    lines.append('The [draft groups](DRAFT_INDEX.md) have their own page. The linked registry and [projects.json](catalog/projects.json) contain every exact endpoint without repeating thousands of declaration names here.\n')
    for p in projects:
        section = [f'## {p["name"]}\n', f'**{p["status"]}** — {escape(p["title"])}\n', p['scope'] + '\n',
                  f'**Endpoint registry:** {link(p["registry"])}. **Modules:** {len(p["modules"])}. **Endpoint registrations:** {len(p["endpoints"])}.\n',
                  '**Root modules:** ' + ', '.join(link(module_path(m), m) for m in p['roots']) + '.\n']
        own = [s for s in p['related_sources'] if Path(s).stem == p['name']]
        if own: section.append('**Result documentation:** ' + ', '.join(link(s) for s in own) + '.\n')
        (draft_lines if p['draft'] else lines).extend(section)
    outputs['docs/RESEARCH_INDEX.md'] = '\n'.join(lines)
    outputs['docs/DRAFT_INDEX.md'] = '\n'.join(draft_lines)
    lines = [header, '# Formalization backlog and coverage review\n',
             '[Current state](CURRENT_STATE.md) · [Registered results](RESEARCH_INDEX.md) · [All source records](catalog/sources.json)\n',
             'Centralized queue for unformalized claims, partial formalizations, computations, conjectures, failed approaches and sources whose exact coverage needs review. **A source in this list is not necessarily an unproved theorem.** Multiple documents can describe one result.\n',
             'The existing [statement-level paper audit](../reports/PaperProofCoverage.md), [legacy audit](../reports/PaperProofLegacyAudit.md), [recent audit](../reports/PaperProofRecentAudit.md), and [automaton audit](../reports/PaperProofAutomatonAudit.md) remain the detailed comparisons. Their assessment text is reused here. Candidate Lean groups are navigation aids; a textual mention is not semantic coverage.\n',
             f'**Coverage:** {len(sources):,} text research/guide documents classified; {len(backlog):,} source records in the review queue. Frozen archives contain {summary["archive_lean_members"]:,} Lean members outside the active build; see [archive contents](ARCHIVE_CONTENTS.md). Earlier excluded drafts remain in [ARCHIVE.md](../ARCHIVE.md).\n',
             '## Status meanings\n',
             '| Status | Meaning |\n| --- | --- |\n| unformalized-or-unmatched | Statement audit leaves the source unmatched/open. |\n| documented-formalized-subset | Audit identifies covered subsets; its assessment preserves remaining claims. |\n| registered-result-with-separate-claims | Exact registered endpoints exist, but the note also discusses computed, open or other remaining claims. |\n| source-cross-reference | Status/citation note; track its underlying sources rather than inventing another theorem. |\n| linked-lean-coverage-needs-review | Lean project mentioned; whole-source coverage not established. |\n| paper-without-lean-mapping | Paper proof with no registered counterpart located. |\n| computation-without-lean-mapping | Computation with no registered Lean correspondence located. |\n| open-or-mixed-research / open-problems | Open claims or mixed-status research. |\n| unclassified-research-needs-review | Preserved research needing claim-level classification. |\n',
             '## Source queue\n',
             '| Source | Coverage status | Existing assessment / next obligation | Candidate Lean groups |\n| --- | --- | --- | --- |']
    for s in backlog:
        assessment = s['coverage_assessment'].get('assessment', 'Compare exact claims with registered endpoints; retain computation, conjecture and failure scope separately.')
        candidates = ', '.join(project_link(n) for n in s['candidate_projects']) or 'No registered counterpart located'
        lines.append(f'| {link(s["path"])} | {s["status"]} | {escape(assessment)} | {candidates} |')
    outputs['docs/FORMALIZATION_BACKLOG.md'] = '\n'.join(lines) + '\n'
    outputs = render_file_indexes(outputs, header, summary, archives, duplicates)
    for path in outputs:
        if path.endswith('.md'):
            outputs[path] = '\n'.join(line.rstrip() for line in outputs[path].splitlines()).rstrip() + '\n'
    return outputs, summary

def render_file_indexes(outputs, header, summary, archives, duplicates):
    lines = [header, '# Complete file inventory\n',
             f'Every current source file is listed in [files.csv](catalog/files.csv): **{summary["source_files"]:,} source files** plus **{len(GENERATED)} generated indexes**. Each nongenerated file has its byte size, SHA-256, category and registered Lean ownership. Generated indexes have blank hashes to avoid self-reference.\n',
             'Use [projects.json](catalog/projects.json) for endpoints and modules, [sources.json](catalog/sources.json) for paper/checkpoint coverage, and [archives.csv](catalog/archives.csv) for every compressed member. Tracked and new nonignored files are covered. Ignored build products and Git object history are outside the working-tree inventory; historical refs are recorded in [ARCHIVE.md](../ARCHIVE.md).\n',
             '## By material type\n', '| Material | Files |\n| --- | ---: |']
    lines += [f'| {k} | {v:,} |' for k, v in summary['file_kind_counts'].items()]
    lines += ['\n## Directory responsibilities\n',
              '| Directory | Responsibility |\n| --- | --- |\n| `lean/P196/` | Active formalizations, shared foundations and explicitly marked drafts. |\n| `lean/registry.json`, `lean/registry.d/` | Exact endpoint contracts, used to generate the result index. |\n| `results/` | Short result notes with scope and evidence labels. |\n| `reports/` | Paper proofs, longer arguments, audits and research reports. |\n| `calculation/` | Reproduction code, compact results, data and frozen releases. |\n| `sprint/` | Preserved sprint research with its original relative paths. |\n| `docs/` | Navigation, current checkpoint, inventories and historical coordination. |\n| `tools/` | Lean verification and repository consistency checks. |\n',
              '## Exact duplicates and shared results\n',
              f'[duplicates.json](catalog/duplicates.json) groups {len(duplicates)} sets of byte-identical files with a canonical navigation target. Independent controls and historical snapshots retain their provenance. Registered groups appear once in [RESEARCH_INDEX.md](RESEARCH_INDEX.md); shared modules and endpoints are not presented as new mathematics.\n',
              '## Maintenance\n', '```bash\npython3 tools/research_catalog.py --write\npython3 tools/research_catalog.py --check\npython3 tools/verify.py --changed\n```\n',
              'Regenerate after adding, moving or changing source files. The check rejects stale indexes, missing registered modules and any active Lean file omitted from the registry. It does not certify mathematical prose.\n']
    outputs['docs/FILE_INDEX.md'] = '\n'.join(lines)
    by_archive = collections.defaultdict(list)
    for row in archives: by_archive[row['archive']].append(row)
    lines = [header, '# Frozen archive contents\n',
             f'The repository contains **{len(by_archive)} compressed files** with **{len(archives):,} file members**, including **{summary["archive_lean_members"]:,} Lean sources**. All members are indexed in [archives.csv](catalog/archives.csv), with hashes and exact matches to active files. The catalog does not execute or rewrite archives.\n',
             '**Verification boundary:** frozen historical releases are not imports of the current Lake project. Their original verification claims are provenance, not a fresh compilation result. Promotion to an active result requires registered modules, restored dependencies and the current verifier. An active-source build must not be described as checking every archived source.\n',
             'Pre-consolidation tags and obsolete/failed drafts are described in [ARCHIVE.md](../ARCHIVE.md).\n',
             '| Archive | Members | Lean members | Uncompressed bytes |\n| --- | ---: | ---: | ---: |']
    for path, entries in sorted(by_archive.items()):
        lines.append(f'| {link(path)} | {len(entries):,} | {sum(e["kind"] == "lean-source" for e in entries):,} | {sum(e["bytes"] for e in entries):,} |')
    lines += ['\n## Reading the offline math package\n',
              '`math_v7.zip` preserves its own historical README and build recipe. Its members already begin with `math_v7/`; extract once to a parent directory, rather than adding a second `math_v7` path. The package reports approximately 9 GB for some files, above the active repository\'s 8 GB per-file policy. Its offline validation is not current CI evidence.\n',
              '```bash\nmkdir -p /tmp/p196-offline\npython3 -m zipfile -e calculation/math_v7.zip /tmp/p196-offline\n```\n',
              'Consult the extracted package README before any build. A historical grep of axiom output does not replace the active verifier\'s explicit endpoint whitelist and kernel replay.\n']
    outputs['docs/ARCHIVE_CONTENTS.md'] = '\n'.join(lines) + '\n'
    return outputs

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    outputs, summary = render()
    stale = []
    for name, text in outputs.items():
        path = ROOT / name
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding='utf-8')
        elif not path.is_file() or path.read_text(encoding='utf-8') != text: stale.append(name)
    if stale:
        raise SystemExit('Stale indexes; run python3 tools/research_catalog.py --write:\n' + '\n'.join(stale))
    print(('Wrote' if args.write else 'Verified') + f' {len(outputs)} indexes: {summary["all_accounted_files"]:,} files; '
          f'{summary["registered_projects"]} registered groups; {summary["active_lean_modules"]:,} active Lean modules; '
          f'{summary["archive_members"]:,} archive members.')

if __name__ == '__main__': main()
