#!/usr/bin/env python3
"""Generate/check the complete research inventory. This is not a proof checker.

python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
"""
from __future__ import annotations
import argparse
import bz2
import collections
from concurrent.futures import ThreadPoolExecutor
import csv
import gzip
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import re
import stat
import subprocess
import tarfile
import tempfile
import zipfile

import lean_source
import source_coverage

ROOT = Path(__file__).resolve().parents[1]
OUTPUTS = ('docs/catalog/files.csv', 'docs/catalog/sources.json',
           'docs/catalog/projects.json', 'docs/catalog/archives.csv.gz',
           'docs/catalog/duplicates.json', 'docs/catalog/summary.json',
           'docs/RESEARCH_INDEX.md', 'docs/DRAFT_INDEX.md', 'docs/FORMALIZATION_BACKLOG.md',
           'docs/FILE_INDEX.md', 'docs/ARCHIVE_CONTENTS.md', 'docs/COMPUTATION_INDEX.md')
GENERATED = set(OUTPUTS)
OBSOLETE_OUTPUTS = {'docs/catalog/archives.csv'}
# Plain-source checkpoints and saved audit programs remain fully inventoried.
# They can be incomplete and are not active Lake modules. Other locations still
# require registry coverage; this list cannot exempt anything under lean/P196.
INACTIVE_LEAN_ROOTS = (
    'research/checkpoints/',
    'calculation/x07_adaptive_collision/pending/',
    'calculation/x07_adaptive_collision/verification/',
)
LABELS = ('LEAN-VERIFIED', 'PAPER PROOF', 'COMPUTED', 'UNDECIDED')
TEXT_SUFFIXES = ('.md', '.rst', '.tex', '.txt')
OPEN_OBLIGATION = re.compile(
    r'\b(conjecture|unproved|unproven|remaining|missing bridge|still open|'
    r'unresolved|undecided|not (?:yet )?(?:proved|proven|formalized))\b', re.I)
NAVIGATION_SOURCES = {
    'README.md', 'ARCHIVE.md', 'RESULTS.md', 'AGENTS.md', 'lean/README.md',
    'results/README.md', 'reports/README.md', 'calculation/README.md',
    'docs/README.md', 'docs/CURRENT_STATE.md', 'docs/RESEARCH_GUIDE.md',
    'docs/VERIFICATION.md', 'docs/ARCHIVE_VERIFICATION.md', 'docs/REFERENCE_AUDIT.md',
    'docs/history/AGENTS_2026-10-29.md', 'docs/MAINTENANCE.md',
    'docs/audit/README.md', 'docs/audit/ARCHIVED_LEAN.md',
    'docs/audit/ORGANIZATION_2026-12-23.md',
}
HISTORICAL_RESEARCH_SOURCES = {
    'docs/FOCUS_SWARM.md', 'docs/MORNING_REPORT_T.md', 'docs/GAP_MAP.md',
    'docs/LEMMA_GRAPH.md', 'docs/EPOCH_INVARIANTS.md', 'docs/CERT_SPEC_Q01.md',
    'docs/CELL_LEDGER.md', 'docs/LITERATURE_tools.md',
}
ARCHIVE_SUFFIXES = ('.zip', '.whl', '.jar', '.tgz', '.tar.gz', '.tbz', '.tbz2', '.tar.bz2',
                    '.txz', '.tar.xz', '.tar', '.gz', '.bz2', '.xz')
FILE_FIELDS = ['path', 'kind', 'entry_type', 'bytes', 'sha256', 'registered_projects', 'imports']
ARCHIVE_FIELDS = ['archive', 'archive_sha256', 'container', 'member', 'occurrence', 'member_id',
                  'entry_type', 'bytes', 'sha256', 'kind', 'link_target', 'imports',
                  'identical_active_files', 'verification']
BACKLOG_STATUS_TITLES = {
    'paper-without-lean-mapping': 'Paper proofs without a Lean mapping',
    'unformalized-or-unmatched': 'Claims left unmatched or open by statement audits',
    'documented-formalized-subset': 'Documented formalized subsets',
    'registered-result-with-separate-claims': 'Registered results with additional claims',
    'registered-draft-with-separate-claims': 'Registered drafts with additional claims',
    'linked-lean-coverage-needs-review': 'Sources with Lean links that still need review',
    'computation-without-lean-mapping': 'Computations without a Lean mapping',
    'open-problems': 'Open problems',
    'open-or-mixed-research': 'Open or mixed research',
    'corrected-source-do-not-formalize-original': 'Corrected or refuted original claims',
    'unclassified-research-needs-review': 'Sources needing an initial review of their claims',
    'source-cross-reference': 'Cross-reference notes',
    'historical-research-record': 'Historical research records',
    'plain-text-records': 'Plain-text data and historical records',
}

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

def inactive_lean_source(path):
    return path.endswith('.lean') and path.startswith(INACTIVE_LEAN_ROOTS)

def kind(path):
    p = Path(path)
    if path in GENERATED: return 'generated-index'
    if p.suffix == '.lean':
        return 'inactive-lean-source' if inactive_lean_source(path) else 'lean-source'
    if path.endswith('.lean.in'): return 'lean-source-template'
    if path.startswith('lean/registry'): return 'endpoint-registry'
    if path.lower().endswith(ARCHIVE_SUFFIXES): return 'archive'
    if path in ('lean/README.md', 'results/README.md', 'reports/README.md', 'calculation/README.md'): return 'project-guide'
    if '/' not in path and p.suffix == '.md': return 'project-guide'
    if path.startswith('results/') and p.suffix == '.md': return 'result-note'
    if p.suffix == '.txt': return 'plain-text-record'
    if p.suffix == '.pdf': return 'figure-export' if 'figs' in p.parts else 'paper-export'
    if p.suffix in ('.md', '.rst', '.tex', '.pdf'):
        if any(w in p.name.lower() for w in ('checkpoint', 'handoff', 'status', 'focus', 'morning', 'ledger')):
            return 'checkpoint-or-ledger'
        return 'report' if path.startswith('reports/') else 'research-document'
    if p.suffix in ('.py', '.sh', '.c', '.cpp', '.h', '.js', '.mjs', '.cu'):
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

def group_backlog(backlog, group_plain_text=False):
    """Partition existing source statuses without changing any classification."""
    grouped, seen = collections.defaultdict(list), set()
    for source in backlog:
        if source['path'] in seen:
            raise ValueError(f'Duplicate source in formalization queue: {source["path"]}')
        seen.add(source['path'])
        status = ('plain-text-records' if group_plain_text and source.get('record_kind') == 'plain-text-record'
                  else source['status'])
        grouped[status].append(source)
    order = {status: index for index, status in enumerate(BACKLOG_STATUS_TITLES)}
    sections, anchors = [], set()
    for status in sorted(grouped, key=lambda value: (order.get(value, len(order)), value)):
        section_anchor = 'coverage-' + anchor(status)
        if section_anchor in anchors or section_anchor == 'coverage-':
            raise ValueError(f'Ambiguous formalization queue status anchor: {status}')
        anchors.add(section_anchor)
        sections.append({'status': status,
                         'title': BACKLOG_STATUS_TITLES.get(status, 'Other review status: ' + status),
                         'anchor': section_anchor,
                         'sources': sorted(grouped[status], key=lambda source: source['path'])})
    return sections

def render_backlog_queue(backlog, group_plain_text=False):
    """Return the compact navigation and the complete, lossless source queue."""
    sections = group_backlog(backlog, group_plain_text=group_plain_text)
    record_unit = 'source records' if group_plain_text else 'source documents'
    overview = ['## Queue overview\n',
                f'Each of the **{len(backlog):,} {record_unit}** appears in exactly one section below. '
                'These counts describe documents, not distinct unproved theorems or individual remaining obligations. '
                'A source can contain several claims with different evidence; its assessment retains those distinctions.\n',
                '| Review area | Source documents |\n| --- | ---: |']
    queue = ['## Source queue\n']
    for section in sections:
        overview.append(f'| [{escape(section["title"])}](#{section["anchor"]}) | {len(section["sources"]):,} |')
        queue.extend([f'<a id="{section["anchor"]}"></a>\n',
                      f'### {section["title"]}\n',
                      (f'**Record collection:** `{section["status"]}`. Individual coverage statuses are retained in the table. **Records:** {len(section["sources"]):,}.\n'
                       if section['status'] == 'plain-text-records' else
                       f'**Coverage status:** `{section["status"]}`. **Source documents:** {len(section["sources"]):,}.\n'),
                      '| Source | Coverage status | Existing assessment / next obligation | Candidate Lean groups |\n'
                      '| --- | --- | --- | --- |'])
        for source in section['sources']:
            has_assessment = (source.get('coverage_assessment') or source.get('existing_coverage_assessments')
                              or source.get('curated_review'))
            if has_assessment:
                assessment = source_coverage.coverage_summary(source)
            elif source['status'] == 'historical-research-record':
                assessment = 'Historical source: compare its assertions and former tasks with the current checkpoint and later registered results; an old open task is not automatically still open.'
            elif source.get('record_kind') == 'plain-text-record':
                assessment = 'Raw record: identify the bound, experiment or historical task and its report before treating output as a mathematical claim.'
            else:
                assessment = source_coverage.coverage_summary(source)
            candidates = ', '.join(project_link(name) for name in source['candidate_projects']) or 'No registered counterpart located'
            queue.append(f'| {link(source["path"])} | {source["status"]} | {escape(assessment)} | {candidates} |')
        queue.extend(['', '[Back to queue overview](#queue-overview)\n'])
    overview.extend([f'| **[Total](#source-queue)** | **{len(backlog):,}** |', ''])
    return '\n'.join(overview), '\n'.join(queue)

def deterministic_gzip(text):
    """Keep compressed catalogs reproducible across Python/zlib platforms."""
    raw = text.encode('utf-8') if isinstance(text, str) else text
    compressed = gzip.compress(raw, compresslevel=9, mtime=0)
    return compressed[:9] + b'\xff' + compressed[10:]

def atomic_write(path, payload):
    """A failed write must not truncate the previous usable catalog."""
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = payload.encode('utf-8') if isinstance(payload, str) else payload
    fd, temporary = tempfile.mkstemp(prefix='.' + path.name + '.', suffix='.tmp', dir=path.parent)
    try:
        with os.fdopen(fd, 'wb') as output:
            output.write(payload)
            output.flush()
            os.fsync(output.fileno())
        os.chmod(temporary, path.stat().st_mode & 0o777 if path.exists() else 0o644)
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary): os.unlink(temporary)

def existing_coverage():
    """Use the existing maintained statement table, not a competing copy."""
    out = {}
    for line in (ROOT / 'reports/PaperProofCoverage.md').read_text().splitlines():
        if not line.startswith('| ['): continue
        cells = re.split(r'(?<!\\)\|', line)[1:-1]
        if len(cells) < 3: continue
        match = re.search(r'\]\(\.\./([^()]+\.(?:md|txt|rst|tex))\)', cells[0])
        if match:
            if not (ROOT / match.group(1)).is_file():
                raise ValueError(f'Coverage assessment points to missing source: {match.group(1)}')
            out[match.group(1)] = {'assessment': clean(cells[1]), 'hints': clean(cells[2]),
                                  'evidence': 'reports/PaperProofCoverage.md'}
    return out

def computation_bundle(path, directory=False):
    """Keep reproduction trees intact while giving each one a navigable home."""
    parts = Path(path).parts
    if not parts or parts[0] not in ('calculation', 'sprint'):
        return None
    if len(parts) <= 2:
        return path if directory else parts[0]
    if parts[0] == 'sprint':
        return '/'.join(parts[:2])
    if parts[1] in ('new_structures', 'decimal_frontier', 'neutral_band'):
        depth = 3
        if parts[1] == 'decimal_frontier' and re.fullmatch(r'round\d+', parts[2]):
            depth = 4
        return '/'.join(parts[:min(depth, len(parts) if directory else len(parts)-1)])
    return '/'.join(parts[:2])

def registry_source_links(projects, source_paths):
    """Recover explicit source names in registry scopes in the reverse direction.

    A scope may cite a source while formalizing only a subset or explaining an
    exclusion. These are candidate relationships, never whole-paper coverage.
    Generic names such as README require an exact path to avoid linking every
    unrelated reproduction note with the same basename.
    """
    paths = set(source_paths)
    named = collections.defaultdict(set)
    generic = {'readme', 'report', 'notes', 'final', 'target', 'summary', 'plan',
               'results', 'log', 'status', 'todo', 'ideas', 'changelog', 'instructions',
               'index', 'main', 'proof', 'proofs', 'data', 'checkpoints', 'expected', 'controls'}
    for path in paths:
        p = Path(path)
        if p.stem.lower() in generic:
            continue
        named[p.name].add(path)
        if p.suffix in ('.md', '.rst', '.tex'):
            named[p.stem].add(path)
    links = collections.defaultdict(set)
    for project, entry in projects.items():
        scope = entry['scope']
        for token in re.findall(r'\b[A-Za-z][A-Za-z0-9_.-]*', scope):
            for path in named.get(token.rstrip('.,;:'), ()):
                links[path].add(project)
        for token in re.findall(r'(?:\./|\.\./)?(?:reports|results|calculation|sprint|docs)/[A-Za-z0-9_./+-]+', scope):
            path = token.lstrip('./').rstrip('.,;:')
            if path in paths:
                links[path].add(project)
    return links

def scan_archives(paths, hashes):
    """Inventory all member types recursively, without extracting any path.

    Directories and links retain their identity. Duplicate names receive an
    occurrence number, so no archive member can overwrite another record.
    Corruption or the explicit nesting limit fails generation rather than
    silently turning an unread archive into a successful empty inventory.
    """
    rows = []
    serials = collections.Counter()
    def visit(top, name, payload, container, top_digest, depth):
        if depth > 8: raise ValueError(f'Archive nesting exceeds 8 levels: {container}')
        occurrences = collections.Counter()
        def add(member, content=b'', entry_type='file', link_target=''):
            occurrences[member] += 1
            occurrence = occurrences[member]
            serials[top] += 1
            # Archive path plus storage-order ordinal is unambiguous even for
            # duplicate names; archive_sha256 separately pins the exact bytes.
            member_id = json.dumps([top, serials[top]], ensure_ascii=False, separators=(',', ':'))
            digest = hashlib.sha256(content).hexdigest() if entry_type == 'file' else ''
            is_lean = entry_type == 'file' and member.endswith('.lean')
            row = {'archive': top, 'archive_sha256': top_digest, 'container': container,
                   'member': member, 'occurrence': occurrence, 'member_id': member_id,
                   'entry_type': entry_type, 'bytes': len(content) if entry_type == 'file' else 0,
                   'sha256': digest, 'kind': 'lean-source' if is_lean else 'archive-material',
                   'link_target': link_target,
                   'imports': ';'.join(lean_source.imports(content.decode('utf-8'))) if is_lean else '',
                   'identical_active_files': ';'.join(hashes.get(digest, [])) if digest else '',
                   'verification': 'frozen release; outside active lake build'}
            rows.append(row)
            if entry_type == 'file' and member.lower().endswith(ARCHIVE_SUFFIXES):
                visit(top, member, content, member_id, top_digest, depth + 1)
        lower = name.lower()
        try:
            if lower.endswith(('.zip', '.whl', '.jar')):
                # A single read avoids tens of thousands of filesystem seeks.
                with zipfile.ZipFile(io.BytesIO(payload)) as archive:
                    for entry in archive.infolist():
                        mode = (entry.external_attr >> 16) & 0o170000
                        if entry.is_dir(): add(entry.filename, entry_type='directory')
                        elif mode == stat.S_IFLNK:
                            add(entry.filename, entry_type='symlink', link_target=archive.read(entry).decode('utf-8', errors='replace'))
                        else: add(entry.filename, archive.read(entry))
            elif lower.endswith(('.tar', '.tgz', '.tar.gz', '.tbz', '.tbz2', '.tar.bz2', '.txz', '.tar.xz')):
                # Sequential mode avoids quadratic rewinding of compressed tar.
                with tarfile.open(fileobj=io.BytesIO(payload), mode='r|*') as archive:
                    for entry in archive:
                        if entry.isfile():
                            with archive.extractfile(entry) as stream: add(entry.name, stream.read())
                        else:
                            entry_type = ('directory' if entry.isdir() else 'symlink' if entry.issym()
                                          else 'hardlink' if entry.islnk() else 'special')
                            add(entry.name, entry_type=entry_type, link_target=entry.linkname)
            else:
                suffix, decompressor = next((suffix, fn) for suffix, fn in
                    (('.gz', gzip.decompress), ('.bz2', bz2.decompress), ('.xz', lzma.decompress)) if lower.endswith(suffix))
                add(Path(name).name[:-len(suffix)], decompressor(payload))
        except (OSError, EOFError, ValueError, zipfile.BadZipFile, tarfile.TarError, lzma.LZMAError) as error:
            raise ValueError(f'Cannot completely inventory archive {top}, container {container}: {error}') from error
    for path in paths:
        if path not in GENERATED and path.lower().endswith(ARCHIVE_SUFFIXES):
            print(f'[archive] {path}', flush=True)
            raw = (ROOT / path).read_bytes()
            visit(path, path, raw, path, hashlib.sha256(raw).hexdigest(), 0)
    return sorted(rows, key=lambda row: (row['archive'], row['container'], row['member'], row['occurrence']))

def source_labels(text):
    """Keep asserted labels, not disclaimers such as 'not LEAN-VERIFIED'.

    This remains a navigation heuristic. Reviewed statement assessments take
    precedence; neither a positive label nor its absence proves a claim.
    """
    found = set()
    pattern = re.compile(r'\b(LEAN[- ]VERIFIED|PAPER[- ]PROOF|COMPUTED|UNDECIDED)\b', re.I)
    for match in pattern.finditer(text):
        line_start = text.rfind('\n', 0, match.start()) + 1
        prefix = re.sub(r'[`*_]', '', text[line_start:match.start()])
        clause = re.split(r'[;.!?]\s+|\bbut\b|\bhowever\b', prefix, flags=re.I)[-1]
        if re.search(r'\b(?:not(?!\s+only\b)|no(?![-‐‑–]go\b)|never|without)\b', clause, re.I):
            continue
        line_end = text.find('\n', match.end())
        suffix = re.sub(r'[`*_]', '', text[match.end():line_end if line_end >= 0 else len(text)])
        if re.match(r'\s+(?:is\s+|was\s+)?(?:not|never)\s+(?:claimed|asserted|established)', suffix, re.I):
            continue
        explicit = re.search(r'\b(?:label|status)\s*[:.]\s*$', prefix, re.I)
        if match.group(0) != match.group(0).upper() and not explicit:
            continue
        label = match.group(0).upper().replace('PAPER-PROOF', 'PAPER PROOF').replace('LEAN VERIFIED', 'LEAN-VERIFIED')
        found.add(label)
    return [label for label in LABELS if label in found]

def source_status(path, text, mapped, coverage, projects):
    labels = source_labels(text)
    name = Path(path).stem
    assessment = coverage.get('assessment', '')
    if path.startswith(('tools/', '.github/')) or path in NAVIGATION_SOURCES:
        return 'navigation-or-maintenance', labels
    if path in HISTORICAL_RESEARCH_SOURCES:
        return 'historical-research-record', labels
    if path == 'OPEN_PROBLEMS.md': return 'open-problems', labels
    if '**Registered mixed-claim source**' in assessment:
        if name not in projects or not path.startswith('results/'):
            raise ValueError(f'Mixed-claim source has no same-name registered result: {path}')
        return 'registered-result-with-separate-claims', labels
    if '**Registered scope reviewed**' in assessment:
        if name not in projects or not path.startswith('results/'):
            raise ValueError(f'Scope-reviewed source has no same-name registered result: {path}')
        return ('registered-draft' if projects[name].get('draft') else 'registered-result'), labels
    if 'Unmapped' in assessment or 'Audited open' in assessment: return 'unformalized-or-unmatched', labels
    if '**Computed source**' in assessment: return 'computation-without-lean-mapping', labels
    if '**Cross-reference**' in assessment: return 'source-cross-reference', labels
    if assessment: return 'documented-formalized-subset', labels
    if name in projects and path.startswith('results/') and 'LEAN-VERIFIED' in labels:
        status = 'registered-draft' if projects[name].get('draft') else 'registered-result'
        if len(labels) > 1 or OPEN_OBLIGATION.search(text):
            status += '-with-separate-claims'
        return status, labels
    if mapped: return 'linked-lean-coverage-needs-review', labels
    if labels == ['COMPUTED']: return 'computation-without-lean-mapping', labels
    if 'PAPER PROOF' in labels: return 'paper-without-lean-mapping', labels
    if 'UNDECIDED' in labels: return 'open-or-mixed-research', labels
    if path.endswith('.txt'): return 'plain-text-record-needs-review', labels
    if path.startswith(('reports/', 'results/', 'calculation/', 'sprint/', 'docs/', 'chain_hunt_')):
        return 'unclassified-research-needs-review', labels
    return 'navigation-or-maintenance', labels

def inventory():
    projects, origins = load_registry()
    print(f'[registry] {len(projects)} groups', flush=True)
    listed = set(git('ls-files', '--cached', '--others', '--exclude-standard', '-z').decode().split('\0')) - {''}
    def present(path):
        try: return path if (ROOT / path).lstat() else None
        except FileNotFoundError: return None  # A tracked deletion is not a current file.
    with ThreadPoolExecutor(max_workers=16) as pool:
        present_paths = {p for p in pool.map(present, sorted(listed)) if p}
    paths = sorted((present_paths - OBSOLETE_OUTPUTS) | GENERATED)
    print(f'[files] {len(paths)} paths', flush=True)
    hashes = collections.defaultdict(list)
    files, texts = [], {}
    owners = collections.defaultdict(list)
    for name, entry in projects.items():
        for module in entry['modules']: owners[module].append(name)
        if not set(entry['roots']) <= set(entry['modules']):
            raise ValueError(f'{name}: roots must be registered modules')
        for endpoint, module in entry.get('endpoint_modules', {}).items():
            if endpoint not in entry['endpoints'] or module not in entry['modules']:
                raise ValueError(f'{name}: invalid endpoint-module assignment: {endpoint} -> {module}')
    inactive = {p for p in paths if inactive_lean_source(p)}
    active = {p for p in paths if p.endswith('.lean')} - inactive
    registered = {module_path(m) for m in owners}
    if active != registered:
        raise ValueError(f'Lean registry mismatch: unregistered={sorted(active-registered)}, missing={sorted(registered-active)}')
    def read_file(path):
        row = {'path': path, 'kind': kind(path), 'entry_type': 'generated', 'bytes': '',
               'sha256': '', 'registered_projects': '', 'imports': ''}
        text = None
        if path not in GENERATED:
            source = ROOT / path
            mode = source.lstat().st_mode
            if stat.S_ISLNK(mode):
                raw = os.readlink(source).encode('utf-8'); row['entry_type'] = 'symlink'
            elif stat.S_ISREG(mode):
                raw = source.read_bytes(); row['entry_type'] = 'file'
            else: raise ValueError(f'Unsupported repository entry requires explicit inventory support: {path}')
            row.update(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())
            if path.endswith(TEXT_SUFFIXES) and row['entry_type'] == 'file': text = raw.decode('utf-8')
            if path.endswith('.lean') and row['entry_type'] == 'file':
                row['registered_projects'] = ';'.join(sorted(owners.get(path[5:-5].replace('/', '.'), [])))
                row['imports'] = ';'.join(lean_source.imports(raw.decode('utf-8')))
        return row, text
    with ThreadPoolExecutor(max_workers=16) as pool:
        for i, (row, text) in enumerate(pool.map(read_file, paths)):
            if i % 2000 == 0: print(f'[files] hashing {i}/{len(paths)}', flush=True)
            if row['sha256']: hashes[row['sha256']].append(row['path'])
            if text is not None: texts[row['path']] = text
            files.append(row)
    imports = [(row['path'], module) for row in files for module in row['imports'].split(';') if module]
    active_imports = [(path, module) for path, module in imports if path in active]
    inactive_imports = [(path, module) for path, module in imports if path in inactive]
    missing_imports = [(path, module) for path, module in active_imports
                       if (module == 'P196' or module.startswith('P196.')) and module_path(module) not in active]
    if missing_imports: raise ValueError(f'Missing repository Lean imports: {missing_imports}')
    coverage = existing_coverage()
    print(f'[sources] {len(texts)} text documents; {len(coverage)} existing assessments', flush=True)
    pattern = re.compile(r'\b(?:Drafts\.)?[A-Za-z][A-Za-z0-9_]*\b')
    scope_links = registry_source_links(projects, texts)
    sources = []
    for path, text in sorted(texts.items()):
        assessed = coverage.get(path, {})
        evidence = collections.defaultdict(list)
        for name in set(pattern.findall(text)) & projects.keys():
            evidence[name].append('source-text')
        for name in set(pattern.findall(assessed.get('assessment', '') + ' ' + assessed.get('hints', ''))) & projects.keys():
            evidence[name].append('statement-assessment')
        if Path(path).stem in projects:
            evidence[Path(path).stem].append('same-name-registry')
        for name in scope_links.get(path, ()):
            evidence[name].append('registry-scope-names-source')
        mapped = set(evidence)
        status, labels = source_status(path, text, mapped, assessed, projects)
        heading = re.search(r'^#{1,3}\s+(.+)', text, re.M)
        sources.append({'path': path, 'title': heading.group(1).strip() if heading else Path(path).stem,
                        'record_kind': 'plain-text-record' if path.endswith('.txt') else 'research-document',
                        'status': status, 'author_labels': labels, 'candidate_projects': sorted(mapped),
                        'candidate_project_evidence': {name: evidence[name] for name in sorted(evidence)},
                        'coverage_assessment': assessed,
                        'failure_or_correction_mentioned': bool(re.search(r'\b(refuted|counterexample|incorrect|failed|unsound|superseded|historical)\b', text, re.I)),
                        'open_obligation_mentioned': bool(OPEN_OBLIGATION.search(text)),
                        'computation_bundles': sorted({
                            computation_bundle(candidate.rstrip('.,;:'), (ROOT / candidate.rstrip('.,;:')).is_dir())
                            for candidate in re.findall(r'\b(?:calculation|sprint)/[A-Za-z0-9_./+%-]+', text)
                            if (ROOT / candidate.rstrip('.,;:')).exists()
                            and computation_bundle(candidate.rstrip('.,;:'), (ROOT / candidate.rstrip('.,;:')).is_dir())
                        })})
    coverage_metadata = source_coverage.enrich_sources(ROOT, sources, texts, projects)
    project_rows = []
    for name, entry in sorted(projects.items()):
        project_rows.append({'name': name, 'registry': origins[name], 'title': entry.get('title') or name,
                             'scope': entry['scope'], 'draft': bool(entry.get('draft')),
                             'status': 'registered-draft' if entry.get('draft') else 'registered-result',
                             'roots': entry['roots'], 'modules': entry['modules'], 'endpoints': entry['endpoints'],
                             'endpoint_modules': entry.get('endpoint_modules', {}), 'claims': entry.get('claims', []),
                             'registry_named_sources': sorted(path for path, names in scope_links.items() if name in names),
                             'related_sources': [s['path'] for s in sources if name in s['candidate_projects'] and s['status'] != 'navigation-or-maintenance']})
    print('[archives] inventorying compressed members', flush=True)
    archive_paths = [f['path'] for f in files if f['kind'] == 'archive' and f['entry_type'] == 'file']
    archives = scan_archives(archive_paths, hashes)
    archived_hashes = collections.defaultdict(list)
    for row in archives:
        if row['sha256']: archived_hashes[row['sha256']].append({'archive': row['archive'], 'member': row['member'], 'member_id': row['member_id']})
    duplicates = []
    for digest in sorted(hashes.keys() | archived_hashes.keys()):
        current, archived = sorted(hashes.get(digest, [])), archived_hashes.get(digest, [])
        if len(current) + len(archived) > 1:
            duplicates.append({'sha256': digest, 'canonical': min(current, key=lambda x: (x.count('/'), x)) if current else archived[0],
                               'paths': current, 'archive_members': archived,
                               'meaning': 'Exact bytes only; separate run/release provenance is retained.'})
    backlog = [s for s in sources if s['status'] not in ('registered-result', 'registered-draft', 'navigation-or-maintenance')]
    summary = {'schema': 2, 'source_files': len(paths)-len(GENERATED), 'generated_indexes': len(GENERATED),
               'all_accounted_files': len(paths), 'active_lean_modules': len(active),
               'inactive_lean_source_count': len(inactive),
               'inactive_lean_sources': sorted(inactive),
               'inactive_lean_roots': list(INACTIVE_LEAN_ROOTS),
               'inactive_repository_import_edges_indexed': sum(
                   m == 'P196' or m.startswith('P196.') for _, m in inactive_imports),
               'inactive_imports_outside_active_tree': [
                   {'source': p, 'module': m} for p, m in sorted(set(inactive_imports))
                   if (m == 'P196' or m.startswith('P196.')) and module_path(m) not in active],
               'registered_projects': len(projects), 'registered_draft_projects': sum(bool(p.get('draft')) for p in projects.values()),
               'endpoint_registrations_including_shared': sum(len(p['endpoints']) for p in projects.values()),
               'unique_endpoint_names': len({e for p in projects.values() for e in p['endpoints']}),
               'source_documents': len(sources), 'source_review_queue': len(backlog),
               'plain_text_records': sum(s['record_kind'] == 'plain-text-record' for s in sources),
               'narrative_documents': sum(s['record_kind'] == 'research-document' for s in sources),
               'source_status_counts': dict(sorted(collections.Counter(s['status'] for s in sources).items())),
               'file_kind_counts': dict(sorted(collections.Counter(f['kind'] for f in files).items())),
               'archive_files': len(archive_paths), 'archive_paths': archive_paths, 'archive_members': len(archives),
               'archive_file_members': sum(a['entry_type'] == 'file' for a in archives),
               'archive_member_type_counts': dict(sorted(collections.Counter(a['entry_type'] for a in archives).items())),
               'archive_lean_members': sum(a['kind'] == 'lean-source' for a in archives),
               'repository_import_edges_checked': sum(m.startswith('P196.') or m == 'P196' for _, m in active_imports),
               'external_import_modules': sorted({m for _, m in imports if not m.startswith('P196.') and m != 'P196'}),
               'coverage_metadata': coverage_metadata,
               'exact_duplicate_groups': len(duplicates),
               'counting_note': 'Files, groups and endpoint registrations are not counts of distinct proved theorems.',
               'verification_note': 'Inventory is not a Lean verification; see docs/VERIFICATION.md.'}
    return files, project_rows, sources, backlog, archives, duplicates, summary

def render():
    files, projects, sources, backlog, archives, duplicates, summary = inventory()
    outputs = {
        'docs/catalog/files.csv': csv_text(files, FILE_FIELDS),
        'docs/catalog/sources.json': json_text(sources),
        'docs/catalog/projects.json': json_text(projects),
        'docs/catalog/archives.csv.gz': deterministic_gzip(csv_text(archives, ARCHIVE_FIELDS)),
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
        named = [s for s in p['registry_named_sources'] if s not in own]
        if named: section.append('**Sources named by the registry scope:** ' + ', '.join(link(s) for s in named) + '. The scope still determines the covered subset.\n')
        (draft_lines if p['draft'] else lines).extend(section)
    outputs['docs/RESEARCH_INDEX.md'] = '\n'.join(lines)
    outputs['docs/DRAFT_INDEX.md'] = '\n'.join(draft_lines)
    outputs['docs/FORMALIZATION_BACKLOG.md'] = render_backlog(header, sources, backlog, summary)
    outputs = render_file_indexes(outputs, header, summary, archives, duplicates)
    outputs['docs/COMPUTATION_INDEX.md'] = render_computation_index(header, files, sources)
    for path in outputs:
        if path.endswith('.md'):
            outputs[path] = '\n'.join(line.rstrip() for line in outputs[path].splitlines()).rstrip() + '\n'
    return outputs, summary

def render_backlog(header, sources, backlog, summary):
    meanings = collections.OrderedDict([
        ('registered-result-with-separate-claims', 'Registered endpoints coexist with additional computed, open or other claims.'),
        ('registered-draft-with-separate-claims', 'Registered draft endpoints coexist with additional claims.'),
        ('documented-formalized-subset', 'The statement audit identifies covered subsets and preserves remaining claims.'),
        ('corrected-source-do-not-formalize-original', 'A corrected or refuted original claim; preserve failure evidence and formalize only the corrected statement.'),
        ('unformalized-or-unmatched', 'The statement audit leaves the source unmatched or open.'),
        ('paper-without-lean-mapping', 'A paper proof has no registered counterpart located.'),
        ('linked-lean-coverage-needs-review', 'A Lean project is mentioned; whole-source coverage has not been established.'),
        ('computation-without-lean-mapping', 'A computation has no registered Lean correspondence located.'),
        ('open-or-mixed-research', 'Open claims or a mixture of research statuses.'),
        ('open-problems', 'The explicit project problem list, with its original scope.'),
        ('historical-research-record', 'Dated models, invariants, task ledgers and literature notes; reconcile against the current checkpoint before reopening old tasks.'),
        ('source-cross-reference', 'A citation/status note; follow the underlying sources rather than counting another theorem.'),
        ('unclassified-research-needs-review', 'Preserved research still requiring claim-level classification.'),
        ('plain-text-records', 'Historical readmes, numerical output, job lists and checkpoints, including records without an explicit claim-level assessment.'),
    ])
    overview, queue = render_backlog_queue(backlog, group_plain_text=True)
    lines = [header, '# Formalization backlog and coverage review\n',
             '[Current state](CURRENT_STATE.md) · [Registered results](RESEARCH_INDEX.md) · [Computation folders](COMPUTATION_INDEX.md) · [All source records](catalog/sources.json)\n',
             '**A source in this queue is not necessarily an unproved theorem.** Multiple files may describe one result. The queue records unformalized assertions, partial conversions, computations, open problems, failed approaches and unresolved source mappings.\n',
             'The detailed [paper coverage](../reports/PaperProofCoverage.md), [legacy](../reports/PaperProofLegacyAudit.md), [recent](../reports/PaperProofRecentAudit.md) and [automaton](../reports/PaperProofAutomatonAudit.md) assessments are reused here. Candidate Lean groups are navigation aids, not evidence that every sentence has been formalized.\n',
             f'**Coverage:** {summary["narrative_documents"]:,} research/guide documents and {summary["plain_text_records"]:,} plain-text records; {len(backlog):,} records in this queue. Plain-text data and job lists are kept in their own section and are not additional theorem counts.\n',
             f'Frozen packages contain {summary["archive_lean_members"]:,} Lean members outside the active build. See [archive contents](ARCHIVE_CONTENTS.md) and [archive verification](ARCHIVE_VERIFICATION.md). Other data formats and program sources are present in the [file inventory](FILE_INDEX.md); numerical output is not itself a proof.\n',
             'Review flags such as “remaining” are not semantic judgments. Explicit source reviews can establish that a phrase is only a scope restriction. A registered theorem remains limited to its exact hypotheses and conclusion.\n',
             overview, '## Status meanings\n', '| Status or collection | Meaning |\n| --- | --- |']
    lines += [f'| {name} | {meaning} |' for name, meaning in meanings.items()]
    lines += ['', queue]
    return '\n'.join(lines) + '\n'

def render_computation_index(header, files, sources):
    groups = collections.defaultdict(list)
    related = collections.defaultdict(set)
    for row in files:
        bundle = computation_bundle(row['path'])
        if bundle:
            groups[bundle].append(row)
    for source in sources:
        own = computation_bundle(source['path'])
        if own:
            related[own].add(source['path'])
        if source['record_kind'] != 'plain-text-record':
            for bundle in source['computation_bundles']:
                related[bundle].add(source['path'])
    def source_rank(path):
        p = Path(path)
        if path.startswith('results/'):
            return (0, len(p.parts), path)
        if path.startswith('reports/'):
            return (1, len(p.parts), path)
        preferred = p.name.lower() in ('readme.md', 'readme.txt', 'report.md', 'final.md', 'summary.md', 'target.md')
        return (2 if preferred else 3, len(p.parts), path)
    lines = [header, '# Computation and sprint index\n',
             '[Current research](CURRENT_STATE.md) · [Formal results](RESEARCH_INDEX.md) · [Coverage queue](FORMALIZATION_BACKLOG.md) · [Every file](FILE_INDEX.md)\n',
             f'**{len(groups):,} reproduction folders, {sum(map(len, groups.values())):,} files.** Every tracked computation/sprint file belongs to one folder below. Stable paths retain the scripts’ relative imports and original evidence. Frozen releases appear in [archive contents](ARCHIVE_CONTENTS.md).\n',
             'The entry notes are local readmes or documents that explicitly mention a path in that folder. These references are navigation links, not claims of semantic coverage or successful reproduction. Read the note’s exact predicate, bounds, solver status and formalization assessment before reusing a result. The full source records and references are in [sources.json](catalog/sources.json).\n',
             '| Folder | Files | Program sources | Text records | Entry notes and citing reports |\n| --- | ---: | ---: | ---: | --- |']
    for bundle, rows in sorted(groups.items()):
        candidates = sorted(related[bundle], key=source_rank)
        notes = ', '.join(link(p) for p in candidates[:5]) or 'No local source note located; inspect the folder and coverage queue.'
        if len(candidates) > 5:
            notes += f'; {len(candidates)-5} more source records in the catalog'
        lines.append(f'| {link(bundle)} | {len(rows):,} | {sum(r["kind"] in ("computation-source", "lean-source-template") for r in rows):,} | {sum(r["path"].endswith(TEXT_SUFFIXES) for r in rows):,} | {notes} |')
    return '\n'.join(lines) + '\n'

def render_file_indexes(outputs, header, summary, archives, duplicates):
    lines = [header, '# Complete file inventory\n',
             f'Every current source file is listed in [files.csv](catalog/files.csv): **{summary["source_files"]:,} source files** plus **{len(GENERATED)} generated indexes**. Each nongenerated file has its byte size, SHA-256, category, entry type, registered Lean ownership and parsed imports. Generated indexes have blank hashes to avoid self-reference; only the explicitly named outputs receive this exemption. Additional files in `docs/catalog/` are fingerprinted normally.\n',
             'Use [projects.json](catalog/projects.json) for endpoints and modules, [sources.json](catalog/sources.json) for paper/checkpoint/plain-text coverage, [the computation index](COMPUTATION_INDEX.md) for reproduction folders and their reports, and [archives.csv.gz](catalog/archives.csv.gz) for every compressed member. The member CSV is losslessly compressed with deterministic gzip to keep the repository practical to clone. Tracked and new nonignored files are covered. Ignored build products and Git object history are outside the working-tree inventory; historical refs are recorded in [ARCHIVE.md](../ARCHIVE.md).\n',
             f'Plain Lean checkpoints and saved audit programs in the explicitly listed inactive research roots remain fully fingerprinted and import-indexed. They are excluded from active registry coverage and are not assigned Lean verification status. There are {summary["inactive_lean_source_count"]:,} such source files; their paths and imports outside the active tree are recorded in [summary.json](catalog/summary.json). Active modules still require complete registry coverage and resolvable active imports. Other out-of-tree Lean sources still trigger a registry mismatch.\n',
             '## By material type\n', '| Material | Files |\n| --- | ---: |']
    lines += [f'| {k} | {v:,} |' for k, v in summary['file_kind_counts'].items()]
    lines += ['\n## Directory responsibilities\n',
              '| Directory | Responsibility |\n| --- | --- |\n| `lean/P196/` | Active formalizations, shared foundations and explicitly marked drafts. |\n| `lean/registry.json`, `lean/registry.d/` | Exact endpoint contracts, used to generate the result index. |\n| `results/` | Short result notes with scope and evidence labels. |\n| `reports/` | Paper proofs, longer arguments, audits and research reports. |\n| `calculation/` | Reproduction code, compact results, data and frozen releases. |\n| `sprint/` | Preserved sprint research with its original relative paths. |\n| `docs/` | Navigation, current checkpoint, inventories and historical coordination. |\n| `tools/` | Lean verification and repository consistency checks. |\n',
              '## Exact duplicates and shared results\n',
              f'[duplicates.json](catalog/duplicates.json) groups {len(duplicates)} sets of byte-identical current files and archive members with a canonical navigation target. Independent controls and historical snapshots retain their provenance. Applied compatibility aliases and proof redirects are recorded in [consolidation.json](consolidation.json). Registered groups appear once in [RESEARCH_INDEX.md](RESEARCH_INDEX.md); shared modules and endpoints are not presented as new mathematics. Exact bytes do not establish semantic equivalence between different theorems.\n',
              '## Maintenance\n', '```bash\npython3 tools/research_catalog.py --write\npython3 tools/research_catalog.py --check\npython3 tools/verify.py --changed\n```\n',
              f'Regenerate after adding, moving or changing source files. The check rejects stale indexes, incomplete archive reads, missing registered modules, invalid endpoint-module mappings, active Lean files omitted from the registry and unresolved active repository imports ({summary["repository_import_edges_checked"]:,} checked edges). External toolchain imports remain the compiler\'s responsibility. It does not certify mathematical prose. Writes replace each completed output atomically.\n']
    outputs['docs/FILE_INDEX.md'] = '\n'.join(lines)
    by_archive = {path: [] for path in summary['archive_paths']}
    for row in archives: by_archive[row['archive']].append(row)
    lines = [header, '# Frozen archive contents\n',
             f'The repository contains **{len(by_archive)} compressed files** with **{len(archives):,} entries**, of which **{summary["archive_file_members"]:,} are regular file members**, including **{summary["archive_lean_members"]:,} Lean sources**. All members are indexed in [archives.csv.gz](catalog/archives.csv.gz), with container hashes, content hashes for regular files, parsed Lean imports and exact matches to active files. Directory/link metadata is retained. Nested archives are inspected recursively; each repeated member name has an occurrence number and unique member identity. The catalog does not extract, execute or rewrite archives.\n',
             '**Verification boundary:** frozen historical releases are not imports of the current Lake project. Their original verification claims are provenance, not a fresh compilation result. Promotion to an active result requires registered modules, restored dependencies and the current verifier. An active-source build must not be described as checking every archived source.\n',
             'Pre-consolidation tags and obsolete/failed drafts are described in [ARCHIVE.md](../ARCHIVE.md).\n',
             '| Archive | Entries | Lean members | Regular-file bytes |\n| --- | ---: | ---: | ---: |']
    for path, entries in sorted(by_archive.items()):
        lines.append(f'| {link(path)} | {len(entries):,} | {sum(e["kind"] == "lean-source" for e in entries):,} | {sum(e["bytes"] for e in entries):,} |')
    lines += ['\n## Reading the offline math package\n',
              '`math_v7.zip` preserves its historical README, but that recipe does not supply the active dependencies and Lake project and assumes a different extraction layout. Use the corrected [archive verification instructions](ARCHIVE_VERIFICATION.md) and the canonical [isolated runner](../tools/verify_archive.py). Preparation validates source imports and keeps the active project unchanged; it does not compile the archive.\n',
              '```bash\npython3 tools/verify_archive.py --audit-only --report-json /tmp/p196-archive-source-rules.json\npython3 tools/verify_archive.py --work-dir /tmp/p196-math-v7-audit --prepare-only\n```\n',
              'The package reports approximately 9 GB for some files, above the active repository\'s 8 GB per-file policy. Historical checks and a successful preparation are not a fresh full-build receipt. The historical grep of axiom output does not replace explicit endpoint whitelisting and kernel replay.\n',
              'The [compatibility preparation helper](../tools/prepare_archive_audit.py) calls the same canonical preparation implementation. Full archive verification covers the archived modules and their exact active dependency closure; the normal project gate separately covers every active module. See [archive verification](ARCHIVE_VERIFICATION.md) for scope, resource requirements and retained historical receipts.\n',
              'The compressed CSV can be read directly with Python:\n',
              '```python\nimport csv, gzip\n# AllRows modules can have import lists larger than Python\'s default CSV field limit.\ncsv.field_size_limit(16 * 1024 * 1024)\nwith gzip.open("docs/catalog/archives.csv.gz", "rt", newline="") as stream:\n    for member in csv.DictReader(stream):\n        pass  # member["member_id"] identifies an occurrence without extracting it\n```\n']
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
    for name, content in outputs.items():
        path = ROOT / name
        payload = content.encode('utf-8') if isinstance(content, str) else content
        if args.write:
            atomic_write(path, payload)
        elif not path.is_file() or path.read_bytes() != payload: stale.append(name)
    for name in sorted(OBSOLETE_OUTPUTS):
        if (ROOT / name).exists():
            if args.write: (ROOT / name).unlink()
            else: stale.append(name + ' (obsolete generated output)')
    if stale:
        raise SystemExit('Stale indexes; run python3 tools/research_catalog.py --write:\n' + '\n'.join(stale))
    print(('Wrote' if args.write else 'Verified') + f' {len(outputs)} indexes: {summary["all_accounted_files"]:,} files; '
          f'{summary["registered_projects"]} registered groups; {summary["active_lean_modules"]:,} active Lean modules; '
          f'{summary["archive_members"]:,} archive members.')

if __name__ == '__main__': main()
