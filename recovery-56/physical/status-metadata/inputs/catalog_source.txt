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
import html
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
import catalog_archived_lean
import source_coverage
from catalog_source_payload import DECODED_LIMIT, read_source_catalog, source_catalog_receipt
from check_documentation_language import (
    EXCEPTION_MANIFEST, english_registry_document, validate_exceptions,
)
from physical_migration import DEFAULT_MANIFEST, load_migration
from registry_fragments import decode_registry, fragment_paths, parse_fragment

ROOT = Path(__file__).resolve().parents[1]
OUTPUTS = ('docs/catalog/files.csv', 'docs/catalog/sources.json.gz',
           'docs/catalog/projects.json', 'docs/catalog/archives.csv.gz',
           'docs/catalog/duplicates.json', 'docs/catalog/summary.json',
           'docs/catalog/audits.json', 'docs/catalog/endpoints.csv',
           'docs/RESEARCH_INDEX.md', 'docs/DRAFT_INDEX.md', 'docs/FORMALIZATION_BACKLOG.md',
           'docs/FILE_INDEX.md', 'docs/ARCHIVE_CONTENTS.md', 'docs/COMPUTATION_INDEX.md')
GENERATED = set(OUTPUTS)
# The union map binds the generated catalog's blobs. Hashing that map back
# into files.csv would create a self-reference. It stays inventoried and is
# fully validated separately; no other input receives this narrow treatment.
BINDING_METADATA = {DEFAULT_MANIFEST}
OBSOLETE_OUTPUTS = {'docs/catalog/archives.csv', 'docs/catalog/sources.json'}
LABELS = ('LEAN-VERIFIED', 'PAPER PROOF', 'COMPUTED', 'UNDECIDED')
TEXT_SUFFIXES = ('.md', '.rst', '.tex', '.txt')
OPEN_OBLIGATION = re.compile(
    r'\b(conjecture|unproved|unproven|remaining|missing bridge|still open|'
    r'unresolved|undecided|not (?:yet )?(?:proved|proven|formalized))\b', re.I)
NAVIGATION_SOURCES = {
    'README.md', 'ARCHIVE.md', 'RESULTS.md', 'AGENTS.md', 'lean/README.md',
    'results/README.md', 'reports/README.md', 'calculation/README.md',
    'docs/README.md', 'docs/history/README.md', 'docs/CURRENT_STATE.md', 'docs/RESEARCH_GUIDE.md',
    'docs/VERIFICATION.md', 'docs/ARCHIVE_VERIFICATION.md', 'docs/REFERENCE_AUDIT.md',
    'docs/history/AGENTS_2026-10-29.md', 'docs/MAINTENANCE.md',
    'docs/audit/README.md', 'docs/audit/ARCHIVED_LEAN.md',
    'docs/audit/ORGANIZATION_2026-12-23.md',
    'tools/README.md', 'sprint/README.md', 'docs/CHECKPOINTS.md', 'docs/PRESERVATION.md',
    'reports/PaperProofCoverage.md', 'reports/PaperProofLegacyAudit.md',
    'reports/PaperProofRecentAudit.md', 'reports/PaperProofAutomatonAudit.md',
    'reports/PaperAdjacentTransferCountsCoverage.md', 'reports/automata/carry-transducers/exact-interval-preimages-formalization.md',
}
HISTORICAL_RESEARCH_SOURCES = {
    'docs/FOCUS_SWARM.md', 'docs/MORNING_REPORT_T.md', 'docs/GAP_MAP.md',
    'docs/LEMMA_GRAPH.md', 'docs/EPOCH_INVARIANTS.md', 'docs/CERT_SPEC_Q01.md',
    'docs/CELL_LEDGER.md', 'docs/LITERATURE_tools.md',
}
ARCHIVE_SUFFIXES = ('.zip', '.whl', '.jar', '.tgz', '.tar.gz', '.tbz', '.tbz2', '.tar.bz2',
                    '.txz', '.tar.xz', '.tar', '.gz', '.bz2', '.xz')
ARCHIVE_READ_CHUNK_BYTES = 1024 * 1024
FILE_FIELDS = ['path', 'kind', 'entry_type', 'bytes', 'sha256', 'registered_projects', 'imports',
               'area', 'evidence_status', 'context_documents', 'canonical_alias']
ENDPOINT_FIELDS = ['endpoint', 'registered_projects', 'declared_definition_modules', 'entry_modules', 'registries']
ARCHIVE_FIELDS = ['archive', 'archive_sha256', 'container', 'member', 'occurrence', 'member_id',
                  'entry_type', 'bytes', 'sha256', 'kind', 'link_target', 'imports',
                  'identical_active_files', 'verification']
BACKLOG_STATUS_TITLES = {
    'paper-without-lean-mapping': 'Paper proofs without a Lean mapping',
    'unformalized-or-unmatched': 'Claims left unmatched or open by statement audits',
    'documented-formalized-subset': 'Documented formalized subsets',
    'audited-statement-scope': 'Statements with an audited Lean scope',
    'registered-result-with-scope-notes': 'Registered results with explicit scope notes',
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
    'unextracted-paper-needs-review': 'PDF sources awaiting text and statement review',
    'plain-text-records': 'Plain-text data and historical records',
}


STATEMENT_AUDITS = (
    'reports/PaperProofCoverage.md', 'reports/PaperProofLegacyAudit.md',
    'reports/PaperProofRecentAudit.md', 'reports/PaperProofAutomatonAudit.md',
)
MAINTENANCE_EVIDENCE = {
    'docs/catalog/coverage_annotations.json', 'docs/consolidation.json',
    'docs/verification_evidence.json', 'docs/history/git_refs_2026-12-23.json',
    'docs/GITHUB_REFERENCE_AUDIT.json', 'docs/REFERENCE_DISPOSITIONS.json',
    'reports/research/P8ReturnReachability/verification.json',
    'reports/research/V3NumericalReturn/verification.json',
    'research/4363-t72-numeric-return/verification-excerpt.log',
    'reports/research/W20ScalarT240/Tail.api.patch',
    'reports/research/W20ScalarT240/provenance.json',
    'reports/research/W20ScalarT240/source_manifest.json',
    'reports/research/W20ScalarT240/verification.json',
    'research/checkpoints/494839-w20-outer-head/provenance.json',
    'research/checkpoints/494839-w20-outer-head/verification/Tail.api.patch',
    'research/checkpoints/494839-w20-outer-head/verification/build1_OuterHead.log',
    'research/checkpoints/494839-w20-outer-head/verification/build1_Spec.log',
    'research/checkpoints/494839-w20-outer-head/verification/build1_Tail.log',
    'research/checkpoints/494839-w20-outer-head/verification/build1_receipt.json',
    'research/checkpoints/494839-w20-outer-head/verification/build2_OuterHead.json',
    'research/checkpoints/494839-w20-outer-head/verification/build2_OuterHead.log',
    'research/checkpoints/494839-w20-outer-head/verification/provenance.json',
    'reports/research/W20OuterTriple/source_manifest.json',
    'reports/research/W20OuterTriple/verification.json',
    'research/checkpoints/494839-w20-triple/LOCAL_SOURCE_SHA256.json',
    'research/checkpoints/494839-w20-triple/STATUS.json',
    'research/checkpoints/494839-w20-triple/compile.log',
    'research/checkpoints/494839-w20-triple/provenance/SHA256.json',
    'reports/research/LayeredDomainCompleteness/publication_verification.json',
    'reports/research/LayeredDomainCompleteness/semantic_review.json',
    'reports/research/LayeredDomainCompleteness/targeted/basic.compile.log',
    'reports/research/LayeredDomainCompleteness/targeted/basic.official_kernel_replay.log',
    'reports/research/LayeredDomainCompleteness/targeted/basic.receipt.json',
    'reports/research/LayeredDomainCompleteness/targeted/edges.compile.log',
    'reports/research/LayeredDomainCompleteness/targeted/edges.official_kernel_replay.log',
    'reports/research/LayeredDomainCompleteness/targeted/edges.receipt.json',
    'reports/research/LayeredDomainCompleteness/targeted_verification.json',
    'reports/research/LayeredDomainCompleteness/verification.json',
    'reports/research/LayeredDomainCompleteness/verification_attempt.json',
    'reports/research/LayeredDomainCompleteness/verification_attempt.log',
    'reports/research/W20ScalarT240InnerColumns/catalog-recovery.json',
    'reports/research/W20ScalarT240InnerColumns/isolated-run.json',
    'reports/research/W20ScalarT240InnerColumns/isolated-verification.json',
    'reports/research/W20ScalarT240InnerColumns/reconciliation.json',
    'reports/research/W20ScalarT240InnerColumns/source-migration.json',
    'reports/research/W20ScalarT240InnerColumns/verification.json',
    'reports/research/W20Charge/fresh_verification.json',
    'reports/research/W20Charge/source_manifest.json',
    'reports/research/W20Charge/verification.json',
    'reports/research/W20ChargeSupport/verification.json',
    'reports/research/W20Joint44/precompile-manifest.json',
    'reports/research/W20Joint44/source_manifest.json',
    'reports/research/W20Joint44/verification.json',
    'reports/research/W20ScalarGauge/isolated-run.json',
    'reports/research/W20ScalarGauge/isolated-verification.json',
    'reports/research/W20ScalarGauge/review-reconciliation.json',
    'reports/research/W20ScalarGauge/source-migration.json',
    'reports/research/W20ScalarGauge/verification.json',
    'reports/research/W20ScalarT240Mass/isolated-verification.json',
    'reports/research/W20ScalarT240Mass/source-migration.json',
    'reports/research/W20ScalarT240Mass/verification.json',
    'research/checkpoints/494839-w20-charge/Charge.build.log',
    'research/checkpoints/494839-w20-charge/build_receipt.json',
    'research/checkpoints/494839-w20-charge/correction_receipt.json',
    'research/checkpoints/494839-w20-reset-reuse/manifest.json',
    'research/checkpoints/494839-w20-support/intake.json',
    'research/checkpoints/494839-w20-support/manifest.json',
    'reports/research/W20ScalarT240PairedDomains/consumer-semantic-review.json',
    'reports/research/W20ScalarT240PairedDomains/reconciliation.json',
    'reports/research/W20ScalarT240PairedDomains/source-provenance.json',
    'reports/research/W20ScalarT240PairedDomains/verification.json',
    'reports/research/W20ScalarT240ScalarSuffix/failed-attempt1-job.log',
    'reports/research/W20ScalarT240ScalarSuffix/failed-attempt2-job.log',
    'reports/research/W20ScalarT240ScalarSuffix/main-reconciliation.json',
    'reports/research/W20ScalarT240ScalarSuffix/repair-history.json',
    'reports/research/W20ScalarT240ScalarSuffix/repair2.json',
    'reports/research/W20ScalarT240ScalarSuffix/semantic-review-reconciliation.json',
    'reports/research/W20ScalarT240ScalarSuffix/verification.json',
    'reports/research/W20PrefixPhysical/failed-2c093.log',
    'reports/research/W20PrefixPhysical/failed-df58.log',
    'reports/research/W20PrefixPhysical/repair-2c093.json',
    'reports/research/W20PrefixPhysical/repair-df58.json',
    'reports/research/W20PrefixPhysical/source_manifest.json',
    'reports/research/W20PrefixPhysical/verification.json',
    'reports/research/W20ScalarT240PhaseMass/canonical-policy-failure.json',
    'reports/research/W20ScalarT240PhaseMass/isolated-manifest.json',
    'reports/research/W20ScalarT240PhaseMass/isolated-verification.json',
    'reports/research/W20ScalarT240PhaseMass/source-review.json',
    'reports/research/W20ScalarT240PhaseMass/verification.json',
    'reports/research/W20Assembly/failed-3e34.log',
    'reports/research/W20Assembly/failed-cf2308.log',
    'reports/research/W20Assembly/repair-3e34.json',
    'reports/research/W20Assembly/source-specification-review.json',
    'reports/research/W20Assembly/source_manifest.json',
    'reports/research/W20Assembly/verification-fresh-e5c5b8d.json',
    'reports/research/W20Assembly/verification.json',
    'research/checkpoints/494839-w20-assembly/source-manifest.json',
    'research/checkpoints/494839-w20-assembly/independent_audit/audit-receipt.json',
    'reports/research/Actual196ObservationObstructions/maintenance_verification.json',
    'reports/research/Actual196ObservationObstructions/source_manifest.json',
    'reports/research/Actual196ObservationObstructions/verification.json',
    'reports/research/F86UniformCaps/merged773/source_binding.json',
    'reports/research/F86UniformCaps/merged773/verification.json',
    'reports/research/F86UniformCaps/merged773/verification.log',
    'reports/research/F86UniformCaps/publication_verification.json',
    'reports/research/F86UniformCaps/verification.json',
    'reports/research/F86UniformCaps/verification.log',
    'reports/research/W20ScalarT240ChargeQuotient/verification.json',
    'reports/research/W20ScalarT240FourthPhysical/verification.json',
    'research/checkpoints/f86-offline-20261224/continuation.json',
    'research/checkpoints/f86-offline-20261224/recover.py',
    'research/checkpoints/f86-spatial-bulk-20261224/intake.json',
    'research/checkpoints/f86-spatial-bulk-20261224/control.py',
    'research/checkpoints/f86-middle-lap-20261224/intake.json',
    'research/checkpoints/f86-middle-lap-20261224/control.py',
    'reports/research/W20PairedEndSupport/failed-59aa99a4.log',
    'reports/research/W20PairedEndSupport/source_manifest.json',
    'reports/research/W20PairedEndSupport/verification-fresh-c9b315c5.json',
    'reports/research/W20PairedEndSupport/verification.json',
    'research/checkpoints/494839-w20-paired-ends/MANIFEST.json',
    'research/checkpoints/494839-w20-paired-ends/INDEPENDENT_SOURCE_REVIEW.json',
    'reports/research/Actual196FoldedDFAMinimumStates/canonical_publication_summary.json',
    'reports/research/Actual196FoldedDFAMinimumStates/canonical_source_comparison.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_FinitePrefixCertificate_Certificate.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_FinitePrefixCertificate_Core.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_NativeRefinements_Candidate110Negative.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_Checks.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_ChecksParts_Negative01.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_ChecksParts_Negative02.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_ChecksParts_Negative03.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_ChecksParts_Negative04.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_ChecksParts_Negative05.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_ChecksParts_Negative06.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_ChecksParts_Negative07.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_ChecksParts_Negative08.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_ChecksParts_SelectedRows.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_Data.json',
    'reports/research/Actual196FoldedDFAMinimumStates/local_receipts/P196_FoldedDFAMonitor_TwentyStateLowerBound_GenericMinimumStates.json',
    'reports/research/Actual196FoldedDFAMinimumStates/publication_manifest.json',
    'reports/research/Actual196FoldedDFAMinimumStates/source_manifest.json',
    'reports/research/Actual196FoldedDFAMinimumStates/verification.json',
    'reports/research/W20ScalarT240FifthPhysical/verification.json',
}
MAINTENANCE_AUDIT_NAMES = {
    'computational_repairs.json', 'consolidation-verification.json', 'external_citations.json',
    'independent_review.json', 'lean_ci_verification.json', 'lean_input_manifest.json',
    'lean_verification.json', 'paper_artifacts.json', 'verifier_regression.json',
    'archive_crosscheck.json', 'checkpoint_audit.json', 'checkpoint_inventory.tsv',
    'external_link_checks.json', 'external_links.tsv', 'frozen_source_map.tsv',
    'missing_evidence_history.json', 'original-tree.tsv', 'preservation_changes.json',
    'reference_audit.json', 'archived_source_rules.json', 'archive_ci_tooling.json',
    'active_integration_binding.json',
    'archived_lean_paths.json', 'n76-flat-completeness-independent-643.json',
}
SCOPE_PASSAGE = re.compile(
    r'\b(?:not (?:yet )?(?:proved|proven|formalized|claimed|supplied)|'
    r'outside (?:the )?(?:scope|bundle|package)|remaining|unresolved|unformalized|'
    r'conjecture|undecided|open (?:problem|question|construction)|no (?:decimal )?witness)\b', re.I)
FAILURE_PASSAGE = re.compile(
    r'\b(?:refuted|counterexample|incorrect|failed|unsound|superseded|historical)\b', re.I)


def git(*args):
    return subprocess.check_output(['git', '-C', str(ROOT), *args])

def module_path(module):
    return 'lean/' + module.replace('.', '/') + '.lean'

def load_registry(*, include_raw=False):
    raw_data = decode_registry((ROOT / 'lean/registry.json').read_text(), 'lean/registry.json')
    data = english_registry_document(ROOT, 'lean/registry.json', raw_data)
    projects = dict(data['projects'])
    raw_projects = dict(raw_data['projects'])
    origins = {name: 'lean/registry.json' for name in projects}
    for path in fragment_paths(ROOT / 'lean/registry.d'):
        name, entry = parse_fragment(path.read_text(), path)
        relative = path.relative_to(ROOT).as_posix()
        presentation = english_registry_document(ROOT, relative, {name: entry})
        if name in projects:
            raise ValueError(f'Duplicate registered project: {name}')
        projects[name] = presentation[name]
        raw_projects[name] = entry
        origins[name] = relative
    return (projects, origins, raw_projects) if include_raw else (projects, origins)

def active_lean_source(path):
    """Only sources in the active Lean root require active module registration."""
    return path.startswith('lean/') and path.endswith('.lean')


def kind(path):
    p = Path(path)
    if path in GENERATED: return 'generated-index'
    if path in BINDING_METADATA: return 'generated-input-binding'
    if p.suffix == '.lean': return 'lean-source'
    if path.endswith('.lean.in'): return 'lean-source-template'
    if path.startswith('lean/registry'): return 'endpoint-registry'
    if path.lower().endswith(ARCHIVE_SUFFIXES): return 'archive'
    if p.name.lower() == 'readme.md': return 'project-guide'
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

def subject_label(name):
    """Make an already semantic path component readable without guessing scope."""
    name = re.sub(r'([A-Z]+)([A-Z][a-z])', r'\1 \2', name)
    name = re.sub(r'([a-z0-9])([A-Z])', r'\1 \2', name)
    name = clean(re.sub(r'[-_]+', ' ', name))
    return name[:1].upper() + name[1:]


def project_display_metadata(name, entry, registry):
    """Keep registry identity separate from subject-based reader navigation."""
    path = Path(registry)
    parts = path.parts
    if parts[:2] == ('lean', 'registry.d'):
        display_name = subject_label(path.stem)
        subject = '/'.join(parts[2:-1])
    else:
        # The aggregate registry remains supported for unmigrated fixtures and
        # consumers. An explicit title is authoritative when no subject path exists.
        display_name = clean(entry.get('title') or name)
        subject = ''
    return {'display_name': display_name, 'subject': subject,
            'citation_anchor': anchor(name)}


def project_link(name, navigation=None):
    if navigation is None:
        page = 'DRAFT_INDEX.md' if name.startswith('Drafts.') else 'RESEARCH_INDEX.md'
        return f'[{name}]({page}#{anchor(name)})'
    project = navigation[name]
    page = 'DRAFT_INDEX.md' if project['draft'] else 'RESEARCH_INDEX.md'
    return f'[{escape(project["display_name"])}]({page}#{project["citation_anchor"]})'


def project_heading_plan(projects):
    """Keep every historical citation attached to its own semantic section."""
    def slug(title):
        title = html.unescape(re.sub(r'<[^>]+>', '', title)).lower()
        return ''.join(char for char in title if char.isalnum() or char in ' _-').replace(' ', '-')

    plan = {}
    for draft, page_title in ((False, 'Research index'), (True, 'Registered draft index')):
        rows = [row for row in projects if row['draft'] == draft]
        reserved = {row['citation_anchor']: row['name'] for row in rows}
        if len(reserved) != len(rows):
            raise ValueError('Distinct projects have the same preserved citation anchor')
        used = {slug(page_title)}
        if used.intersection(reserved):
            raise ValueError('A project citation collides with the catalog page title')
        repetitions = collections.Counter(slug(row['display_name']) for row in rows)
        for row in rows:
            title = row['display_name']
            subject = ' / '.join(subject_label(part) for part in row['subject'].split('/') if part)
            qualified = title + ' — ' + (subject or 'Aggregate registry')
            if repetitions[slug(title)] > 1:
                title = qualified
            number = 1
            while slug(title) in used or (slug(title) in reserved and reserved[slug(title)] != row['name']):
                title = qualified if number == 1 else qualified + f' ({number})'
                number += 1
            target = slug(title)
            used.add(target)
            plan[row['name']] = (title, target)
    return plan


def json_text(value, *, compact=False):
    """Preserve every JSON value; compact machine catalogs without formatting overhead."""
    return json.dumps(value, ensure_ascii=False, indent=None if compact else 2,
                      separators=(',', ':') if compact else None, sort_keys=True) + '\n'
def csv_text(rows, fields):
    output = io.StringIO(newline='')
    writer = csv.DictWriter(output, fieldnames=fields, lineterminator='\n')
    writer.writeheader(); writer.writerows(rows)
    return output.getvalue()


def migrated_markdown_links(document, text, migration):
    """Update generated navigation links without rewriting quoted claim prose."""
    if not migration.present:
        return text
    def replace(match):
        label, href = match.groups()
        angled = href.startswith('<') and href.endswith('>')
        value = href[1:-1] if angled else href
        target, separator, fragment = value.partition('#')
        if not target or '://' in target or target.startswith(('mailto:', '/')):
            return match.group(0)
        original = os.path.normpath(str(Path(document).parent / target))
        if original not in migration.moves:
            return match.group(0)
        current = migration.resolve(original)
        relative = os.path.relpath(current, Path(document).parent).replace(os.sep, '/')
        value = relative + (separator + fragment if separator else '')
        return '[' + label + '](' + ('<' + value + '>' if angled else value) + ')'
    return source_coverage.LINK.sub(replace, text)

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

def source_review_description(source, project_navigation=None):
    """Compact links in Markdown; complete scopes and passages remain in JSON."""
    parts, presentation, locations = [], [], collections.defaultdict(set)
    for row in source.get('audit_rows', []):
        locations[row['audit']].add(row['line'])
    for row in source.get('existing_coverage_assessments', []):
        locations[row['audit']].add(row['line'])
    primary = source.get('coverage_assessment', {})
    if primary.get('evidence') and primary.get('line'):
        locations[primary['evidence']].add(primary['line'])
    if source.get('canonical_source'):
        parts.append('Canonical source: ' + link(source['canonical_source']) + '.')
    if source.get('text_source_path'):
        presentation.append('English reading copy: ' + link(source['text_source_path']) +
                            '. Displayed passages cite that copy; the original source identity is retained.')
    if source.get('content_type') == 'lean-source-snapshot':
        presentation.append('Preserved Lean source snapshot; code-comment excerpts are omitted. '
                            'Existing source status and evidence are retained.')
    for audit, numbers in sorted(locations.items()):
        parts.append(link(audit, Path(audit).name) + ' lines ' + ', '.join(map(str, sorted(numbers))) + '.')
    review = source.get('curated_review', {})
    if review:
        parts.append(link(source_coverage.ANNOTATION_PATH, 'Reviewed scope') +
                     ('; ' + str(len(source.get('specific_remaining_obligations', []))) +
                      ' exact remaining clauses.' if source.get('specific_remaining_obligations') else '.'))
        if review.get('correction_kind'):
            parts.append('Correction: ' + review['correction_kind'] + '.')
    if source.get('open_research_separate_from_formalization'):
        parts.append('Open construction recorded separately from proof conversion.')
    if source.get('origin_mappings'):
        parts.append('Explicit registry origin: ' + ', '.join(
            project_link(name, project_navigation) for name in sorted({m['project'] for m in source['origin_mappings']})) +
            '; only its exact scope is covered.')
    for key, description in (('scope_and_open_passages', 'Scope/open passages'),
                             ('failure_and_correction_passages', 'Failure/correction mentions')):
        rows = source.get(key, [])
        if rows:
            numbers = sorted({row.get('text_source_line', row['line']) for row in rows})
            shown = ', '.join(map(str, numbers[:6]))
            if len(numbers) > 6: shown += f'; {len(numbers) - 6} more in source record'
            parts.append(description + ' at source lines ' + shown + '.')
    if source.get('text_extracted') is False:
        parts.append('Original PDF bytes retained; an explicit manual source review is recorded above.'
                     if review.get('manual_review') else
                     'PDF bytes inventoried; text has not been extracted or statement-reviewed.')
    if not parts:
        # Older records without precise citation metadata must retain their
        # complete assessment and clauses, rather than lose them during grouping.
        if (primary.get('assessment') or source.get('specific_remaining_obligations')
                or source.get('existing_coverage_assessments')):
            return ' '.join(presentation + [source_coverage.coverage_summary(source)])
        if source['status'] == 'historical-research-record':
            return ' '.join(presentation + ['Historical tasks require reconciliation with current checkpoints.'])
        if source.get('record_kind') == 'plain-text-record':
            return ' '.join(presentation + ['Raw record: bound, experiment and report need review.'])
        return ' '.join(presentation + ['Review exact claims and candidate endpoints; source correspondence remains unresolved.'])
    return ' '.join(presentation + parts)


def render_backlog_queue(backlog, group_plain_text=False, project_navigation=None):
    """Return grouped navigation and one compact row for every source record."""
    sections = group_backlog(backlog, group_plain_text=group_plain_text)
    record_unit = 'source records' if group_plain_text else 'source documents'
    overview = ['## Queue overview\n',
                f'Each of the **{len(backlog):,} {record_unit}** appears in exactly one section below. '
                'These counts describe documents, not distinct unproved theorems or individual remaining obligations. '
                'Exact scope passages, corrections and remaining clauses are retained in sources.json.gz and audits.json.\n',
                '| Review area | Source documents |\n| --- | ---: |']
    queue = ['## Source queue\n']
    for section in sections:
        overview.append(f'| [{escape(section["title"])}](#{section["anchor"]}) | {len(section["sources"]):,} |')
        plain_text = section['status'] == 'plain-text-records'
        queue.extend([f'<a id="{section["anchor"]}"></a>\n',
                      f'### {section["title"]}\n',
                      (f'**Record collection:** {section["status"]}. Individual statuses remain below. **Records:** {len(section["sources"]):,}.\n'
                       if plain_text else
                       f'**Coverage status:** ' + chr(96) + section['status'] + chr(96) +
                       f'. **Source documents:** {len(section["sources"]):,}.\n'),
                      ('| Source | Coverage status | Assessment / scope evidence | Candidate Lean groups |\n'
                       '| --- | --- | --- | --- |' if plain_text else
                       '| Source | Assessment / scope evidence | Candidate Lean groups |\n'
                       '| --- | --- | --- |')])
        for source in section['sources']:
            assessment = source_review_description(source, project_navigation)
            candidates = ', '.join(project_link(name, project_navigation) for name in source['candidate_projects']) or 'No candidate located'
            status_cell = source['status'] + ' | ' if plain_text else ''
            queue.append(f'| {link(source["path"])} | {status_cell}{escape(assessment)} | {candidates} |')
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

def audit_state(mapping, qualification='', known_projects=()):
    """Interpret explicit audit wording without treating silence as a proof.

    A state applies only to the row's stated mathematical scope. In particular,
    an absent decimal witness is a scope boundary, not an omitted Lean theorem.
    """
    primary = source_coverage.plain(mapping)
    extra = source_coverage.plain(qualification)
    body = primary + ' ' + extra
    if re.match(r'Computed source\b', primary, re.I): return 'computed'
    if re.match(r'Cross-reference\b', primary, re.I): return 'cross-reference'
    if re.match(r'(?:Open[.: ]|Unmapped\b|Audited open\b)', primary, re.I):
        return 'open'
    if re.search(r'\bno (?:complete |registered |matching )*(?:Lean (?:mapping|endpoint|formalization)|'
                 r'formal (?:mapping|coverage)|registered endpoint)\b', primary, re.I):
        return 'open'
    incomplete = (
        r'\b(?:partially formalized|formalized subset|partial (?:coverage|formalization))\b|'
        r'\b(?:not|never)\s+(?:(?:yet|separately|fully|completely)\s+)*(?:formalized|formalised|converted|certified)\b|'
        r'\bremain(?:s)?\s+(?:open|unformalized|unproved|unconverted|separate|computational)\b|'
        r'\bremaining\s*[:.]|'
        r'\b(?:RLE|semantics|controls?|counts?|census|experiments?|implementation|benchmarks?|'
        r'Aho|sharp(?:er)? thresholds?)\b[^.]{0,180}\b(?:separate|excluded|outside|not included)\b|'
        r'\b(?:separate|excluded)\b[^.]{0,100}\b(?:controls?|counts?|census|experiments?|implementation|Aho)\b'
    )
    if re.search(incomplete, body, re.I): return 'partial'
    if re.search(r'\b(?:formalized|formalised|proved|proves|completed|completes|covered|'
                 r'formalizes|registered|Lean[- ]verified|Lean endpoints?)\b', primary, re.I):
        return 'scoped'
    if known_projects and source_coverage.KeyMatcher(known_projects).findall(primary):
        return 'scoped'
    return 'review'


def existing_coverage(migration=None):
    """Reuse all four maintained statement tables, retaining every exact row.

    The latest row in the primary table remains the source's primary assessment.
    Supplementary tables add scope evidence; they do not overwrite that review.
    """
    out = {}
    migration = migration if migration is not None else load_migration(ROOT)
    listed = set(git('ls-files', '--cached', '--others', '--exclude-standard', '-z').decode().split('\0')) - {''}
    paths = {p for p in listed if p.endswith(TEXT_SUFFIXES + ('.pdf',))
             and p not in GENERATED and (ROOT / p).is_file()}
    moves = source_coverage.document_moves(ROOT, migration)
    former = {new: old for old, new in moves.items()}
    by_stem = collections.defaultdict(set)
    for path in paths:
        by_stem[Path(path).stem].add(path)
        by_stem[Path(migration.original_path(path)).stem].add(path)
        by_stem[Path(former.get(path, path)).stem].add(path)
    stem_matcher = source_coverage.KeyMatcher(by_stem)
    for original_audit in STATEMENT_AUDITS:
        audit_name = migration.resolve(original_audit)
        audit = ROOT / audit_name
        if not audit.is_file():
            if original_audit == STATEMENT_AUDITS[0]:
                raise ValueError(f'Missing primary statement audit: {audit_name}')
            continue  # Small isolated fixtures may omit the supplementary reports.
        section, previous = '', set()
        for number, line in enumerate(audit.read_text(encoding='utf-8').splitlines(), 1):
            if line.startswith('#'):
                section, previous = line.lstrip('# ').strip(), set()
            if not line.startswith('|'): continue
            cells = source_coverage.table_cells(line)
            if (len(cells) < 2 or source_coverage.is_registry_count_row(cells) or
                    all(re.fullmatch(r':?-+:?', cell.replace(' ', '')) for cell in cells)):
                continue
            first, targets = cells[0], set()
            if source_coverage.plain(first).casefold() in (
                    'source', 'source statement', 'source result', 'source and paper claims'):
                continue
            for _, href in source_coverage.LINK.findall(first):
                href = href.split('#', 1)[0].strip('<>')
                if '://' in href or not href.endswith(TEXT_SUFFIXES + ('.pdf',)): continue
                path = source_coverage.resolve_document_link(ROOT, audit_name, href, migration)
                if path is None: continue
                if path not in paths:
                    raise ValueError(f'Coverage assessment points to missing source: {path}')
                targets.add(path)
            for path in re.findall(r'(?:reports|results|calculation|sprint|docs|research|reproduction)/[A-Za-z0-9_./+%-]+\.(?:md|txt|rst|tex|pdf)', first):
                path = migration.resolve(moves.get(path, path))
                if path in paths: targets.add(path)
            if not targets:
                for stem in stem_matcher.findall(first): targets.update(by_stem[stem])
            if not targets and re.match(r'Same source\b', source_coverage.plain(first), re.I):
                targets = previous.copy()
            targets.discard(audit_name)
            if not targets: continue
            previous = targets.copy()
            if original_audit.endswith('RecentAudit.md') and len(cells) >= 4:
                statement, mapping, qualification = cells[1], cells[2], ' | '.join(cells[3:])
            elif original_audit.endswith('AutomatonAudit.md') and len(cells) >= 3:
                statement, mapping, qualification = cells[1], cells[2], ' | '.join(cells[3:])
            else:
                statement, mapping, qualification = first, cells[1], ' | '.join(cells[2:])
            row = {'id': f'{audit_name}:{number}', 'audit': audit_name, 'line': number,
                   'section': section, 'sources': sorted(targets), 'source_label': clean(first),
                   'statement': clean(statement), 'mapping': clean(mapping),
                   'qualification': clean(qualification), 'cells': cells,
                   'coverage_state': audit_state(mapping, qualification)}
            for path in sorted(targets):
                entry = out.setdefault(path, {'audit_rows': []})
                entry['audit_rows'].append(row)
                if original_audit == STATEMENT_AUDITS[0] or 'assessment' not in entry:
                    entry.update(assessment=clean(mapping), hints=clean(qualification),
                                 evidence=audit_name, line=number)
    return out


# These research packages retain complete reproduction trees after the sprint
# migration. Other research roots and historical checkpoints are not bundles.
RESEARCH_COMPUTATION_BUNDLES = frozenset({
    'research/prefixes/forward-core',
    'research/prefixes/forward-invariant-census',
    'research/prefixes/enriched-state-limits',
    'research/prefixes/cycle-anatomy',
    'research/prefixes/delay-witnesses',
    'research/prefixes/statement-fidelity',
    'research/certificates/prefix-chain-audit',
})


def computation_bundle(path, directory=False, migration=None):
    """Keep reproduction trees intact while giving each one a navigable home."""
    parts = Path(path).parts
    if parts and parts[0] == 'research':
        bundle = '/'.join(parts[:3])
        if bundle in RESEARCH_COMPUTATION_BUNDLES and (directory or len(parts) > 3):
            return bundle
        return None
    if not parts or parts[0] not in ('calculation', 'sprint', 'reproduction', 'results'):
        return None
    if parts[0] == 'results' and len(parts) < (3 if directory else 4):
        return None
    if migration is not None and migration.present:
        # Canonical subject trees use root / topic / reproduction-family.
        depth = min(3, len(parts) if directory else len(parts) - 1)
        return '/'.join(parts[:max(1, depth)])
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

def registry_source_links(projects, source_paths, migration=None):
    """Recover explicit source names in registry scopes in the reverse direction.

    A scope may cite a source while formalizing only a subset or explaining an
    exclusion. These are candidate relationships, never whole-paper coverage.
    Generic names such as README require an exact path to avoid linking every
    unrelated reproduction note with the same basename.
    """
    paths = set(source_paths)
    migration = migration if migration is not None else load_migration(ROOT)
    moves = source_coverage.document_moves(ROOT, migration)
    former = {new: old for old, new in moves.items()}
    named = collections.defaultdict(set)
    generic = {'readme', 'report', 'notes', 'final', 'target', 'summary', 'plan',
               'results', 'log', 'status', 'todo', 'ideas', 'changelog', 'instructions',
               'index', 'main', 'proof', 'proofs', 'data', 'checkpoints', 'expected', 'controls'}
    for path in paths:
        for p in {Path(path), Path(migration.original_path(path)), Path(former.get(path, path))}:
            if p.stem.lower() in generic:
                continue
            named[p.name].add(path)
            if p.suffix in ('.md', '.rst', '.tex'):
                named[p.stem].add(path)
    links = collections.defaultdict(set)
    for project, entry in projects.items():
        scope = entry.get('scope', '')
        for token in re.findall(r'\b[A-Za-z][A-Za-z0-9_.-]*', scope):
            for path in named.get(token.rstrip('.,;:'), ()):
                links[path].add(project)
        for token in re.findall(r'(?:\./|\.\./)?(?:reports|results|calculation|sprint|docs|research|reproduction)/[A-Za-z0-9_./+-]+', scope):
            path = os.path.normpath(token.lstrip('./').rstrip('.,;:'))
            if path == '..' or path.startswith('../'):
                continue
            path = migration.resolve(moves.get(path, path))
            if path in paths:
                links[path].add(project)
    return links


def registry_origin_links(projects, origins, source_paths, migration=None):
    """Resolve explicit current origin.source documents, preserving old provenance.

    Historical [Git ref, old Lean path] pairs are not current-file references.
    Bare document names resolve only when the basename is unique.
    """
    paths = set(source_paths)
    migration = migration if migration is not None else load_migration(ROOT)
    moves = source_coverage.document_moves(ROOT, migration)
    former = {new: old for old, new in moves.items()}
    by_name = collections.defaultdict(set)
    for path in paths:
        by_name[Path(path).name].add(path)
        by_name[Path(migration.original_path(path)).name].add(path)
        by_name[Path(former.get(path, path)).name].add(path)
    links = collections.defaultdict(list)
    for name, entry in sorted(projects.items()):
        origin = entry.get('origin') or {}
        raw = origin.get('source', []) if isinstance(origin, dict) else []
        values = [raw] if isinstance(raw, str) else raw if isinstance(raw, list) else []
        for reference in values:
            if not isinstance(reference, str): continue
            value = reference.strip().strip(chr(96)).split('#', 1)[0]
            if not value.endswith(TEXT_SUFFIXES + ('.pdf',)): continue
            value = value.removeprefix('./')
            value = source_coverage.resolve_reference(value, migration)
            value = moves.get(value, value)
            candidates = {value} if value in paths else by_name.get(value, set()) if '/' not in value else set()
            if len(candidates) > 1:
                raise ValueError(f'Ambiguous registry origin document: {name}: {reference}')
            if not candidates:
                if value.startswith(('reports/', 'results/', 'docs/', 'calculation/', 'sprint/', 'research/', 'reproduction/')):
                    raise ValueError(f'Missing registry origin document: {name}: {reference}')
                continue  # An old proof-tree path is retained in origin, not reinterpreted.
            path = next(iter(candidates))
            links[path].append({
                'project': name, 'registry': origins[name], 'source_reference': reference,
                'evidence': 'registry origin.source', 'scope': entry.get('scope', ''),
                'qualification': 'Explicit source relationship; only the exact registered scope is formalized. '
                                 'This does not assert complete-document coverage.',
            })
    return links


def consolidation_aliases(paths, migration=None):
    """Read the single maintained consolidation ledger; do not infer aliases."""
    migration = migration if migration is not None else load_migration(ROOT)
    ledger = ROOT / migration.resolve('docs/consolidation.json')
    if not ledger.is_file(): return {}
    aliases = {}
    for item in json.loads(ledger.read_text(encoding='utf-8')).get('aliases', []):
        alias, canonical = migration.resolve(item['alias']), migration.resolve(item['canonical'])
        if alias in aliases: raise ValueError(f'Duplicate consolidation alias: {alias}')
        if alias not in paths or canonical not in paths:
            raise ValueError(f'Consolidation alias has a missing current path: {alias} -> {canonical}')
        aliases[alias] = canonical
    return aliases


def source_passages(text, pattern):
    """Keep exact line evidence; a mention is not a judgment about every claim."""
    return [{'line': number, 'text': line.strip()}
            for number, line in enumerate(text.splitlines(), 1) if pattern.search(line)]


def english_source_documents(texts):
    """Return only validated frozen-document to English-companion mappings.

    The byte inventory and classification continue to use original sources.
    This mapping affects readable catalog text, never mathematical ownership or
    proof status. Small standalone catalog fixtures need no exceptions manifest.
    """
    manifest = ROOT / EXCEPTION_MANIFEST
    if not manifest.exists() and not manifest.is_symlink():
        return {}
    allowed, errors = validate_exceptions(ROOT, sorted(texts), [])
    if errors:
        raise ValueError('Invalid English source mapping: ' +
                         '; '.join(error.format() for error in errors))
    rows = json.loads(manifest.read_text())['exceptions']
    return {row['path']: row['english_companion'] for row in rows if row['path'] in allowed}

def readable_source_fields(source, original, companion, companion_path, companion_sha256):
    """Route prose to a line-preserving reading copy after classification.

    Original line numbers remain available for the byte-bound source. Additional
    text_source_line values locate the displayed English strings in the reading
    copy. No source status, labels, project ownership or proof fields are changed.
    """
    lines = companion.splitlines()
    offset = 0
    if lines and lines[0].startswith('> **English reading copy.**'):
        offset = 1
        # Consume only the reading-copy separator. Further blank lines belong
        # to the frozen source and retain their original evidence coordinates.
        if offset < len(lines) and not lines[offset].strip():
            offset += 1
    display_lines = lines[offset:]
    original_lines = original.splitlines()
    if len(display_lines) != len(original_lines):
        raise ValueError('English companion must preserve source body line correspondence: ' + companion_path)
    heading = re.search(r'^#{1,3}\s+(.+)', '\n'.join(display_lines), re.M)
    source['title'] = heading.group(1).strip() if heading else Path(source['path']).stem
    source['text_source_path'] = companion_path
    source['text_source_sha256'] = companion_sha256
    source['prose_extracted'] = True
    # Coverage enrichment removes its generated annotation banner before
    # numbering label/claim evidence. Preserve that existing numbering contract.
    original_body = source_coverage.BANNER.sub('', original).splitlines()
    # Reinsert a line terminator so a final empty logical line survives.
    # This also leaves empty documents and documents without an EOF newline valid.
    display_text = '\n'.join(display_lines) + ('\n' if display_lines else '')
    display_body = source_coverage.BANNER.sub('', display_text).splitlines()
    if len(original_body) != len(display_body):
        raise ValueError('English companion changes the annotated source body: ' + companion_path)
    body_line_map = []
    body_cursor = 0
    for number, line in enumerate(display_lines, 1):
        if body_cursor < len(display_body) and line == display_body[body_cursor]:
            body_line_map.append(number + offset)
            body_cursor += 1
    if len(body_line_map) != len(display_body):
        raise ValueError('Cannot locate English companion body lines: ' + companion_path)
    for key, line_key in (('scope_and_open_passages', 'line'),
                          ('failure_and_correction_passages', 'line'),
                          ('label_evidence', 'line_in_original_body'),
                          ('claim_headings', 'line_in_original_body')):
        for row in source.get(key, []):
            index = row[line_key] - 1
            old_lines, new_lines = ((original_lines, display_lines) if line_key == 'line'
                                    else (original_body, display_body))
            if not 0 <= index < len(old_lines) or row['text'] != old_lines[index].strip():
                raise ValueError('Source excerpt does not match its original line: ' + source['path'])
            row['text'] = new_lines[index].strip()
            row['text_source_line'] = index + 1 + offset if line_key == 'line' else body_line_map[index]

def suppress_source_code_excerpts(source):
    """Inventory source snapshots without presenting code comments as prose."""
    source['content_type'] = 'lean-source-snapshot'
    source['prose_extracted'] = False
    source['title'] = Path(source['path']).stem
    for key in ('scope_and_open_passages', 'failure_and_correction_passages',
                'label_evidence', 'claim_headings'):
        source[key] = []


def directory_context_index(source_paths):
    guide_names = {'readme.md', 'readme.txt', 'report.md', 'proof.md', 'notes.md',
                   'ideas.md', 'target.md', 'index.md', 'final.md', 'recovery.md', 'reproduction.md',
                   'checkpoint.md'}
    same_stem, guides = collections.defaultdict(list), collections.defaultdict(list)
    for path in sorted(source_paths):
        p = Path(path)
        same_stem[(p.parent, p.stem)].append(path)
        if p.name.lower() in guide_names: guides[p.parent].append(path)
    return same_stem, guides


def context_documents(path, source_paths, index=None):
    """Locate nearby explanations without asserting their claims cover an artifact."""
    target = Path(path)
    same_stem, guides = index if index is not None else directory_context_index(source_paths)
    related = [p for p in same_stem.get((target.parent, target.stem), ()) if p != path]
    if related: return related
    for parent in target.parents:
        nearby = [p for p in guides.get(parent, ()) if p != path]
        if nearby: return nearby
    return []


def file_evidence_status(path, row, source_paths, aliases, migration=None):
    migration = migration if migration is not None else load_migration(ROOT)
    original = migration.original_path(path)
    if path in GENERATED: return 'generated-navigation'
    if path in BINDING_METADATA: return 'migration-input-binding-metadata'
    if path in aliases: return 'compatibility-alias-to-canonical-source'
    if path.endswith('.lean'):
        return 'registered-lean-source' if active_lean_source(path) else 'unverified-lean-source'
    if path.startswith('lean/registry'): return 'registered-statement-contract'
    if path in source_paths: return 'source-status-in-sources-json'
    if row['kind'] == 'archive': return 'archive-outside-active-build'
    if (path in MAINTENANCE_EVIDENCE or original in MAINTENANCE_EVIDENCE or
            (original.startswith('docs/audit/') and Path(original).name in MAINTENANCE_AUDIT_NAMES) or
            path.startswith(('tools/', '.github/')) or row['kind'] == 'project-configuration'):
        return 'maintenance-or-build-input'
    return 'artifact-needs-statement-mapping'


def source_fingerprint(files):
    """Fingerprint source bytes, excluding named outputs and their exact map."""
    digest = hashlib.sha256()
    for row in sorted(files, key=lambda row: row['path']):
        if row['path'] not in GENERATED | BINDING_METADATA:
            if not row['sha256']: raise ValueError(f'Missing source digest: {row["path"]}')
            digest.update((row['path'] + '\0' + row['sha256'] + '\0').encode('utf-8'))
    return digest.hexdigest()


def endpoint_index(projects):
    """One row per unique declaration; never guess its defining module."""
    grouped = collections.defaultdict(list)
    for project in projects:
        for endpoint in set(project['endpoints']): grouped[endpoint].append(project)
    return [{
        'endpoint': endpoint,
        'registered_projects': ';'.join(sorted(p['name'] for p in owners)),
        'declared_definition_modules': ';'.join(sorted({p['endpoint_modules'][endpoint]
            for p in owners if endpoint in p.get('endpoint_modules', {})})),
        'entry_modules': ';'.join(sorted({module for p in owners for module in p['roots']})),
        'registries': ';'.join(sorted({p['registry'] for p in owners})),
    } for endpoint, owners in sorted(grouped.items())]


def all_audit_rows(sources):
    rows = {}
    for source in sources:
        for row in source.get('audit_rows', []):
            if row['id'] in rows and rows[row['id']] != row:
                raise ValueError(f'Conflicting statement audit identity: {row["id"]}')
            rows[row['id']] = row
    return sorted(rows.values(), key=lambda row: (row['audit'], row['line']))


def compressed_leaf_stats(payload, suffix):
    """Hash/count bounded output chunks; validate all members before returning."""
    digest, size = hashlib.sha256(), 0
    if suffix == '.gz':
        # GzipFile validates each trailer and supports the existing zero padding.
        with gzip.open(io.BytesIO(payload), 'rb') as stream:
            while chunk := stream.read(ARCHIVE_READ_CHUNK_BYTES):
                digest.update(chunk)
                size += len(chunk)
        return size, digest.hexdigest()

    # The whole-input bz2/lzma helpers can ignore a corrupt later member.
    # Decode each member explicitly, including all bytes after its trailer.
    if not payload and suffix == '.xz':
        raise EOFError('Compressed data ended before the end-of-stream marker was reached')
    offset = 0
    view = memoryview(payload)
    while offset < len(payload):
        is_xz = suffix == '.xz' and payload.startswith(b'\xfd7zXZ\x00', offset)
        decoder = bz2.BZ2Decompressor() if suffix == '.bz2' else lzma.LZMADecompressor()
        while not decoder.eof:
            data = b''
            if decoder.needs_input:
                if offset == len(payload):
                    raise EOFError('Compressed data ended before the end-of-stream marker was reached')
                end = min(offset + ARCHIVE_READ_CHUNK_BYTES, len(payload))
                data = view[offset:end]
                offset = end
            chunk = decoder.decompress(data, max_length=ARCHIVE_READ_CHUNK_BYTES)
            digest.update(chunk)
            size += len(chunk)
        offset -= len(decoder.unused_data)
        del decoder
        if is_xz:
            # XZ format section 2.2 permits zero padding in multiples of four.
            padding_start = offset
            while offset < len(payload) and payload[offset] == 0:
                offset += 1
            if (offset - padding_start) % 4:
                raise ValueError('XZ stream padding is not a multiple of four bytes')
    # Empty bz2 input retains the existing empty-output behavior.
    return size, digest.hexdigest()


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
        def add(member, content=b'', entry_type='file', link_target='', *, file_stats=None):
            occurrences[member] += 1
            occurrence = occurrences[member]
            serials[top] += 1
            # Archive path plus storage-order ordinal is unambiguous even for
            # duplicate names; archive_sha256 separately pins the exact bytes.
            member_id = json.dumps([top, serials[top]], ensure_ascii=False, separators=(',', ':'))
            is_lean = entry_type == 'file' and member.endswith('.lean')
            if file_stats is not None:
                if entry_type != 'file' or is_lean or member.lower().endswith(ARCHIVE_SUFFIXES):
                    raise ValueError('Streamed statistics require an ordinary archive leaf')
                size, digest = file_stats
            else:
                size = len(content) if entry_type == 'file' else 0
                digest = hashlib.sha256(content).hexdigest() if entry_type == 'file' else ''
            row = {'archive': top, 'archive_sha256': top_digest, 'container': container,
                   'member': member, 'occurrence': occurrence, 'member_id': member_id,
                   'entry_type': entry_type, 'bytes': size,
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
                    (('.gz', gzip.decompress), ('.bz2', bz2.decompress),
                     ('.xz', lzma.decompress)) if lower.endswith(suffix))
                member = Path(name).name[:-len(suffix)]
                if member.endswith('.lean') or member.lower().endswith(ARCHIVE_SUFFIXES):
                    add(member, decompressor(payload))
                else:
                    add(member, file_stats=compressed_leaf_stats(payload, suffix))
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

def source_status(path, text, mapped, coverage, projects, migration=None):
    migration = migration if migration is not None else load_migration(ROOT)
    original = migration.original_path(path)
    labels = source_labels(text)
    declared, _ = source_coverage.declared_labels(text)
    name = Path(original).stem if Path(original).stem in projects else Path(path).stem
    result_note = path.startswith('results/') or original.startswith('results/')
    assessment = coverage.get('assessment', '')
    if path.startswith(('tools/', '.github/')) or path in NAVIGATION_SOURCES or original in NAVIGATION_SOURCES:
        return 'navigation-or-maintenance', labels
    if path in HISTORICAL_RESEARCH_SOURCES or original in HISTORICAL_RESEARCH_SOURCES:
        return 'historical-research-record', labels
    if original == 'OPEN_PROBLEMS.md': return 'open-problems', labels
    # Preserve the published semantic reviews, which distinguish a theorem's
    # domain boundary from separate claims actually made by its source.
    if '**Registered mixed-claim source**' in assessment:
        if name not in projects or not result_note:
            raise ValueError(f'Mixed-claim source has no same-name registered result: {path}')
        return 'registered-result-with-separate-claims', labels
    if '**Registered scope reviewed**' in assessment:
        if name not in projects or not result_note:
            raise ValueError(f'Scope-reviewed source has no same-name registered result: {path}')
        return ('registered-draft' if projects[name].get('draft') else 'registered-result'), labels
    state = audit_state(assessment, coverage.get('hints', ''), projects) if assessment else None
    if state == 'computed': return 'computation-without-lean-mapping', labels
    if state == 'cross-reference': return 'source-cross-reference', labels
    states = {row['coverage_state'] for row in coverage.get('audit_rows', [])}
    if state: states.add(state)
    if 'partial' in states or ('open' in states and 'scoped' in states):
        return 'documented-formalized-subset', labels
    if 'open' in states: return 'unformalized-or-unmatched', labels
    if 'review' in states: return 'linked-lean-coverage-needs-review', labels
    if 'scoped' in states: return 'audited-statement-scope', labels
    if assessment: return 'linked-lean-coverage-needs-review', labels
    if name in projects and result_note and 'LEAN-VERIFIED' in declared:
        status = 'registered-draft' if projects[name].get('draft') else 'registered-result'
        if len(declared) > 1 or OPEN_OBLIGATION.search(text):
            status += '-with-separate-claims'
        return status, labels
    if mapped: return 'linked-lean-coverage-needs-review', labels
    if declared == ['COMPUTED']: return 'computation-without-lean-mapping', labels
    if 'PAPER PROOF' in declared: return 'paper-without-lean-mapping', labels
    if 'UNDECIDED' in declared or 'CONJECTURE' in declared: return 'open-or-mixed-research', labels
    if path.endswith(('.txt', '.log')): return 'plain-text-record-needs-review', labels
    if path.endswith('.pdf'): return 'unextracted-paper-needs-review', labels
    if path.startswith(('reports/', 'results/', 'calculation/', 'sprint/', 'research/', 'reproduction/', 'docs/', 'chain_hunt_')):
        return 'unclassified-research-needs-review', labels
    return 'navigation-or-maintenance', labels


def inventory():
    migration = load_migration(ROOT)
    if migration.present:
        errors = migration.validate()
        if errors:
            raise ValueError('Physical migration validation failed: ' + '; '.join(errors[:20]))
    presentations, origins, projects = load_registry(include_raw=True)
    print(f'[registry] {len(projects)} groups', flush=True)
    listed = set(git('ls-files', '--cached', '--others', '--exclude-standard', '-z').decode().split('\0')) - {''}
    def present(path):
        try: return path if (ROOT / path).lstat() else None
        except FileNotFoundError: return None  # A tracked deletion is not a current file.
    with ThreadPoolExecutor(max_workers=16) as pool:
        present_paths = {p for p in pool.map(present, sorted(listed)) if p}
    from checkpoint_snapshot_guard import require_no_nested_snapshot
    require_no_nested_snapshot(present_paths)
    paths = sorted((present_paths - OBSOLETE_OUTPUTS) | GENERATED)
    print(f'[files] {len(paths)} paths', flush=True)
    aliases = consolidation_aliases(set(paths), migration)
    # Diagnostic logs become source records only through an explicit maintained
    # review. Other logs remain byte-inventoried artifacts, not prose claims.
    annotation_path = ROOT / migration.resolve(source_coverage.ANNOTATION_PATH)
    annotation = source_coverage.read_annotations(ROOT, migration) if annotation_path.is_file() else {}
    curated_logs = {p for p in annotation.get('reviewed_sources', {}) if p.endswith('.log')}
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
    active = {p for p in paths if active_lean_source(p)}
    historical_lean = catalog_archived_lean.load(ROOT, paths)
    excluded_lean = {p for p in paths if p.endswith('.lean')} - active
    registered = {module_path(m) for m in owners}
    if active != registered:
        raise ValueError(f'Lean registry mismatch: unregistered={sorted(active-registered)}, missing={sorted(registered-active)}')
    # The existing active-root gate remains literal. Other unregistered source
    # archives stay unverified; the named historical subset gets its exact
    # additional source/receipt/import-custody checks without active admission.
    if catalog_archived_lean.partition(active | set(historical_lean), registered, historical_lean) != active:
        raise ValueError('Archived Lean classification changed the active registry domain')
    def read_file(path):
        row = {'path': path,
               'kind': 'unverified-lean-source' if path in excluded_lean or path in historical_lean else kind(path),
               'entry_type': 'generated', 'bytes': '',
               'sha256': '', 'registered_projects': '', 'imports': '',
               'area': path.split('/', 1)[0] if '/' in path else 'root',
               'evidence_status': '', 'context_documents': '', 'canonical_alias': aliases.get(path, '')}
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
            if path in BINDING_METADATA:
                row.update(sha256='', entry_type='generated-input-binding')
            if (path.endswith(TEXT_SUFFIXES) or path in curated_logs) and row['entry_type'] == 'file':
                text = raw.decode('utf-8')
            if path.endswith('.pdf') and row['entry_type'] == 'file': text = ''  # Accounted, not text-extracted.
            if (path.endswith('.lean') or path in historical_lean) and row['entry_type'] == 'file':
                if path in active:
                    row['registered_projects'] = ';'.join(sorted(owners.get(path[5:-5].replace('/', '.'), [])))
                row['imports'] = ';'.join(lean_source.imports(raw.decode('utf-8')))
        return row, text
    with ThreadPoolExecutor(max_workers=16) as pool:
        for i, (row, text) in enumerate(pool.map(read_file, paths)):
            if i % 2000 == 0: print(f'[files] hashing {i}/{len(paths)}', flush=True)
            if row['sha256']: hashes[row['sha256']].append(row['path'])
            if text is not None: texts[row['path']] = text
            files.append(row)
    # Excluded drafts retain parsed imports without active admission. The
    # named, byte-pinned historical subset also checks its own original
    # provider universe; it can never satisfy a current active dependency.
    imports = [(row['path'], module) for row in files if row['path'] in active or row['path'] in historical_lean
               for module in row['imports'].split(';') if module]
    missing_imports = [(path, module) for path, module in imports
                       if path in active and (module == 'P196' or module.startswith('P196.')) and module_path(module) not in active]
    if missing_imports: raise ValueError(f'Missing repository Lean imports: {missing_imports}')
    catalog_archived_lean.check_imports(imports, active, historical_lean, module_path)
    coverage = existing_coverage(migration)
    print(f'[sources] {len(texts)} text documents; {len(coverage)} existing assessments', flush=True)
    pattern = re.compile(r'\b(?:Drafts\.)?[A-Za-z][A-Za-z0-9_]*\b')
    scope_links = registry_source_links(projects, texts, migration)
    origin_links = registry_origin_links(projects, origins, texts, migration)
    computation_aliases = collections.defaultdict(set)
    for old, move in migration.moves.items():
        bundle = computation_bundle(move['new_path'], migration=migration)
        if bundle:
            for parent in Path(old).parents:
                computation_aliases[parent.as_posix()].add(bundle)

    def computation_references(text):
        bundles = set()
        for candidate in re.findall(r'\b(?:calculation|sprint|reproduction|results|research)/[A-Za-z0-9_./+%-]+', text):
            candidate = os.path.normpath(candidate.rstrip('.,;:'))
            if candidate == '..' or candidate.startswith('../'):
                continue
            current = migration.resolve(candidate)
            if (ROOT / current).exists():
                bundle = computation_bundle(current, (ROOT / current).is_dir(), migration)
                if bundle:
                    bundles.add(bundle)
            else:
                bundles.update(computation_aliases.get(candidate, ()))
        return sorted(bundles)
    audit_matcher = source_coverage.KeyMatcher(projects)
    for assessment in coverage.values():
        for row in assessment.get('audit_rows', []):
            row['coverage_state'] = audit_state(row['mapping'], row['qualification'], projects)
            row['referenced_projects'] = sorted(set(audit_matcher.findall(
                row['mapping'] + ' ' + row['qualification'])))
    former = {new: old for old, new in source_coverage.document_moves(ROOT, migration).items()}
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
        original_stem = Path(migration.original_path(path)).stem
        if original_stem != Path(path).stem and original_stem in projects:
            evidence[original_stem].append('historical-name-registry')
        for name in scope_links.get(path, ()):
            evidence[name].append('registry-scope-names-source')
        for mapping in origin_links.get(path, ()):
            evidence[mapping['project']].append('registry-origin-source')
        mapped = set(evidence)
        status, labels = source_status(path, text, mapped, assessed, projects, migration)
        basis = ('Maintained statement assessment with exact row-level scope.' if assessed else
                 'Explicit source declarations and candidate relations; whole-source correspondence is not inferred.')
        if origin_links.get(path) and status == 'linked-lean-coverage-needs-review' and not assessed:
            status = 'documented-formalized-subset'
            basis = 'Registry origin.source explicitly identifies this source; only the exact registered subset is mapped.'
        if path in aliases:
            status = 'source-cross-reference'
            basis = 'Explicit compatibility redirect in docs/consolidation.json; follow its canonical source.'
        heading = re.search(r'^#{1,3}\s+(.+)', text, re.M)
        sources.append({'path': path, **({'former_path': former[path]} if path in former else {}),
                        'title': heading.group(1).strip() if heading else Path(path).stem,
                        'record_kind': 'plain-text-record' if path.endswith(('.txt', '.log')) else 'research-document',
                        'status': status, 'author_labels': labels, 'candidate_projects': sorted(mapped),
                        'candidate_project_evidence': {name: evidence[name] for name in sorted(evidence)},
                        'coverage_assessment': {key: value for key, value in assessed.items() if key != 'audit_rows'},
                        'classification_basis': basis, 'text_extracted': not path.endswith('.pdf'),
                        'audit_rows': assessed.get('audit_rows', []),
                        'origin_mappings': origin_links.get(path, []), 'canonical_source': aliases.get(path),
                        'scope_and_open_passages': source_passages(text, SCOPE_PASSAGE),
                        'failure_and_correction_passages': source_passages(text, FAILURE_PASSAGE),
                        'failure_or_correction_mentioned': bool(re.search(r'\b(refuted|counterexample|incorrect|failed|unsound|superseded|historical)\b', text, re.I)),
                        'open_obligation_mentioned': bool(OPEN_OBLIGATION.search(text)),
                        'computation_bundles': computation_references(text)})
    coverage_metadata = source_coverage.enrich_sources(ROOT, sources, texts, projects, origins, migration)
    # Every source record identifies the original file bytes. In particular,
    # unextracted PDFs must not inherit the digest of their empty text projection.
    source_hashes = {row['path']: row['sha256'] for row in files}
    english_sources = english_source_documents(texts)
    source_paths = set(texts)
    contexts = directory_context_index(source_paths)
    for source in sources:
        source['source_sha256'] = source_hashes[source['path']]
        if not source['source_sha256']:
            raise ValueError(f'Source record has no original-byte fingerprint: {source["path"]}')
        # Classification and source relationships above use unchanged raw registry scope.
        # Only the displayed scope in an already established origin link is translated.
        for mapping in source['origin_mappings']:
            mapping['scope'] = presentations[mapping['project']].get('scope', '')
        if source['path'] in english_sources:
            companion = english_sources[source['path']]
            readable_source_fields(source, texts[source['path']], texts[companion], companion,
                                   source_hashes[companion])
        if source['path'].lower().endswith('.lean.txt'):
            suppress_source_code_excerpts(source)
        if source['path'] in aliases:
            source['status'] = 'source-cross-reference'
            source['canonical_source'] = aliases[source['path']]
    for row in files:
        row['evidence_status'] = (historical_lean[row['path']][0] if row['path'] in historical_lean else
                                  file_evidence_status(row['path'], row, source_paths, aliases, migration))
        row['context_documents'] = ';'.join(context_documents(row['path'], source_paths, contexts))
    project_rows = []
    for name, entry in sorted(presentations.items()):
        display = project_display_metadata(name, entry, origins[name])
        project_rows.append({'name': name, 'registry': origins[name], **display,
                             'title': entry.get('title') or display['display_name'],
                             'scope': entry.get('scope', ''), 'draft': bool(entry.get('draft')),
                             'status': 'registered-draft' if entry.get('draft') else 'registered-result',
                             'roots': entry['roots'], 'modules': entry['modules'], 'endpoints': entry['endpoints'],
                             'endpoint_modules': entry.get('endpoint_modules', {}), 'claims': entry.get('claims', []),
                             'origin': entry.get('origin', {}),
                             'origin_sources': sorted(path for path, mappings in origin_links.items()
                                                      if any(item['project'] == name for item in mappings)),
                             'source_documents': [source['path'] for source in sources
                                                  if name in source['candidate_projects']
                                                  and source['status'] != 'navigation-or-maintenance'],
                             'registry_named_sources': sorted(path for path, names in scope_links.items() if name in names),
                             'related_sources': [s['path'] for s in sources if name in s['candidate_projects'] and s['status'] != 'navigation-or-maintenance']})
    # Release decoded source text before scanning archive contents.
    del texts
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
    audit_rows = all_audit_rows(sources)
    current_duplicates = [row for row in duplicates if len(row['paths']) > 1]
    summary = {'schema': 3, 'source_files': len(paths)-len(GENERATED), 'generated_indexes': len(GENERATED),
               'all_accounted_files': len(paths), 'active_lean_modules': len(active),
               'excluded_lean_sources': len(excluded_lean),
               'loose_archived_lean_files': len(historical_lean),
               'lean_scope_note': 'Registry and project-import checks cover .lean sources under lean/. Other .lean files remain fingerprinted and import-indexed as unverified-lean-source; this is not a proof-verification claim.',
               'registered_projects': len(projects), 'registered_draft_projects': sum(bool(p.get('draft')) for p in projects.values()),
               'endpoint_registrations_including_shared': sum(len(p['endpoints']) for p in projects.values()),
               'unique_endpoint_names': len({e for p in projects.values() for e in p['endpoints']}),
               'source_documents': len(sources), 'source_review_queue': len(backlog),
               'unextracted_pdf_sources': sum(not s['text_extracted'] for s in sources),
               'manually_reviewed_pdf_sources': sum(not s['text_extracted'] and
                   bool(s.get('curated_review', {}).get('manual_review')) for s in sources),
               'source_document_aliases': sorted(s['path'] for s in sources if s.get('canonical_source')),
               'source_tree_fingerprint': source_fingerprint(files),
               'source_tree_fingerprint_algorithm': 'SHA-256 of sorted UTF-8 path + NUL + SHA256 + NUL, excluding named generated outputs and only docs/history/physical_migration.json input-binding metadata',
               'input_binding_metadata': sorted(set(paths) & BINDING_METADATA),
               'input_binding_metadata_note': 'The exact canonical union map stays inventoried and fully validated. Its catalog hash is blank because it binds generated catalog blobs; the published Git commit binds the map bytes without a self-hash cycle. Other catalog inputs remain fingerprinted.',
               'statement_audits': sorted({row['audit'] for row in audit_rows}),
               'statement_audit_rows': len(audit_rows),
               'audit_authority_note': 'Four statement tables supply exact audit rows; the six coverage authorities also include two supplementary reports. Curated annotations remain separate evidence.',
               'file_evidence_status_counts': dict(sorted(collections.Counter(f['evidence_status'] for f in files).items())),
               'plain_text_records': sum(s['record_kind'] == 'plain-text-record' for s in sources),
               'narrative_documents': sum(s['record_kind'] == 'research-document' for s in sources),
               'source_status_counts': dict(sorted(collections.Counter(s['status'] for s in sources).items())),
               'file_kind_counts': dict(sorted(collections.Counter(f['kind'] for f in files).items())),
               'archive_files': len(archive_paths), 'archive_paths': archive_paths, 'archive_members': len(archives),
               'archive_file_members': sum(a['entry_type'] == 'file' for a in archives),
               'archive_member_type_counts': dict(sorted(collections.Counter(a['entry_type'] for a in archives).items())),
               'archive_lean_members': sum(a['kind'] == 'lean-source' for a in archives),
               'repository_import_edges_checked': sum(m.startswith('P196.') or m == 'P196' for p, m in imports if p in active),
               'archival_import_edges_checked_against_pins': sum(p in historical_lean for p, m in imports if m.startswith('P196.') or m == 'P196'),
               'external_import_modules': sorted({m for p, m in imports if p in active and not m.startswith('P196.') and m != 'P196'}),
               'coverage_metadata': coverage_metadata,
               'exact_duplicate_groups': len(duplicates),
               'current_exact_duplicate_groups': len(current_duplicates),
               'current_extra_exact_copies': sum(len(row['paths']) - 1 for row in current_duplicates),
               'current_duplicate_prose_groups': sum(sum(Path(path).suffix.lower() in ('.md', '.rst', '.tex', '.pdf')
                                                        for path in row['paths']) > 1 for row in current_duplicates),
               'canonical_compatibility_aliases': len(aliases),
               'counting_note': 'Files, groups and endpoint registrations are not counts of distinct proved theorems.',
               'verification_note': 'Inventory is not a Lean verification; see docs/VERIFICATION.md.'}
    return files, project_rows, sources, backlog, archives, duplicates, summary

def render():
    files, projects, sources, backlog, archives, duplicates, summary = inventory()
    migration = load_migration(ROOT)
    navigation = {project['name']: project for project in projects}
    outputs = {
        'docs/catalog/files.csv': csv_text(files, FILE_FIELDS),
        'docs/catalog/sources.json.gz': source_catalog_output(sources),
        'docs/catalog/projects.json': json_text(projects, compact=True),
        'docs/catalog/endpoints.csv': csv_text(endpoint_index(projects), ENDPOINT_FIELDS),
        'docs/catalog/audits.json': json_text(all_audit_rows(sources), compact=True),
        'docs/catalog/archives.csv.gz': deterministic_gzip(csv_text(archives, ARCHIVE_FIELDS)),
        'docs/catalog/duplicates.json': json_text(duplicates, compact=True),
        'docs/catalog/summary.json': json_text(summary, compact=True),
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
    lines.append('The [unique endpoint lookup](catalog/endpoints.csv) lists each declaration once, with all registered owners, explicitly declared definition modules and root entry modules. Missing definition assignments are left empty. Use python3 tools/research_catalog.py --query NAME to search existing source, endpoint, scope and correction records without rescanning archives.\n')
    ordered_projects = sorted(projects, key=lambda row: (row['subject'], row['display_name'].casefold(), row['name']))
    heading_plan = project_heading_plan(ordered_projects)
    for p in ordered_projects:
        # Registry keys remain stable lookup/provenance identities here. Their existing
        # citation anchors keep historical references valid without using those
        # keys as headings, visible link labels, or the primary ordering.
        heading, heading_anchor = heading_plan[p['name']]
        section = ([] if heading_anchor == p['citation_anchor'] else
                   [f'<a id="{p["citation_anchor"]}"></a>\n'])
        section += [f'## {escape(heading)}\n', f'**{p["status"]}** — {escape(p["title"])}\n']
        if p['subject']:
            section.append('**Subject:** ' + ' / '.join(subject_label(part) for part in p['subject'].split('/')) + '.\n')
        section += [p['scope'] + '\n',
                  f'**Endpoint registry:** {link(p["registry"])}. **Modules:** {len(p["modules"])}. **Endpoint registrations:** {len(p["endpoints"])}.\n',
                  '**Root modules:** ' + ', '.join(link(module_path(m), m) for m in p['roots']) + '.\n']
        own = [s for s in p['related_sources'] if Path(s).stem == p['name']]
        if own: section.append('**Result documentation:** ' + ', '.join(link(s) for s in own) + '.\n')
        named = [s for s in p['registry_named_sources'] if s not in own]
        if named: section.append('**Sources named by the registry scope:** ' + ', '.join(link(s) for s in named) + '. The scope still determines the covered subset.\n')
        explicit_origins = [path for path in p['origin_sources'] if path not in own and path not in named]
        if explicit_origins:
            section.append('**Sources recorded in registry origin metadata:** ' +
                           ', '.join(link(path) for path in explicit_origins) +
                           '. This is a scoped correspondence, not full-paper coverage.\n')
        (draft_lines if p['draft'] else lines).extend(section)
    outputs['docs/RESEARCH_INDEX.md'] = '\n'.join(lines)
    outputs['docs/DRAFT_INDEX.md'] = '\n'.join(draft_lines)
    outputs['docs/FORMALIZATION_BACKLOG.md'] = render_backlog(header, sources, backlog, summary, navigation)
    outputs = render_file_indexes(outputs, header, summary, archives, duplicates)
    outputs['docs/COMPUTATION_INDEX.md'] = render_computation_index(header, files, sources, migration)
    for path in outputs:
        if path.endswith('.md'):
            outputs[path] = migrated_markdown_links(path, outputs[path], migration)
            outputs[path] = '\n'.join(line.rstrip() for line in outputs[path].splitlines()).rstrip() + '\n'
    return outputs, summary

def source_catalog_output(sources):
    """Keep the exact prior JSON serialization behind bounded deterministic gzip."""
    raw = json_text(sources, compact=True).encode('utf-8')
    if len(raw) > DECODED_LIMIT:
        raise ValueError('Source-catalog decoded JSON exceeds its finite bound')
    compressed = deterministic_gzip(raw)
    source_catalog_receipt(compressed, raw)
    return compressed

def render_backlog(header, sources, backlog, summary, project_navigation=None):
    meanings = collections.OrderedDict([
        ('registered-result-with-separate-claims', 'Registered endpoints coexist with additional computed, open or other claims.'),
        ('registered-draft-with-separate-claims', 'Registered draft endpoints coexist with additional claims.'),
        ('documented-formalized-subset', 'A source has an explicitly mapped subset; remaining source claims and controls retain their own evidence.'),
        ('audited-statement-scope', 'Audits identify a formalized statement scope; this does not assert that every claim in the source is formalized.'),
        ('registered-result-with-scope-notes', 'The registered theorem retains explicit scope boundaries and separate open constructions.'),
        ('unextracted-paper-needs-review', 'A PDF is inventoried by its original bytes; its text and statement correspondence have not been extracted.'),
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
    overview, queue = render_backlog_queue(backlog, group_plain_text=True, project_navigation=project_navigation)
    lines = [header, '# Formalization backlog and coverage review\n',
             '[Current state](CURRENT_STATE.md) · [Registered results](RESEARCH_INDEX.md) · [Computation folders](COMPUTATION_INDEX.md) · [All source records](catalog/sources.json.gz)\n',
             '**A source in this queue is not necessarily an unproved theorem.** Multiple files may describe one result. The queue records unformalized assertions, partial conversions, computations, open problems, failed approaches and unresolved source mappings.\n',
             'The detailed [paper coverage](../reports/PaperProofCoverage.md), [legacy](../reports/PaperProofLegacyAudit.md), [recent](../reports/PaperProofRecentAudit.md) and [automaton](../reports/PaperProofAutomatonAudit.md) assessments are reused here. Candidate Lean groups are navigation aids, not evidence that every sentence has been formalized.\n',
             f'**Coverage:** {summary["narrative_documents"]:,} research/guide documents and {summary["plain_text_records"]:,} plain-text records; {len(backlog):,} records in this queue. Plain-text data and job lists are kept in their own section and are not additional theorem counts.\n',
             f'Frozen packages contain {summary["archive_lean_members"]:,} Lean members outside the active build. See [archive contents](ARCHIVE_CONTENTS.md) and [archive verification](archive/VERIFICATION.md). Other data formats and program sources are present in the [file inventory](FILE_INDEX.md); numerical output is not itself a proof.\n',
             'All non-Lean files, including programs and raw computational artifacts, have an evidence role and nearby context in [files.csv](catalog/files.csv); archive members have their own complete ledger. Artifact review means that statement ownership still needs mapping, not that the data assert a theorem or that the result is unproved. Maintenance receipts are explicitly distinguished from mathematical artifacts.\n',
             'Complete [audit rows](catalog/audits.json), source passages, exact remaining clauses and correction evidence remain in the machine-readable records. The compact queue links those authorities and source line numbers rather than duplicating mathematical prose. A failure/correction mention is a review flag; it does not make every claim in that document a failed approach.\n',
             'Review flags such as “remaining” are not semantic judgments. Explicit source reviews can establish that a phrase is only a scope restriction. A registered theorem remains limited to its exact hypotheses and conclusion.\n',
             overview, '## Status meanings\n', '| Status or collection | Meaning |\n| --- | --- |']
    lines += [f'| {name} | {meaning} |' for name, meaning in meanings.items()]
    lines += ['', queue]
    return '\n'.join(lines) + '\n'

def render_computation_index(header, files, sources, migration=None):
    migration = migration if migration is not None else load_migration(ROOT)
    groups = collections.defaultdict(list)
    related = collections.defaultdict(set)
    for row in files:
        bundle = computation_bundle(row['path'], migration=migration)
        if bundle:
            groups[bundle].append(row)
    for source in sources:
        own = computation_bundle(source['path'], migration=migration)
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
    lines = [header, '# Computation and reproduction index\n',
             '[Current research](CURRENT_STATE.md) · [Formal results](RESEARCH_INDEX.md) · [Coverage queue](FORMALIZATION_BACKLOG.md) · [Every file](FILE_INDEX.md)\n',
             f'**{len(groups):,} reproduction folders, {sum(map(len, groups.values())):,} files.** Computation, reproduction and subject result families are grouped below by their actual physical paths. Each family retains its programs, inputs and original evidence. Frozen releases appear in [archive contents](ARCHIVE_CONTENTS.md).\n',
             'The entry notes are local readmes or documents that explicitly mention a path in that folder. These references are navigation links, not claims of semantic coverage or successful reproduction. Read the note’s exact predicate, bounds, solver status and formalization assessment before reusing a result. The full source records and references are in [sources.json.gz](catalog/sources.json.gz).\n',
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
             f'Every current source file is listed in [files.csv](catalog/files.csv): **{summary["source_files"]:,} source and input-metadata files** plus **{len(GENERATED)} generated indexes**. Each source file has its byte size, SHA-256, category, entry type, registered Lean ownership, parsed imports, evidence role, nearby context documents and any canonical alias. Generated indexes have blank hashes to avoid self-reference. Only the exact canonical `docs/history/physical_migration.json` binding map also has a blank catalog hash: it records the catalog output blobs, remains inventoried, and receives complete physical-migration validation. The published Git commit binds its exact bytes. All other files, including additional files in `docs/catalog/`, are fingerprinted normally.\n',
             'Lean sources outside `lean/` remain in this inventory as `unverified-lean-source`, with their bytes, hashes and parsed imports. They are excluded from active registry/import checks and active-module counts; catalog classification does not certify them.\n',
             'Use [projects.json](catalog/projects.json) for endpoints and modules, [sources.json.gz](catalog/sources.json.gz) for paper/checkpoint/plain-text coverage, [the computation index](COMPUTATION_INDEX.md) for reproduction folders and their reports, and [archives.csv.gz](catalog/archives.csv.gz) for every compressed member. The source JSON and member CSV are losslessly compressed with deterministic gzip; decompress them to recover every original generated byte. Tracked and new nonignored files are covered. Ignored build products and Git object history are outside the working-tree inventory; historical refs are recorded in [archive history](archive/README.md).\n',
             '## By material type\n', '| Material | Files |\n| --- | ---: |']
    lines += [f'| {k} | {v:,} |' for k, v in summary['file_kind_counts'].items()]
    lines += ['\n## Evidence and provenance\n',
              'Evidence roles distinguish registered Lean inputs, independently checked historical source snapshots, original historical audit inputs, scoped source assessments, unresolved artifact ownership, historical archives, generated navigation and explicit maintenance receipts. A nearby README is context, not a proof certificate. Source records use the exact file-byte SHA-256 even when a PDF has not been text-extracted.\n',
              f'The nongenerated source-tree fingerprint is {summary["source_tree_fingerprint"]}. Its precise sorting and separator convention is recorded in summary.json; generated outputs alone are excluded to avoid a self-referential digest.\n',
              '\n## Directory responsibilities\n',
              '| Directory | Responsibility |\n| --- | --- |\n| `lean/P196/` | Active formalizations, shared foundations and explicitly marked drafts. |\n| `lean/registry.json`, `lean/registry.d/` | Exact endpoint contracts, used to generate the result index. |\n| `results/` | Short result notes with scope and evidence labels. |\n| `reports/` | Paper proofs, longer arguments, audits and research reports. |\n| `calculation/` | Reproduction code, compact results, data and frozen releases. |\n| `research/` | Research packages, migrated sprint code and data, and historical checkpoints grouped by mathematical subject. |\n| `reproduction/` | Reproduction programs, supporting inputs and saved verification evidence grouped by mathematical subject. |\n| `docs/` | Navigation, current checkpoint, inventories and historical coordination. |\n| `tools/` | Lean verification and repository consistency checks. |\n',
              '## Exact duplicates and shared results\n',
              f'[duplicates.json](catalog/duplicates.json) groups {len(duplicates)} sets of byte-identical current files and archive members with a canonical navigation target. Independent controls and historical snapshots retain their provenance. Applied compatibility aliases and proof redirects are recorded in [consolidation.json](consolidation.json). Registered groups appear once in [RESEARCH_INDEX.md](RESEARCH_INDEX.md); shared modules and endpoints are not presented as new mathematics. Exact bytes do not establish semantic equivalence between different theorems.\n',
              f'Among current files alone there are {summary["current_exact_duplicate_groups"]} duplicate groups and {summary["current_extra_exact_copies"]} extra exact copies. {summary["current_duplicate_prose_groups"]} groups contain multiple current Markdown, RST, TeX or PDF copies. These are byte-identity counts, separate from the archive-inclusive grouping and the reviewed claim clusters.\n',
              '## Maintenance\n', '```bash\npython3 tools/research_catalog.py --write\npython3 tools/research_catalog.py --check\npython3 tools/verify.py --changed\n```\n',
              f'Regenerate after adding, moving or changing source files. The check rejects stale indexes, incomplete archive reads, missing registered modules, invalid endpoint-module mappings, active Lean files omitted from the registry and unresolved repository imports ({summary["repository_import_edges_checked"]:,} checked edges). External toolchain imports remain the compiler\'s responsibility. It does not certify mathematical prose. Writes replace each completed output atomically.\n']
    outputs['docs/FILE_INDEX.md'] = '\n'.join(lines)
    by_archive = {path: [] for path in summary['archive_paths']}
    for row in archives: by_archive[row['archive']].append(row)
    lines = [header, '# Frozen archive contents\n',
             f'The repository contains **{len(by_archive)} compressed files** with **{len(archives):,} entries**, of which **{summary["archive_file_members"]:,} are regular file members**, including **{summary["archive_lean_members"]:,} Lean sources**. All members are indexed in [archives.csv.gz](catalog/archives.csv.gz), with container hashes, content hashes for regular files, parsed Lean imports and exact matches to active files. Directory/link metadata is retained. Nested archives are inspected recursively; each repeated member name has an occurrence number and unique member identity. The catalog does not extract, execute or rewrite archives.\n',
             '**Verification boundary:** frozen historical releases and exactly classified loose historical Lean inputs are not imports of the current Lake project. Their original verification claims are provenance, not a fresh compilation result. Promotion to an active result requires registered modules, restored dependencies and the current verifier. An active-source build must not be described as checking every archived source.\n',
             'Pre-consolidation tags and obsolete/failed drafts are described in [archive history](archive/README.md).\n',
             '| Archive | Entries | Lean members | Regular-file bytes |\n| --- | ---: | ---: | ---: |']
    for path, entries in sorted(by_archive.items()):
        lines.append(f'| {link(path)} | {len(entries):,} | {sum(e["kind"] == "lean-source" for e in entries):,} | {sum(e["bytes"] for e in entries):,} |')
    lines += ['\n## Reading the offline math package\n',
              '`math_v7.zip` preserves its historical README, but that recipe does not supply the active dependencies and Lake project and assumes a different extraction layout. Use the corrected [archive verification instructions](archive/VERIFICATION.md) and the canonical [isolated runner](../tools/verify_archive.py). Preparation validates source imports and keeps the active project unchanged; it does not compile the archive.\n',
              '```bash\npython3 tools/verify_archive.py --audit-only --report-json /tmp/p196-archive-source-rules.json\npython3 tools/verify_archive.py --work-dir /tmp/p196-math-v7-audit --prepare-only\n```\n',
              'The package reports approximately 9 GB for some files, above the active repository\'s 8 GB per-file policy. Historical checks and a successful preparation are not a fresh full-build receipt. The historical grep of axiom output does not replace explicit endpoint whitelisting and kernel replay.\n',
              'The [compatibility preparation helper](../tools/prepare_archive_audit.py) calls the same canonical preparation implementation. Full archive verification covers the archived modules and their exact active dependency closure; the normal project gate separately covers every active module. See [archive verification](archive/VERIFICATION.md) for scope, resource requirements and retained historical receipts.\n',
              'The compressed CSV can be read directly with Python:\n',
              '```python\nimport csv, gzip\n# AllRows modules can have import lists larger than Python\'s default CSV field limit.\ncsv.field_size_limit(16 * 1024 * 1024)\nwith gzip.open("docs/catalog/archives.csv.gz", "rt", newline="") as stream:\n    for member in csv.DictReader(stream):\n        pass  # member["member_id"] identifies an occurrence without extracting it\n```\n']
    outputs['docs/ARCHIVE_CONTENTS.md'] = '\n'.join(lines) + '\n'
    return outputs


def query_catalog(needle, limit=20):
    """Search generated records only; this command never rescans archives."""
    if limit < 1: raise ValueError('Query limit must be positive')
    required = ('sources.json.gz', 'projects.json', 'endpoints.csv', 'files.csv')
    for name in required:
        if not (ROOT / 'docs/catalog' / name).is_file():
            raise ValueError('Catalog missing; run python3 tools/research_catalog.py --write first')
    query = needle.casefold()
    sources = json.loads(read_source_catalog(ROOT / 'docs/catalog/sources.json.gz').decode('utf-8'))
    projects = json.loads((ROOT / 'docs/catalog/projects.json').read_text(encoding='utf-8'))
    csv.field_size_limit(16 * 1024 * 1024)
    with (ROOT / 'docs/catalog/endpoints.csv').open(encoding='utf-8', newline='') as stream:
        endpoints = list(csv.DictReader(stream))
    with (ROOT / 'docs/catalog/files.csv').open(encoding='utf-8', newline='') as stream:
        files = list(csv.DictReader(stream))
    def select(rows, key):
        matched = [row for row in rows if query in json.dumps(row, ensure_ascii=False).casefold()]
        matched.sort(key=lambda row: (query not in (row[key].casefold(), row.get('former_path', '').casefold()),
                                      not row[key].casefold().startswith(query), row[key]))
        return {'matches': len(matched), 'shown': matched[:limit]}
    return {'query': needle, 'limit_per_kind': limit, 'sources': select(sources, 'path'),
            'projects': select(projects, 'name'), 'endpoints': select(endpoints, 'endpoint'),
            'files': select(files, 'path'),
            'scope_note': 'Candidates, source mentions and artifact context are navigation evidence; '
                          'only exact registry contracts and scoped audits identify formalized claims.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--query', metavar='TEXT')
    parser.add_argument('--limit', type=int, default=20)
    args = parser.parse_args()
    if args.query is not None:
        print(json_text(query_catalog(args.query, args.limit)), end='')
        return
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
