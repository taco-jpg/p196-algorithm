#!/usr/bin/env python3
"""Finalize the approved five-loader child after root applies its frozen preview.

Run after independent review and root approval:
    PYTHONDONTWRITEBYTECODE=1 python -B finalize_neutral_lean_loaders.py

This writes only migration metadata and new audit evidence. Research sources,
module execution, native verification, and commits are outside its write scope.
"""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import traceback

sys.dont_write_bytecode = True
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
W = Path('/workspace/scratch/1384172684a8')
R = W / 'p196-algorithm'
PARENT = 'dfacc8ba1d6b459a3a1c22752bcadd315acda2d6'
PARENT_TREE = 'e20163deeb3f70b9c0b904ebdd6ddc62a7f932f6'
BASE = '4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1'
D = 'docs/audit/migrations/reviews/computations/'
F = 'docs/audit/migrations/computations.json'
README = D + 'README.md'
UTIL = D + 'owned_source_reference_finalizer.py'
UTIL_SHA = '65623544f123140455457395bd6e009d7f3ed2cbec0d0b2a69d8b7452837cd12'
CHECKER = D + 'post_taxonomy_preservation_checker.py'
CHECKER_SHA = '859b99cc1ee7d5be9899f4e93037d44f02857f712a4010d3ab056918919ed148'
PREVIEW = W / 'neutral_lean_loader_repairs_preview.json'
PREVIEW_SHA = 'e9f3f9bbf9052d357f482c9339947211a676a0f3a38bb5c801dc94114f8679d8'
REVIEW = W / 'neutral_lean_loader_independent_review.json'
REVIEW_SHA = '096cb38446e5051ac4ba63f59b0046e8fe66202c02097c6f76d61a8cb04f1315'
APPLIED = W / 'neutral_lean_loader_repairs_applied.json'
APPROVAL = W / 'neutral_lean_loader_approval.json'
RESULT = W / 'neutral_lean_loader_finalization_result.json'
PREPARER = W / 'prepare_neutral_lean_loader_repairs.py'
PARENT_MANIFEST_SHA = 'f523a997369735522136fb2221adec93b5c5d409550dc0878161839280cdf795'
SOURCE_PATHS = frozenset({
    'calculation/bands/neutral-template-theory/mirror.py',
    'calculation/dynamics/orbit-regularity/nbs.py',
    'calculation/certificates/reach-exterior-correspondence/src/neutral_band_search.py',
    'calculation/periodic/decimal-exteriors/clock0001-multiples-of12/py/neutral_band_search.py',
    'calculation/periodic/decimal-exteriors/periods49-56/py/neutral_band_search.py',
})
ACCEPTED_HELPERS = frozenset({
    'calculation/bands/neutral/neutral_band_search.py',
    'calculation/bands/neutral/bases/nb_mirror.py',
})
COMPONENTS = {
    'initial_findings': ('neutral_lean_loader_initial_findings.json',
                         'neutral_lean_loader_initial_findings.json'),
    'independent_input_identity': ('lean_helper_input_data_identity_review.json',
                                  'neutral_lean_loader_input_identity_review.json'),
    'proposer_extraction': ('neutral_lean_loader_extraction_evidence.json',
                           'neutral_lean_loader_extraction_evidence.json'),
    'bounded_inventory': ('neutral_lean_loader_inventory.json',
                          'neutral_lean_loader_inventory.json'),
}
stage = 'not_started'
written = []


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode('utf-8')


def git(*args):
    return subprocess.check_output(['git', *args], cwd=R, text=True).strip()


def parent_bytes(path):
    return subprocess.check_output(['git', 'show', PARENT + ':' + path], cwd=R)


def load_reviewed_module(name, path, expected_sha):
    raw = (R / path).read_bytes()
    require(sha(raw) == expected_sha and raw == parent_bytes(path),
            'Reviewed utility differs from exact parent: ' + path)
    spec = importlib.util.spec_from_file_location(name, R / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def approved_scratch_path(name):
    value = Path(name)
    return (value if value.is_absolute() else W / value).resolve()


def main():
    global stage
    stage = 'frozen_approval_and_utilities'
    require(not sys.flags.optimize, 'Python -O would disable reviewed helper assertions')
    require(git('rev-parse', 'HEAD') == PARENT, 'HEAD differs from exact approved parent')
    require(git('rev-parse', PARENT + '^{tree}') == PARENT_TREE, 'Parent tree identity mismatch')
    require(not RESULT.exists(), 'Preserve earlier finalization evidence; result already exists')
    finalizer_bytes = Path(__file__).read_bytes()
    u = load_reviewed_module('neutral_loader_reviewed_utilities', UTIL, UTIL_SHA)
    h = load_reviewed_module('neutral_loader_reviewed_checker', CHECKER, CHECKER_SHA)
    require(u.R == h.ROOT == R and h.BASE == BASE, 'Reviewed utilities root or baseline mismatch')
    preview_bytes, preview = u.json_input(PREVIEW)
    review_bytes, review = u.json_input(REVIEW)
    applied_bytes, applied = u.json_input(APPLIED)
    approval_bytes, approval = u.json_input(APPROVAL)
    require(sha(preview_bytes) == PREVIEW_SHA and sha(review_bytes) == REVIEW_SHA,
            'Frozen preview or independent review changed')
    require(approval['source_commit'] == PARENT and approval['preview_sha256'] == PREVIEW_SHA,
            'Root approval parent or preview mismatch')
    require(approved_scratch_path(approval['preview_file']) == PREVIEW.resolve()
            and approved_scratch_path(approval['review_file']) == REVIEW.resolve()
            and approval['review_sha256'] == REVIEW_SHA, 'Root approval file/review mismatch')
    u.counts(approval, 5, 20, 'root approval')
    require(review['status'] == 'PASS' and review['source_commit'] == PARENT
            and review['preview_sha256'] == PREVIEW_SHA and review['findings'] == [],
            'Independent review does not accept this exact child')
    require(review['counts'] == {'files': 5, 'byte_edit_blocks': 20}, 'Independent review counts')
    require(set(review['exact_five_source_set']) == SOURCE_PATHS, 'Independent reviewed source set')
    require(preview['source_commit'] == PARENT and preview['applied'] is False
            and preview['repository_writes'] == preview['mathematical_searches'] == 0
            and preview['errors'] == [], 'Preview status mismatch')
    u.counts(preview, 5, 20, 'frozen preview')
    approved_applied = copy.deepcopy(preview)
    approved_applied.update(applied=True, repository_writes=5)
    require(applied == approved_applied, 'Applied receipt differs beyond its two bookkeeping fields')
    require(preview['content_edits_offset_unit'] ==
            'UTF-8 byte offsets into original before body; inserted spans have old=""; inverse adjusts cumulative byte deltas.',
            'Unapproved content-edit units')
    require(preview['computational_manifest_sha256'] == PARENT_MANIFEST_SHA,
            'Preview parent manifest differs')
    proposals = preview['proposals']
    require(len(proposals) == 5 and {row['path'] for row in proposals} == SOURCE_PATHS,
            'Expected exactly the five approved source paths')
    require(sum(len(row['content_edits']) for row in proposals) == 20, 'Expected 20 byte edit blocks')
    preparer_bytes = PREPARER.read_bytes()
    require(sha(preparer_bytes) == preview['script_sha256'], 'Frozen source preparer SHA mismatch')

    stage = 'exact_parent_and_approved_source_payloads'
    parent_tree = h.tree(PARENT)
    parent_manifest = h.read_git(PARENT, F)
    require(sha(parent_manifest) == PARENT_MANIFEST_SHA, 'Parent fragment SHA mismatch')
    parent_document = json.loads(parent_manifest)
    require(parent_document['base_commit'] == BASE, 'Original baseline identity differs')
    parent_moves = {row['new_path']: row for row in parent_document['moves']}
    require(len(parent_moves) == len(parent_document['moves']) == 6139, 'Physical mapping census')
    frozen = [copy.deepcopy(row) for row in parent_document['moves']
              if row.get('reference_policy') == 'historical']
    frozen_paths = {row['new_path'] for row in frozen}
    require(len(frozen) == len(frozen_paths) == 49
            and frozen_paths == set(parent_document['historical_inputs']), 'Exact frozen-input identities')
    expected_source_tree = copy.deepcopy(parent_tree)
    bodies, source_records = {}, []
    for row in proposals:
        path = row['path']
        h.safe_path(path)
        require(path in parent_moves and path in parent_tree and path not in frozen_paths,
                'Source is not a maintained migrated file: ' + path)
        move = parent_moves[path]
        before = h.read_git(PARENT, path)
        after, mode = h.read_current(path)
        require(row['original_path'] == move['old_path'], 'Original source correspondence: ' + path)
        require(before == row['before'].encode('utf-8') and after == row['after'].encode('utf-8')
                and before != after, 'Exact before/after source mismatch: ' + path)
        require(mode == parent_tree[path]['mode'] == move['new_mode'] == '100644'
                and row['old_mode'] == row['new_mode'] == '0o644', 'Unchanged source mode: ' + path)
        require(h.git_blob(before) == parent_tree[path]['blob'] == row['old_blob']
                and h.git_blob(after) == row['new_blob'], 'Source blob identity: ' + path)
        require(sha(before) == row['before_sha256'] and sha(after) == row['after_sha256'],
                'Source SHA identity: ' + path)
        edits = sorted(row['content_edits'], key=lambda item: item['offset'])
        require(len(edits) == 4 and u.forward(before, edits, path) == after
                and h.restore_edits(after, edits) == before, 'Exact bidirectional byte spans: ' + path)
        require(row['inverse_bytes_verified'] is True, 'Missing inverse evidence: ' + path)
        require(u.URI.findall(before) == u.URI.findall(after), 'Original URI bytes changed: ' + path)
        bodies[path] = (before, after)
        expected_source_tree[path] = {'blob': row['new_blob'], 'mode': mode}
        source_records.append({'path': path, 'original_path': move['old_path'],
            'old_blob': row['old_blob'], 'new_blob': row['new_blob'],
            'before_sha256': sha(before), 'after_sha256': sha(after),
            'old_mode': mode, 'new_mode': mode, 'byte_edit_blocks': len(edits)})

    stage = 'unchanged_helpers_frozen_inputs_and_component_evidence'
    frozen_records = preview['unchanged_explicit_frozen_inputs']
    helper_records = preview['unchanged_accepted_helpers']
    require(len(frozen_records) == 49 and {row['path'] for row in frozen_records} == frozen_paths,
            'Frozen preview identities differ')
    require(len(helper_records) == 2 and {row['path'] for row in helper_records} == ACCEPTED_HELPERS,
            'Already-correct helper identities differ')
    preserved = []
    for row in frozen_records + helper_records:
        path = row['path']
        require(path not in SOURCE_PATHS, 'Preserved source overlaps approved edits')
        raw, mode = h.read_current(path)
        require(h.git_blob(raw) == row['blob'] == parent_tree[path]['blob']
                and sha(raw) == row['sha256'] and mode == parent_tree[path]['mode'],
                'Preserved parent bytes or mode changed: ' + path)
        preserved.append({'path': path, 'blob': row['blob'], 'sha256': sha(raw), 'mode': mode})
    require(review['preserved_exact_current_identities'] == preserved,
            'Preserved current identities differ from independent review')
    require(set(review['component_evidence']) == set(COMPONENTS), 'Unexpected independent component set')
    component_payloads, component_index = {}, []
    for key, (source_name, audit_name) in COMPONENTS.items():
        evidence = review['component_evidence'][key]
        source = W / source_name
        require(Path(evidence['path']).resolve() == source.resolve(), 'Component source path: ' + key)
        raw = source.read_bytes()
        require(sha(raw) == evidence['sha256'], 'Component evidence SHA: ' + key)
        audit_path = D + audit_name
        component_payloads[audit_path] = raw
        component_index.append({'component': key, 'source_path': str(source),
                                'audit_path': audit_path, 'sha256': sha(raw)})
    for pointer, key in [('extraction_evidence', 'proposer_extraction'),
                         ('bounded_inventory', 'bounded_inventory')]:
        require(preview[pointer] == review['component_evidence'][key], 'Preview component binding: ' + key)
    require(review['initial_findings'] == review['component_evidence']['initial_findings'],
            'Initial defect evidence binding')
    extraction = json.loads(component_payloads[D + 'neutral_lean_loader_extraction_evidence.json'])
    input_identity = json.loads(component_payloads[D + 'neutral_lean_loader_input_identity_review.json'])
    require(extraction['extraction_output_sha256'] == input_identity['extraction_sha256'] ==
            review['extraction_equality']['output_sha256'] ==
            '9b01fa14d2c6b2a6ff5d79600e7cdb34e020beb0f57c5f45a738558ff1b3c4de',
            'Previously reviewed exact input-extraction identity differs')
    require(extraction['final_lean_map_sha256'] == preview['map_sha256'] == review['final_lean_map_sha256']
            and extraction['final_lean_commit'] == preview['map_commit'] == review['final_lean_commit'],
            'Final Lean input provenance differs')

    stage = 'complete_prewrite_tree'
    prewrite_tree = u.exact_tree(h, expected_source_tree, stage)
    stage = 'five_baseline_inverse_records_only'
    document = copy.deepcopy(parent_document)
    moves = {row['new_path']: row for row in document['moves']}
    entries = {row['path']: row for row in document['edits']}
    parent_entries = {row['path']: row for row in parent_document['edits']}
    require(len(entries) == len(document['edits']) == 1328 and SOURCE_PATHS <= set(entries),
            'Exact parent inverse-record census')
    for path in sorted(SOURCE_PATHS):
        move, entry = moves[path], entries[path]
        original, after = h.original(move['old_path']), bodies[path][1]
        require(h.git_blob(original) == move['old_blob'] == entry['old_blob'],
                'Original baseline source identity: ' + path)
        require(entry['original_path'] == move['old_path'] and entry['old_sha256'] == sha(original)
                and entry['reference_policy'] == 'live', 'Original inverse-record identity: ' + path)
        require(original != after, 'Unexpected inverse-record removal: ' + path)
        move.update(new_blob=h.git_blob(after), new_sha256=sha(after), new_bytes=len(after))
        entry.update(new_blob=h.git_blob(after), new_sha256=sha(after),
                     content_edits=h.byte_hunks(original, after))
        require(h.restore_edits(after, entry['content_edits']) == original,
                'Original baseline inverse reconstruction: ' + path)
    require([(row['old_path'], row['new_path']) for row in document['moves']] ==
            [(row['old_path'], row['new_path']) for row in parent_document['moves']],
            'Physical mappings or their ordering changed')
    require([row for row in document['moves'] if row.get('reference_policy') == 'historical'] == frozen,
            'Frozen identity rows changed')
    for row in document['moves']:
        parent = parent_moves[row['new_path']]
        allowed = {'new_blob', 'new_sha256', 'new_bytes'} if row['new_path'] in SOURCE_PATHS else set()
        require({k: v for k, v in row.items() if k not in allowed} ==
                {k: v for k, v in parent.items() if k not in allowed},
                'Unapproved move metadata: ' + row['new_path'])
    require([row['path'] for row in document['edits']] ==
            [row['path'] for row in parent_document['edits']], 'Inverse-record ordering changed')
    for row in document['edits']:
        parent = parent_entries[row['path']]
        allowed = {'new_blob', 'new_sha256', 'content_edits'} if row['path'] in SOURCE_PATHS else set()
        require({k: v for k, v in row.items() if k not in allowed} ==
                {k: v for k, v in parent.items() if k not in allowed},
                'Unapproved inverse-record metadata: ' + row['path'])
    require({k: v for k, v in document.items() if k not in ('moves', 'edits')} ==
            {k: v for k, v in parent_document.items() if k not in ('moves', 'edits')},
            'Unapproved top-level manifest metadata')
    baseline = h.tree(BASE)
    require(len(baseline) == 17563, 'Complete original baseline is unavailable')
    preservation = h.validate_whole(document, baseline)
    manifest = encoded(document)

    stage = 'bounded_audit_payloads'
    payloads = {
        F: manifest,
        D + 'neutral_lean_loader_preview.json': preview_bytes,
        D + 'neutral_lean_loader_repairs.json': applied_bytes,
        D + 'neutral_lean_loader_independent_review.json': review_bytes,
        D + 'neutral_lean_loader_approval.json': approval_bytes,
        D + 'neutral_lean_loader_preparer.py': preparer_bytes,
        D + 'neutral_lean_loader_finalizer.py': finalizer_bytes,
    }
    require(not (set(payloads) & set(component_payloads)), 'Duplicate component audit destination')
    payloads.update(component_payloads)
    readme_append = (
        '\n## Five neutral-certificate loader paths\n\n'
        'The [loader preservation record](neutral_lean_loader_preservation.json) binds '
        'a child of `' + PARENT + '`. Exactly five maintained helper copies receive '
        'the approved portable repository-root expression, its standard-library import, '
        'and the canonical PowerTwo and KnownBases input paths: 20 recorded UTF-8 byte '
        'edit blocks. The two previously correct helper copies retain their exact parent '
        'bytes and modes.\n\n'
        'The [independent review](neutral_lean_loader_independent_review.json), '
        '[initial path findings](neutral_lean_loader_initial_findings.json), '
        '[input identity review](neutral_lean_loader_input_identity_review.json), and '
        '[extraction evidence](neutral_lean_loader_extraction_evidence.json) retain the '
        'source and data evidence. The final Lean inputs are pinned to commit `' +
        preview['map_commit'] + '`. Original parser bytes and extracted certificate '
        'data agree exactly after the three approved path expressions are accounted for. '
        'The finalizer reuses that reviewed evidence without rerunning fixtures, controls, '
        'selftests, or mathematical searches.\n\n'
        'All 6,139 physical mappings, 49 frozen inputs, earlier audit records, and unrelated '
        'parent bytes and modes remain unchanged. Only five inverse records are rebuilt; '
        'the reviewed preservation checker reconstructs all 17,563 original files. '
        'Integrated Lean compilation, official kernel replay, axiom audits, and final '
        'publication remain separate acceptance requirements.\n'
    ).encode('utf-8')
    payloads[README] = h.read_git(PARENT, README) + readme_append
    report_path = D + 'neutral_lean_loader_preservation.json'
    require(report_path not in payloads, 'Duplicate preservation-report destination')
    new_paths = sorted([path for path in payloads if path not in parent_tree] + [report_path])
    require(len(new_paths) == len(set(new_paths)) == 11, 'Exact new audit-file census')
    report = {
        'schema_version': 1, 'status': 'PASS', 'source_parent': PARENT,
        'parent_git_tree': PARENT_TREE, 'original_baseline': BASE,
        'reviewed_utility_sha256': UTIL_SHA, 'reviewed_checker_sha256': CHECKER_SHA,
        'finalizer_sha256': sha(finalizer_bytes), 'preparer_sha256': sha(preparer_bytes),
        'accepted_preview_sha256': PREVIEW_SHA, 'applied_receipt_sha256': sha(applied_bytes),
        'independent_review_sha256': REVIEW_SHA, 'root_approval_sha256': sha(approval_bytes),
        'source_files_changed': 5, 'source_edit_blocks': 20, 'source_changes': source_records,
        'physical_move_count': 6139, 'inverse_edit_files': len(document['edits']),
        'rebuilt_inverse_paths': sorted(SOURCE_PATHS), 'frozen_original_identities': 49,
        'parent_manifest_sha256': sha(parent_manifest),
        'complete_manifest_sha256': sha(manifest), 'complete_manifest_blob': h.git_blob(manifest),
        'whole_original_preservation': preservation, 'prewrite_parent_tree_validation': prewrite_tree,
        'preserved_exact_parent_identities': preserved,
        'all_other_parent_source_and_review_records_unchanged': True,
        'all_other_manifest_fields_and_record_ordering_unchanged': True,
        'original_uri_bytes_unchanged': True,
        'component_evidence_index': component_index,
        'canonical_input_source_commit': preview['map_commit'],
        'canonical_input_map_sha256': preview['map_sha256'],
        'canonical_input_map_git_path': 'docs/audit/migrations/lean-subjects.json',
        'input_mapping_recovery': 'Both complete selected mapping rows, exact original/final '
            'blob identities and extraction output are retained in neutral_lean_loader_extraction_evidence.json.',
        'reused_extraction_output_sha256': extraction['extraction_output_sha256'],
        'allowed_existing_metadata_changes': [F, README], 'new_audit_paths': new_paths,
        'exact_readme_append': readme_append.decode('utf-8'),
        'metadata_payloads_excluding_this_self_record': [
            {'path': path, 'blob': h.git_blob(raw), 'sha256': sha(raw), 'mode': '100644'}
            for path, raw in sorted(payloads.items())],
        'write_scope': 'Only the complete fragment, the exact README append and listed new audit files. '
            'Approved research sources were applied separately by root before finalization.',
        'native_or_mathematical_acceptance': False,
    }
    payloads[report_path] = encoded(report)
    expected_final_tree = copy.deepcopy(expected_source_tree)
    for path, raw in payloads.items():
        h.safe_path(path)
        require(path not in SOURCE_PATHS, 'Metadata write would overwrite a research source')
        if path in parent_tree:
            require(path in (F, README) and parent_tree[path]['mode'] == '100644',
                    'Attempt to overwrite an earlier audit or unrelated file: ' + path)
        else:
            require(path.startswith(D + 'neutral_lean_loader_')
                    and not (R / path).exists() and not (R / path).is_symlink(),
                    'Unapproved or existing new audit destination: ' + path)
        require((R / path).parent.is_dir(), 'Missing audit directory: ' + path)
        expected_final_tree[path] = {'blob': h.git_blob(raw), 'mode': '100644'}
    require(set(payloads) & set(parent_tree) == {F, README}, 'Existing metadata scope mismatch')
    require(git('rev-parse', 'HEAD') == PARENT, 'HEAD changed before metadata writes')

    stage = 'write_only_approved_metadata'
    for path, raw in payloads.items():
        target = R / path
        target.write_bytes(raw)
        target.chmod(0o644)
        written.append(path)
    stage = 'complete_final_tree'
    final_tree = u.exact_tree(h, expected_final_tree, stage)
    require(git('rev-parse', 'HEAD') == PARENT, 'HEAD changed during finalization')
    result = {
        'status': 'PASS', 'source_parent': PARENT, 'parent_git_tree': PARENT_TREE,
        'original_baseline': BASE, 'original_files': 17563, 'physical_moves': 6139,
        'frozen_files': 49, 'source_files_changed': 5, 'source_edit_blocks': 20,
        'source_files_written_by_finalizer': 0, 'metadata_files_written': written,
        'new_audit_files': len(new_paths), 'inverse_edit_files': len(document['edits']),
        'rebuilt_inverse_paths': sorted(SOURCE_PATHS),
        'accepted_preview_sha256': PREVIEW_SHA, 'applied_receipt_sha256': sha(applied_bytes),
        'independent_review_sha256': REVIEW_SHA, 'root_approval_sha256': sha(approval_bytes),
        'reviewed_utility_sha256': UTIL_SHA, 'reviewed_checker_sha256': CHECKER_SHA,
        'finalizer_sha256': sha(finalizer_bytes), 'manifest_sha256': sha(manifest),
        'manifest_blob': h.git_blob(manifest), 'whole_preservation': preservation,
        'prewrite_tree': prewrite_tree, 'final_tree': final_tree,
        'component_evidence_index': component_index,
        'all_other_parent_bytes_and_modes_unchanged': True,
        'all_other_manifest_fields_and_record_ordering_unchanged': True,
        'already_correct_helpers_unchanged': sorted(ACCEPTED_HELPERS),
        'mathematical_programs_executed': 0, 'fixture_or_control_runs': 0,
        'lean_gates_executed': 0, 'git_commits_created': 0,
    }
    RESULT.write_bytes(encoded(result))
    stage = 'completed'
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        failure = {
            'status': 'FAIL', 'stage': stage, 'source_parent': PARENT,
            'error_type': type(error).__name__, 'error': str(error),
            'metadata_files_written_before_failure': written,
            'source_files_written_by_finalizer': 0, 'traceback': traceback.format_exc(),
        }
        index = 1
        while (W / ('neutral_lean_loader_finalization_failure_%03d.json' % index)).exists():
            index += 1
        failure_path = W / ('neutral_lean_loader_finalization_failure_%03d.json' % index)
        failure_path.write_bytes(encoded(failure))
        raise
