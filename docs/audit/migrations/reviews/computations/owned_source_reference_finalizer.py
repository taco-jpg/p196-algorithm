#!/usr/bin/env python3
"""Finalize only an independently approved, already applied source-reference child.

Run after approval and source application:
    PYTHONDONTWRITEBYTECODE=1 python -B finalize_owned_source_references.py

This writes migration accounting and new audit evidence, never research sources,
and runs no mathematical program, Lean gate, or Git commit.
"""
from pathlib import Path
import ast
import copy
import hashlib
import importlib.util
import json
import os
import re
import stat
import subprocess
import sys
import traceback

sys.dont_write_bytecode = True
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
W = Path('/workspace/scratch/1384172684a8')
R = W / 'p196-algorithm'
PARENT = 'fcd33b71ce29cd72ad069cdc36e949d66031e693'
BASE = '4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1'
CONTROL_PARENT = '0c23630be21fa7bfb63065fd4dc43f5388ff3d00'
SHARED = 'calculation/bands/neutral/neutral_band_search.py'
F = 'docs/audit/migrations/computations.json'
D = 'docs/audit/migrations/reviews/computations/'
README = D + 'README.md'
HELPER = D + 'post_taxonomy_preservation_checker.py'
HELPER_SHA = '859b99cc1ee7d5be9899f4e93037d44f02857f712a4010d3ab056918919ed148'
PREVIEW = W / 'owned_lean_reference_repairs_preview.json'
APPLIED = W / 'owned_lean_reference_repairs.json'
APPROVAL = W / 'owned_source_reference_approval.json'
RESULT = W / 'owned_source_reference_finalization_result.json'
COUNT_FIELDS = ('proposed_edit_blocks', 'proposed_substitutions')
URI = re.compile(rb"[A-Za-z][A-Za-z0-9+.-]*://[^\s<>\"'`]+")
stage = 'not_started'
written = []


def require(condition, explanation):
    if not condition:
        raise AssertionError(explanation)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode('utf-8')


def json_input(path):
    raw = path.read_bytes()
    return raw, json.loads(raw)


def git(*args):
    return subprocess.check_output(['git', *args], cwd=R, text=True).strip()


def counts(value, files, edits, label):
    require(value.get('proposed_files') == files, label + ': source count')
    keys = [key for key in COUNT_FIELDS if key in value]
    require(keys, label + ': missing edit count')
    for key in keys:
        require(type(value[key]) is int and value[key] == edits, label + ': ' + key)


def forward(before, edits, label):
    """Apply UTF-8 byte offsets in the exact before content."""
    require(edits, label + ': empty edits')
    parts, cursor = [], 0
    for edit in sorted(edits, key=lambda e: e['offset']):
        offset = edit['offset']
        old, new = edit['old'].encode('utf-8'), edit['new'].encode('utf-8')
        require(type(offset) is int and cursor <= offset <= len(before),
                label + ': invalid/overlapping byte spans')
        require(old != new and before[offset:offset + len(old)] == old,
                label + ': old byte span mismatch')
        parts.extend((before[cursor:offset], new))
        cursor = offset + len(old)
    return b''.join(parts + [before[cursor:]])


def without_doc(raw, as_ast=False):
    tree = ast.parse(raw.decode('utf-8'))
    first = tree.body[0] if tree.body else None
    doc = (isinstance(first, ast.Expr) and isinstance(first.value, ast.Constant)
           and isinstance(first.value.value, str))
    if as_ast:
        if doc:
            tree.body = tree.body[1:]
        return ast.dump(tree, include_attributes=False)
    if not doc:
        return raw
    lines = raw.splitlines(keepends=True)
    start = sum(map(len, lines[:first.lineno - 1])) + first.col_offset
    end = sum(map(len, lines[:first.end_lineno - 1])) + first.end_col_offset
    return raw[:start] + raw[end:]


def actual_files():
    """Include ignored/untracked files and symlinks; exclude only root .git."""
    found = set()

    def failed(error):
        raise error

    for directory, dirs, files in os.walk(R, followlinks=False, onerror=failed):
        here = Path(directory)
        if here == R:
            dirs[:] = [name for name in dirs if name != '.git']
            files = [name for name in files if name != '.git']
        for name in list(dirs):
            path = here / name
            if path.is_symlink():
                found.add(path.relative_to(R).as_posix())
                dirs.remove(name)
        for name in files:
            path = here / name
            mode = path.lstat().st_mode
            require(stat.S_ISREG(mode) or stat.S_ISLNK(mode), 'Special file: ' + str(path))
            found.add(path.relative_to(R).as_posix())
    return found


def exact_tree(h, expected, label):
    paths = actual_files()
    require(paths == set(expected), {'phase': label,
            'unexpected': sorted(paths - set(expected)),
            'missing': sorted(set(expected) - paths)})
    inventory = []
    for path in sorted(paths):
        h.safe_path(path)
        raw, mode = h.read_current(path)
        entry = {'blob': h.git_blob(raw), 'mode': mode}
        require(entry == expected[path], label + ': unreviewed bytes/mode: ' + path)
        inventory.append({'path': path, **entry})
    return {'files_checked': len(inventory),
            'sorted_path_blob_mode_inventory_sha256': sha(encoded(inventory)),
            'unexpected_files': 0, 'missing_files': 0, 'unreviewed_blob_or_mode_changes': 0}


def main():
    global stage
    stage = 'approval_and_reviewed_helper'
    require(not sys.flags.optimize, 'Do not disable reviewed helper assertions with Python -O')
    require(git('rev-parse', 'HEAD') == PARENT, 'HEAD differs from the frozen parent')
    helper_bytes = (R / HELPER).read_bytes()
    require(sha(helper_bytes) == HELPER_SHA, 'Reviewed helper SHA mismatch')
    spec = importlib.util.spec_from_file_location('reviewed_checker', R / HELPER)
    h = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(h)
    require(h.ROOT == R and h.BASE == BASE, 'Reviewed helper root/baseline mismatch')
    preview_bytes, preview = json_input(PREVIEW)
    applied_bytes, applied = json_input(APPLIED)
    approval_bytes, approval = json_input(APPROVAL)
    require(approval['source_commit'] == PARENT, 'Approval parent mismatch')
    require(approval['proposal_sha256'] == sha(preview_bytes), 'Approval preview SHA mismatch')
    review_path = Path(approval['review_file'])
    if not review_path.is_absolute():
        review_path = W / review_path
    require(review_path.resolve().parent == W.resolve(), 'Review must be a scratch file')
    review_bytes, review = json_input(review_path)
    require(approval['review_sha256'] == sha(review_bytes), 'Approval review SHA mismatch')
    require(review.get('status') == 'PASS' and review.get('source_commit') == PARENT,
            'Independent review does not accept this complete child')
    require(review['preview_sha256'] == sha(preview_bytes), 'Independent review preview SHA mismatch')
    require(preview.get('source_commit') == applied.get('source_commit') == PARENT,
            'Receipt source parent mismatch')
    require(preview.get('applied') is False and preview.get('repository_writes') == 0,
            'Accepted preview is not un-applied')
    require(applied.get('applied') is True, 'Source receipt is not applied')
    ignored = {'applied', 'repository_writes'}
    require({k: v for k, v in preview.items() if k not in ignored} ==
            {k: v for k, v in applied.items() if k not in ignored},
            'Applied receipt differs beyond applied/repository_writes')
    require(preview.get('errors') == [] and preview.get('mathematical_searches') == 0,
            'Receipt reports an error or mathematical search')
    require(preview.get('content_edits_offset_unit') ==
            'UTF-8 byte offsets in the exact before content', 'Unapproved edit offset units')
    proposals = preview['proposals']
    source_paths = {row['path'] for row in proposals}
    edit_count = sum(len(row['content_edits']) for row in proposals)
    require(len(source_paths) == len(proposals) == 21, 'Expected 21 distinct approved source files')
    for label, data in [('preview', preview), ('applied', applied), ('approval', approval)]:
        counts(data, len(proposals), edit_count, label)
    require(type(applied['repository_writes']) is int and applied['repository_writes'] == len(proposals),
            'Applied source-write count mismatch')
    require(preview.get('explicit_frozen_inputs') == 49, 'Frozen-input count mismatch')
    require(review['counts']['files'] == len(proposals)
            and review['counts']['byte_edit_blocks'] == edit_count, 'Independent review count mismatch')

    stage = 'exact_parent_and_applied_sources'
    parent_tree = h.tree(PARENT)
    parent_tree_oid = git('rev-parse', PARENT + '^{tree}')
    require(h.read_git(PARENT, HELPER) == helper_bytes, 'Helper differs from frozen parent')
    parent_manifest = h.read_git(PARENT, F)
    parent_document = json.loads(parent_manifest)
    require(parent_document['base_commit'] == BASE, 'Original baseline mismatch')
    parent_moves = {row['new_path']: row for row in parent_document['moves']}
    require(len(parent_moves) == len(parent_document['moves']) == 6139, 'Parent physical mapping count')
    frozen = [copy.deepcopy(row) for row in parent_document['moves']
              if row.get('reference_policy') == 'historical']
    require(len(frozen) == 49, 'Parent frozen identity count')
    expected_source_tree = copy.deepcopy(parent_tree)
    source_records, bodies = [], {}
    for row in proposals:
        path = row['path']
        h.safe_path(path)
        require(path.startswith(('calculation/', 'results/', 'reproduction/')), 'Outside owned scope: ' + path)
        require(path in parent_moves and path in parent_tree, 'Unknown migrated source: ' + path)
        require(parent_moves[path].get('reference_policy') != 'historical', 'Frozen source edit: ' + path)
        before = h.read_git(PARENT, path)
        after, mode = h.read_current(path)
        require(before == row['before'].encode('utf-8') and after == row['after'].encode('utf-8'),
                'Parent/current source bytes mismatch: ' + path)
        require(before != after, 'Source no-op: ' + path)
        require(mode == parent_tree[path]['mode'] == parent_moves[path]['new_mode'], 'Source mode: ' + path)
        require(h.git_blob(before) == parent_tree[path]['blob'] == row['old_blob'], 'Parent blob: ' + path)
        require(h.git_blob(after) == row['new_blob'], 'Applied blob: ' + path)
        require(sha(before) == row['before_sha256'] and sha(after) == row['after_sha256'], 'Source SHA: ' + path)
        require(forward(before, row['content_edits'], path) == after, 'Forward byte reconstruction: ' + path)
        require(h.restore_edits(after, sorted(row['content_edits'], key=lambda e: e['offset'])) == before,
                'Inverse byte reconstruction: ' + path)
        require(row.get('inverse_bytes_verified') is True, 'Missing preview inverse evidence: ' + path)
        require(URI.findall(before) == URI.findall(after), 'Original URI bytes changed: ' + path)
        expected_source_tree[path] = {'blob': row['new_blob'], 'mode': mode}
        bodies[path] = (before, after)
        source_records.append({'path': path, 'original_path': parent_moves[path]['old_path'],
            'old_blob': row['old_blob'], 'new_blob': row['new_blob'],
            'before_sha256': sha(before), 'after_sha256': sha(after),
            'old_mode': mode, 'new_mode': mode, 'edit_blocks': len(row['content_edits'])})

    stage = 'preserved_references_and_control_rebinding'
    require(len(preview['preserved_historical_references']) == 261, 'Historical-reference count changed')
    preserved_cache, preservation_counts = {}, {}
    for key in ('preserved_historical_references', 'preserved_unresolved_artifacts', 'protected_url_references'):
        for record in preview[key]:
            path = record['path']
            h.safe_path(path)
            require(path not in source_paths, 'Preserved-reference file was edited: ' + path)
            if path not in preserved_cache:
                raw = h.read_git(PARENT, path)
                current, mode = h.read_current(path)
                require(raw == current and mode == parent_tree[path]['mode'], 'Preserved source changed: ' + path)
                preserved_cache[path] = raw
            raw = preserved_cache[path]
            text = raw.decode('utf-8')
            token = record.get('old', record.get('token'))
            require(isinstance(token, str) and token in text, 'Preserved token absent: ' + path)
            if 'source_sha256' in record:
                require(sha(raw) == record['source_sha256'], 'Preserved source SHA changed: ' + path)
            # Inventory offsets use Unicode characters, unlike the approved source edits.
            if 'offset' in record:
                offset = record['offset']
                require(type(offset) is int and text[offset:offset + len(token)] == token,
                        'Preserved inventory span changed: ' + path)
        preservation_counts[key] = len(preview[key])
    binding = copy.deepcopy(preview['shared_helper_control_source_rebinding'])
    require(binding['path'] == SHARED and binding['control_source_commit'] == CONTROL_PARENT,
            'Shared-helper control identity mismatch')
    control = h.read_git(CONTROL_PARENT, SHARED)
    before, after = bodies[SHARED]
    require(h.git_blob(control) == binding['control_source_blob']
            and h.git_blob(before) == binding['current_source_blob']
            and h.git_blob(after) == binding['proposed_source_blob'], 'Shared-helper control blobs')
    executable = without_doc(control)
    require(executable == without_doc(before) == without_doc(after), 'Shared-helper executable bytes changed')
    require(sha(executable) == binding['non_doc_executable_sha256'], 'Shared-helper executable SHA')
    require(without_doc(control, True) == without_doc(before, True) == without_doc(after, True),
            'Shared-helper non-doc AST changed')
    for field in ('non_doc_bytes_identical_across_all_three', 'ast_without_module_docstring_identical',
                  'public_Agent120_Neutral_unchanged'):
        require(binding.get(field) is True, 'Missing control-rebinding evidence: ' + field)
    require(binding.get('new_research_runs') == 0, 'Control rebind claims a new research run')

    stage = 'complete_prewrite_tree'
    prewrite_tree = exact_tree(h, expected_source_tree, stage)
    stage = 'bounded_baseline_manifest_reconstruction'
    document = copy.deepcopy(parent_document)
    moves = {row['new_path']: row for row in document['moves']}
    edits = {row['path']: row for row in document['edits']}
    require(len(edits) == len(document['edits']), 'Duplicate parent edit records')
    for row in proposals:
        path = row['path']
        move = moves[path]
        original, after = h.original(move['old_path']), bodies[path][1]
        require(h.git_blob(original) == move['old_blob'], 'Original baseline blob: ' + path)
        move.update(new_blob=h.git_blob(after), new_sha256=sha(after), new_bytes=len(after))
        if original == after:
            edits.pop(path, None)
            continue
        entry = copy.deepcopy(edits.get(path, {}))
        entry.update(path=path, original_path=move['old_path'], old_blob=move['old_blob'],
                     new_blob=h.git_blob(after), old_sha256=sha(original), new_sha256=sha(after),
                     content_edits=h.byte_hunks(original, after), reference_policy='live',
                     reason='Account for maintained path repairs from the original baseline, including '
                     'the independently reviewed source-reference child of ' + PARENT +
                     '; preserve recorded mathematics, public declarations, data, historical inputs, and statuses.')
        require(h.restore_edits(after, entry['content_edits']) == original, 'Baseline inverse: ' + path)
        edits[path] = entry
    document['edits'] = sorted(edits.values(), key=lambda row: row['path'])
    require({row['old_path']: row['new_path'] for row in document['moves']} ==
            {row['old_path']: row['new_path'] for row in parent_document['moves']}, 'Physical mapping changed')
    require([row for row in document['moves'] if row.get('reference_policy') == 'historical'] == frozen,
            'Frozen identities changed in the manifest')
    for row in document['moves']:
        old = parent_moves[row['new_path']]
        allowed = {'new_blob', 'new_sha256', 'new_bytes'} if row['new_path'] in source_paths else set()
        require({k: v for k, v in row.items() if k not in allowed} ==
                {k: v for k, v in old.items() if k not in allowed}, 'Unapproved move metadata: ' + row['new_path'])
    require({row['path']: row for row in document['edits'] if row['path'] not in source_paths} ==
            {row['path']: row for row in parent_document['edits'] if row['path'] not in source_paths},
            'Unrelated baseline edit record changed')
    require({k: v for k, v in document.items() if k not in ('moves', 'edits')} ==
            {k: v for k, v in parent_document.items() if k not in ('moves', 'edits')},
            'Unapproved top-level manifest change')
    baseline = h.tree(BASE)
    require(len(baseline) == 17563, 'Full 17563-file original baseline unavailable')
    preservation = h.validate_whole(document, baseline)
    manifest = encoded(document)

    stage = 'prepare_known_audit_payloads'
    control_record = {'schema_version': 1, 'status': 'PASS', 'source_parent': PARENT,
        'accepted_preview_sha256': sha(preview_bytes), 'applied_receipt_sha256': sha(applied_bytes),
        'independent_review_sha256': sha(review_bytes), 'control_binding': binding,
        'actual_parent_before_sha256': sha(bodies[SHARED][0]),
        'actual_child_after_sha256': sha(bodies[SHARED][1]),
        'original_control_blob_read_fresh': True,
        'non_doc_executable_bytes_and_ast_identical': True, 'new_research_runs': 0,
        'scope': 'Bind existing control evidence to the identical shared-helper executable body. '
                 'Only its module docstring path changes. This is not a new mathematical search, '
                 'changed-module Lean verification, or native acceptance result.'}
    initial_bytes, initial = json_input(W / 'owned_lean_reference_initial_preview_review.json')
    require(sha(initial_bytes) == review['initial_review']['finding_receipt_sha256'],
            'Initial failed Base20 review hash mismatch')
    require(initial['initial_preview_sha256'] == review['initial_review']['initial_preview_sha256'],
            'Initial failed preview identity mismatch')
    finalizer_bytes = Path(__file__).read_bytes()
    payloads = {F: manifest,
        D + 'owned_source_reference_preview.json': preview_bytes,
        D + 'owned_source_reference_repairs.json': applied_bytes,
        D + 'owned_source_reference_independent_review.json': review_bytes,
        D + 'owned_source_reference_approval.json': approval_bytes,
        D + 'owned_source_reference_initial_review.json': initial_bytes,
        D + 'owned_source_reference_control_rebinding.json': encoded(control_record),
        D + 'owned_source_reference_finalizer.py': finalizer_bytes}
    component_names = {'unchanged_18': 'fixed_subset', 'revised_3_inputs': 'portable_inputs',
                       'actual_final_Lean_targets': 'target_identity'}
    require(set(review['component_reviews']) == set(component_names), 'Unexpected component review set')
    for key, suffix in component_names.items():
        entry = review['component_reviews'][key]
        component_path = Path(entry['path'])
        require(component_path.resolve().parent == W.resolve(), 'Component review outside scratch')
        raw = component_path.read_bytes()
        require(sha(raw) == entry['sha256'], 'Component review SHA: ' + key)
        payloads[D + 'owned_source_reference_' + suffix + '_review.json'] = raw
    readme_addition = (
        '\n## Maintained source references to final Lean packages\n\n'
        'The [source-reference preservation record](owned_source_reference_preservation.json) '
        'binds a child of candidate `' + PARENT + '`. The approved child changes ' +
        str(len(proposals)) + ' maintained source files with ' + str(edit_count) +
        ' recorded UTF-8 byte edit blocks, including three portable Base20 input expressions. '
        'The accepted preview, applied receipt, independent reviews, and initial Base20 '
        'revision request are retained beside it.\n\n'
        'The [shared neutral-helper binding](owned_source_reference_control_rebinding.json) '
        'ties the new source blob to the existing control source through identical executable '
        'bytes after removing the module docstring. No mathematical search was rerun. '
        'All 261 historical or intentional references and all 49 frozen inputs remain unchanged.\n\n'
        'The complete fragment preserves all 6,139 path mappings and reconstructs all '
        '17,563 original baseline files. Every other committed source and earlier review '
        'record retains its parent bytes and mode. Full integrated Lean compilation, '
        'official kernel replay, and mathematical acceptance remain separate requirements.\n'
    ).encode('utf-8')
    payloads[README] = h.read_git(PARENT, README) + readme_addition
    report_path = D + 'owned_source_reference_preservation.json'
    new_paths = sorted([path for path in payloads if path not in parent_tree] + [report_path])
    report = {'schema_version': 1, 'status': 'PASS', 'parent_candidate': PARENT,
        'parent_git_tree': parent_tree_oid, 'base_commit': BASE,
        'reviewed_checker_sha256': HELPER_SHA, 'finalizer_sha256': sha(finalizer_bytes),
        'accepted_preview_sha256': sha(preview_bytes), 'applied_receipt_sha256': sha(applied_bytes),
        'independent_review_sha256': sha(review_bytes), 'approval_sha256': sha(approval_bytes),
        'initial_failed_review_sha256': sha(initial_bytes),
        'source_files_changed': len(proposals), 'source_edit_blocks': edit_count,
        'source_changes': source_records, 'physical_move_count': len(document['moves']),
        'complete_manifest_sha256': sha(manifest), 'complete_manifest_blob': h.git_blob(manifest),
        'parent_manifest_sha256': sha(parent_manifest), 'inverse_edit_files': len(document['edits']),
        'preservation': preservation, 'prewrite_parent_tree_validation': prewrite_tree,
        'preserved_references': preservation_counts, 'frozen_original_identities': 49,
        'all_other_parent_source_and_review_records_unchanged': True,
        'uri_bytes_unchanged_in_all_changed_sources': True,
        'allowed_existing_metadata_changes': [F, README], 'new_audit_paths': new_paths,
        'metadata_payloads_excluding_this_self_record': [
            {'path': path, 'blob': h.git_blob(raw), 'sha256': sha(raw), 'mode': '100644'}
            for path, raw in sorted(payloads.items())],
        'historical_reference_metadata_location': D + 'owned_source_reference_repairs.json',
        'source_scope': 'Only approved source payloads, the complete fragment, the exact README '
                        'append, and listed new audit files may differ from the parent.',
        'native_or_mathematical_acceptance': False}
    payloads[report_path] = encoded(report)
    expected_final_tree = copy.deepcopy(expected_source_tree)
    for path, raw in payloads.items():
        h.safe_path(path)
        require(path not in source_paths, 'Metadata write would overwrite a research source')
        if path in parent_tree:
            require(path in (F, README), 'Attempt to overwrite an earlier review: ' + path)
            require(parent_tree[path]['mode'] == '100644', 'Metadata parent mode: ' + path)
        else:
            require(not (R / path).exists() and not (R / path).is_symlink(), 'Audit path exists: ' + path)
        require((R / path).parent.is_dir(), 'Missing audit directory: ' + path)
        expected_final_tree[path] = {'blob': h.git_blob(raw), 'mode': '100644'}

    stage = 'write_approved_metadata_only'
    for path, raw in payloads.items():
        target = R / path
        target.write_bytes(raw)
        target.chmod(0o644)
        written.append(path)
    stage = 'complete_final_tree'
    final_tree = exact_tree(h, expected_final_tree, stage)
    require(git('rev-parse', 'HEAD') == PARENT, 'HEAD changed during finalization')
    result = {'status': 'PASS', 'parent_candidate': PARENT, 'parent_git_tree': parent_tree_oid,
        'base_commit': BASE, 'original_files': len(baseline), 'physical_moves': len(document['moves']),
        'frozen_files': 49, 'source_files_changed': len(proposals), 'source_edit_blocks': edit_count,
        'source_files_written_by_finalizer': 0, 'metadata_files_written': written,
        'new_audit_files': len(new_paths), 'inverse_edit_files': len(document['edits']),
        'accepted_preview_sha256': sha(preview_bytes), 'applied_receipt_sha256': sha(applied_bytes),
        'independent_review_sha256': sha(review_bytes), 'approval_sha256': sha(approval_bytes),
        'finalizer_sha256': sha(finalizer_bytes), 'manifest_sha256': sha(manifest),
        'manifest_blob': h.git_blob(manifest), 'whole_preservation': preservation,
        'prewrite_tree': prewrite_tree, 'final_tree': final_tree, 'preserved_references': preservation_counts,
        'all_other_parent_bytes_and_modes_unchanged': True,
        'mathematical_programs_executed': 0, 'lean_gates_executed': 0, 'git_commits_created': 0}
    RESULT.write_bytes(encoded(result))
    stage = 'completed'
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        failure = {'status': 'FAIL', 'stage': stage, 'parent_candidate': PARENT,
            'error_type': type(error).__name__, 'error': str(error),
            'metadata_files_written_before_failure': written, 'source_files_written_by_finalizer': 0,
            'traceback': traceback.format_exc()}
        index = 1
        while (W / ('owned_source_reference_finalization_failure_%03d.json' % index)).exists():
            index += 1
        failure_path = W / ('owned_source_reference_finalization_failure_%03d.json' % index)
        failure_path.write_bytes(encoded(failure))
        raise
