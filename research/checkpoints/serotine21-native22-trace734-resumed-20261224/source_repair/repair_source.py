#!/usr/bin/env python3
"""Repair only the193 observed elaboration/parser errors in frozen trace734.

This program edits a new source copy. It does not execute Lean or a controller.
"""
from pathlib import Path
import collections
import difflib
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ORIGINAL = ROOT / 'actual_run51667493872/artifact/sources/SavedRup19528_19591OriginalTrace.lean.txt'
LOG = ROOT / 'actual_run51667493872/original_compile.log'
ORIGINAL_PIN = '430dd03685808ef327e9a62d6e67a2902cbc57769ed1e3eaf117a71772f8f771'
OPTION_TYPE = 'Option Std.Tactic.BVDecide.LRAT.IntAction'
CONSTRUCTOR = 'Std.Tactic.BVDecide.LRAT.Action.addRup'
DOC = '/-- Existing two accepted prior-hint ranges restricted to the same owned interval. -/'
PLAIN_DOC = '/- Existing two accepted prior-hint ranges restricted to the same owned interval. -/'
DECODE = 'c.toList.map (fun l => (l.natAbs - 1, decide (0 < l)))'
PATTERN = re.compile(
    r'(def traceClause(?P<id>\d+) : CNF\.Clause Nat :=\n)'
    r'  match (?P<lookup>traceBlock\d{3}\[\d+\]\?) with\n'
    r'  \| some \(\.addRup _ c _\) => ')


def record(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def theorem_records(text):
    # Generated theorem bodies are indented; these are the original top-level boundaries.
    boundaries = list(re.finditer(r'(?m)^(?:theorem |def |abbrev |open |namespace |end(?: |$)|#print |set_option |/[-*]|--)', text))
    result = []
    for i, boundary in enumerate(boundaries):
        start = boundary.start()
        if not text.startswith('theorem ', start):
            continue
        end = boundaries[i + 1].start() if i + 1 < len(boundaries) else len(text)
        declaration = text[start:end].rstrip()
        header, body = declaration.split(':=', 1)
        name = re.match(r'theorem ([A-Za-z0-9_]+)', header).group(1)
        result.append((name, header, body))
    return result


def main():
    original_bytes = ORIGINAL.read_bytes()
    assert hashlib.sha256(original_bytes).hexdigest() == ORIGINAL_PIN and len(original_bytes) == 620934
    old = original_bytes.decode()
    matches = list(PATTERN.finditer(old))
    assert [int(m['id']) for m in matches] == list(range(19528, 19592))
    assert old.count(DECODE) == 64
    for m in matches:
        assert old[m.end():].startswith(DECODE + '\n  | _ => []')
    assert old.count(DOC) == 1 and DOC + '\nopen SavedTraceAssembly SavedHintOrder' in old
    def replace(m):
        return (m[1] + '  match (' + m['lookup'] + ' : ' + OPTION_TYPE + ') with\n'
                '  | some (' + CONSTRUCTOR + ' _ c _) => ')
    repaired = PATTERN.sub(replace, old).replace(DOC, PLAIN_DOC)
    assert repaired.count(' : ' + OPTION_TYPE + ') with') == 64
    assert repaired.count('some (' + CONSTRUCTOR + ' _ c _)') == 64
    assert repaired.count(DECODE) == 64
    # Exact inverse establishes that no other source byte changed.
    inverse = re.sub(r'  match \((traceBlock\d{3}\[\d+\]\?) : ' + re.escape(OPTION_TYPE) + r'\) with',
                     r'  match \1 with', repaired)
    inverse = inverse.replace('some (' + CONSTRUCTOR + ' _ c _)', 'some (.addRup _ c _)')
    inverse = inverse.replace(PLAIN_DOC, DOC)
    assert inverse.encode() == original_bytes
    original_theorems, repaired_theorems = theorem_records(old), theorem_records(repaired)
    assert len(original_theorems) == 734 and original_theorems == repaired_theorems
    assert re.findall(r'(?m)^import .+$', old) == re.findall(r'(?m)^import .+$', repaired)
    assert re.findall(r'\b\d+\b', old) == re.findall(r'\b\d+\b', repaired)
    assert re.findall(r'(?m)^#print axioms .+$', old) == re.findall(r'(?m)^#print axioms .+$', repaired)
    assert len(re.findall(r'(?m)^#print axioms ', repaired)) == 734
    assert '(hl : 65 ≤ j.val) (hu : j.val < 129)' in repaired
    assert '(_hl : 65 ≤ j.val) (hu : j.val < 129)' in repaired
    assert not re.search(r'\b(?:sorry|admit|native_decide|axiom)\b', repaired)
    part = HERE / 'evidence/TraceParts.Part000.lean.txt'
    actions = HERE / 'evidence/StdLRATActions.lean.txt'
    assert record(part)['sha256'] == '7ea56d2d59af94acd38981f4465826ecb1b881628e0536d1ae81bbd7047415fa'
    assert record(actions)['sha256'] == '6d9996944e1e803dfd0d16c1c5d910b6ce5d5721bef88383158a424f848ea3fd'
    for block in sorted(set(m['lookup'].split('[')[0] for m in matches)):
        assert 'def ' + block + ' : List Std.Tactic.BVDecide.LRAT.IntAction :=' in part.read_text()
    assert '| addRup (id : Nat) (c : β) (rupHints : Array Nat)' in actions.read_text()
    assert 'abbrev IntAction : Type := Action (Array Int) Nat' in actions.read_text()
    candidate = HERE / ORIGINAL.name
    candidate.write_bytes(repaired.encode())
    diff = HERE / 'repair01.patch'
    diff.write_text(''.join(difflib.unified_diff(old.splitlines(True), repaired.splitlines(True),
        fromfile='failed430dd036/SavedRup19528_19591OriginalTrace.lean',
        tofile='repair01/SavedRup19528_19591OriginalTrace.lean', n=3)))
    actual_errors = collections.Counter(re.findall(r'error: ([^\n]+)', LOG.read_text()))
    assert sorted(actual_errors.values()) == [1, 64, 64, 64]
    statement_digest = hashlib.sha256(json.dumps(original_theorems, ensure_ascii=False, separators=(',', ':')).encode()).hexdigest()
    report = {
        'schema': 'p196-trace734-explicit-lrat-pattern-repair01-v1',
        'status': 'SOURCE_ONLY_UNCOMPILED_PENDING_ACTUAL_REPAIRED_GATE',
        'original': record(ORIGINAL), 'candidate': record(candidate), 'diff': record(diff),
        'repair_generator': record(Path(__file__)), 'actual_error_log': record(LOG),
        'actual_error_classes': dict(actual_errors),
        'edits': {'typed_match_scrutinees': 64, 'fully_qualified_constructor_patterns': 64,
                  'unattached_documentation_comment_to_plain_comment': 1},
        'scrutinee_type': OPTION_TYPE, 'constructor': CONSTRUCTOR,
        'decode_unchanged': DECODE, 'default_branch_unchanged': '| _ => []',
        'affected_definitions': [{'saved_id': int(m['id']), 'lookup': m['lookup']} for m in matches],
        'preservation': {'exact_inverse_recovers_all_original_bytes': True,
            'all734_theorem_headers_and_proof_bodies_byte_identical': True,
            'theorem_records_sha256': statement_digest, 'all_numeric_tokens_identical': True,
            'all734_axiom_print_names_and_order_identical': True, 'all6_direct_imports_identical': True,
            'accepted99_import_map_unchanged': '5d8a69084855299556edf0ccddabdd379fcc2a8bef7a04d4bf931ff32a7a57f3',
            'aggregate_bounds': ['65 ≤ j.val', 'j.val < 129'], 'index_type': 'Fin 11649'},
        'type_evidence': {'accepted_trace_source': record(part),
            'accepted_trace_commit': '2ca4ecf9e7d2987d428b46809a715f64e5df1ef8',
            'accepted_trace_git_blob': 'f6aea8718e8570804aa6bf45107b627d937b13e4',
            'official_lean419_action_source': record(actions),
            'runtime_manifest_sha256': '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'},
        'original_generator_sha256_from_candidate_manifest': 'fa581e02b36930f80af8292a4e5b7d96392203b8227bed8ce44951759c94ae4e',
        'original_generator_available_locally': False,
        'original_artifact_modified': False, 'frozen_controls_modified': False,
        'native_invocations': 0, 'version_queries': 0, 'remote_writes': 0,
        'new_holes_or_axioms': False, 'new_mathematical_acceptance': False}
    (HERE / 'repair_report.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    assert ORIGINAL.read_bytes() == original_bytes
    print(json.dumps({'candidate': record(candidate), 'diff': record(diff),
                      'report': record(HERE / 'repair_report.json'), 'theorems_preserved': 734}))


if __name__ == '__main__':
    main()
