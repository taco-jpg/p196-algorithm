#!/usr/bin/env python3
"""Generate only the range-restricted compactCore consumer for actions19912..19975.

This writes one later source-only module and its manifest. It neither modifies
the frozen twelve prerequisite modules nor runs Lean, a checker, or a solver.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/tmp/p196-r60-bindings')
OWNER = Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta/local_lean')
PREFIX = Path('P196/FoldedDFAMonitor/Native22Refutation')
MODULE_PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
NS = 'Agent104.DFASafety.Native22Refutation'
NAME = 'SavedCoreConsequences19912_19975'
GLOBAL = 'SavedGlobalBindings19912_19975'
INPUT = ROOT / 'data/selected64_independent.json'
INPUT_SHA = '6dbd42b1f27b4caac2d75f1567e57e7a03d6afc373f64f811e92d177f9d05e10'
FROZEN = ROOT / 'reviews/core_consequences_frozen_sources.json'
FROZEN_SHA = '44fb23302b0db9b1dac46352415bbb1153e9a5de7926102263055da264a36a6f'
BASE = ROOT / 'reviews/dependency_reuse.json'
BASE_SHA = 'd4fb507669982bf90dcfd7b843d817e39038bc916e08b0e8aec16241c7296dbd'
MANIFEST = ROOT / 'reviews/core_consequences_generation.json'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pin(path):
    path = Path(path)
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw),
            'sha256': hashlib.sha256(raw).hexdigest()}


def verify(expected):
    need(pin(expected['path']) == expected, f'Frozen file changed: {expected["path"]}')


def main():
    for path, expected in [(INPUT, INPUT_SHA), (FROZEN, FROZEN_SHA), (BASE, BASE_SHA)]:
        need(pin(path)['sha256'] == expected, f'Input pin changed: {path}')
    data = json.loads(INPUT.read_text())
    rows = data['records']
    need([r['saved_id'] for r in rows] == list(range(19912, 19976)), 'Wrong action interval')
    need([r['learned_index'] for r in rows] == list(range(449, 513)), 'Wrong learned interval')
    frozen = json.loads(FROZEN.read_text())
    need(len(frozen['sources']) == 12 and not frozen['exact_owned_consumer_found'],
         'Wrong prerequisite inventory')
    for source in frozen['sources']:
        verify(source)
        declarations = re.findall(r'^(?:private )?theorem\s+([^\s:]+)(.*?)\s*:=\s*by',
                                  Path(source['path']).read_text(), re.M | re.S)
        need(not any('EntailsClause compactCore' in typ for _, typ in declarations),
             'An existing owned consumer needs review before generating another')
    base = json.loads(BASE.read_text())
    modules = {m['module']: m for m in base['modules']}
    api_sources = []
    for suffix in ['RupComposition', 'SavedTraceAssembly', 'SavedTraceAccess']:
        dependency = modules[MODULE_PREFIX + suffix]
        verify(dependency['source'])
        api_sources.append(dependency['source'])
    global_path = ROOT / 'lean' / PREFIX / f'{GLOBAL}.lean'
    global_text = global_path.read_text()
    mapping = []
    for row in rows:
        sid, ordinal = row['saved_id'], row['learned_index']
        raw_hints, indices = row['saved_hints'], row['saved_hint_indices']
        need(indices == [h - 1 for h in raw_hints], 'Original ID conversion mismatch')
        need(all(0 < h <= 19462 for h in raw_hints), 'Non-initial raw hint')
        need(all(k < 19462 for k in indices), 'Non-initial saved hint index')
        need(all(k == 'initial' for k in row['hint_kinds']), 'Unexpected hint kind')
        literal = '#[' + ', '.join(map(str, raw_hints)) + ']'
        statement = (f'theorem learnedHints{sid}_binding :\n'
                     f'    SavedTraceAccess.learnedHints ⟨{ordinal}, by decide⟩ = {literal} := by\n')
        need(statement in global_text, 'Existing exact learnedHints statement differs')
        mapping.append({'saved_id': sid, 'learned_index': ordinal,
                        'hint_occurrences': len(indices), 'largest_hint_index': max(indices),
                        'exact_binding': f'{NS}.{GLOBAL}.learnedHints{sid}_binding'})
    need(sum(r['hint_occurrences'] for r in mapping) == 3239, 'Wrong hint occurrence count')

    lines = [
        f'import {MODULE_PREFIX}{GLOBAL}', '',
        '/-! SOURCE-ONLY CONSUMER, outside the frozen twelve-module verification scope.',
        'All3239 hints of actions19912..19975 are initial clauses of the original compact core.',
        'The range-restricted consequence reuses the original semantic composition API.',
        'This module and its pending local/global prerequisites require native verification.',
        'No full saved-trace refutation or P196 verdict is asserted. -/',
        f'namespace {NS}.{NAME}',
        'open Std.Sat', f'open {NS}.RupComposition', '',
        'set_option autoImplicit false', 'set_option Elab.async false',
        'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '',
        '/-- Every hint in this selected interval is an original initial clause. -/',
        'theorem selected_hints_initial (j : Fin 11649)',
        '    (hl : 449 ≤ j.val) (hu : j.val < 513) :',
        '    ∀ k ∈ SavedTraceAssembly.savedHintIndices j, k < 19462 := by',
        '  have hcheck :',
        '      (SavedTraceAssembly.savedHintIndices j).all (fun k => decide (k < 19462)) = true := by',
        '    have hjcases : ' + ' ∨ '.join(f'j.val = {i}' for i in range(449, 513)) + ' := by omega',
        '    rcases hjcases with ' + ' | '.join(['h'] * 64),
    ]
    for row in rows:
        sid, ordinal = row['saved_id'], row['learned_index']
        lines += [
            f'    · have hj : j = (⟨{ordinal}, by decide⟩ : Fin 11649) := Fin.ext h',
            '      subst j',
            '      unfold SavedTraceAssembly.savedHintIndices',
            f'      rw [{GLOBAL}.learnedHints{sid}_binding]',
            '      decide +kernel',
        ]
    lines += [
        '  intro k hk',
        '  exact of_decide_eq_true (List.all_eq_true.mp hcheck k hk)', '',
        '/-- Each selected learned clause follows from the original compact core alone. -/',
        'theorem selected_compactCore_entails_learned (j : Fin 11649)',
        '    (hl : 449 ≤ j.val) (hu : j.val < 513) :',
        '    EntailsClause compactCore (SavedTraceAccess.learnedClause j) := by',
        '  apply entails_of_local_unsat',
        '    (hints := (SavedTraceAssembly.savedHintIndices j).map SavedTraceAssembly.savedClause)',
        '  · intro d hd',
        '    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩',
        '    exact SavedTraceAssembly.savedClause_initial_entailed',
        '      ⟨k, selected_hints_initial j hl hu k hk⟩',
        f'  · exact {GLOBAL}.selected_local_claims j hl hu', '',
        '#print axioms selected_hints_initial',
        '#print axioms selected_compactCore_entails_learned', '',
        f'end {NS}.{NAME}', '',
    ]
    text = '\n'.join(lines)
    need(len(re.findall(r'^theorem ', text, re.M)) == 2, 'Unexpected public endpoint count')
    need(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|run_elab|run_meta|implemented_by)\b',
                       text), 'Forbidden proof token')
    target = ROOT / 'lean' / PREFIX / f'{NAME}.lean'
    if target.exists():
        need(target.read_text() == text, 'Refusing to overwrite a changed consumer')
    else:
        target.write_text(text)
    for source in frozen['sources']:
        verify(source)
    result = {
        'schema': 'p196-r60-core-consequences-source-only-v1',
        'status': 'GENERATED_UNCOMPILED',
        'generator': pin(Path(__file__)), 'source': pin(target),
        'input': pin(INPUT), 'frozen_source_inventory': pin(FROZEN),
        'prerequisite_source_manifest': pin(ROOT / 'reviews/global_bindings_source_manifest.json'),
        'accepted_api_dependency_manifest': pin(BASE), 'accepted_api_sources': api_sources,
        'pending_prerequisite_module': MODULE_PREFIX + GLOBAL,
        'imports': [MODULE_PREFIX + GLOBAL],
        'public_endpoints': [f'{NS}.{NAME}.selected_hints_initial',
                             f'{NS}.{NAME}.selected_compactCore_entails_learned'],
        'selected_action_ids': [19912, 19975], 'learned_index_half_open_interval': [449, 513],
        'hint_occurrences': 3239, 'distinct_initial_hints': len(data['initial_hint_ids']),
        'largest_zero_based_hint_index': max(r['largest_hint_index'] for r in mapping),
        'action_binding_inventory': mapping,
        'new_generic_entailment_proofs': 0, 'all_hints_prior_reproved': False,
        'frozen_prerequisite_modules_changed': 0, 'runner_modified': False,
        'compiler_invocations': 0, 'kernel_replays': 0, 'solver_invocations': 0,
        'added_to_pending022_or_initial_hosted_scope': False,
        'significance': 'Once verified with its prerequisites, the two endpoints let later saved clauses consume these 64 original-core consequences without requiring the complete saved-sequence assembly.',
        'remaining': 'Source/API review, strict Lean compilation, same-object official replay, and imported endpoint axiom audit. No native acceptance is asserted.',
    }
    MANIFEST.write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'source': pin(target),
                      'manifest': pin(MANIFEST), 'endpoints': result['public_endpoints']}, indent=2))


if __name__ == '__main__':
    main()
