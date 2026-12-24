#!/usr/bin/env python3
"""Read-only source/API review of the later owned64 compactCore consumer."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/tmp/p196-r60-bindings')
PREFIX = Path('P196/FoldedDFAMonitor/Native22Refutation')
NAME = 'SavedCoreConsequences19912_19975'
NS = 'Agent104.DFASafety.Native22Refutation'
GLOBAL = 'SavedGlobalBindings19912_19975'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pin(path):
    path = Path(path)
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw),
            'sha256': hashlib.sha256(raw).hexdigest()}


def main():
    source = ROOT / 'lean' / PREFIX / f'{NAME}.lean'
    before = pin(source)
    text = source.read_text()
    generation_path = ROOT / 'reviews/core_consequences_generation.json'
    generation = json.loads(generation_path.read_text())
    need(before == generation['source'], 'Consumer source differs from generation')
    data = json.loads(Path(generation['input']['path']).read_text())
    need(pin(generation['input']['path']) == generation['input'], 'Input identity mismatch')
    need(generation['input']['sha256'] ==
         '6dbd42b1f27b4caac2d75f1567e57e7a03d6afc373f64f811e92d177f9d05e10',
         'Wrong independent data input')
    rows = data['records']
    frozen_path = Path(generation['frozen_source_inventory']['path'])
    need(pin(frozen_path) == generation['frozen_source_inventory'], 'Frozen inventory changed')
    frozen = json.loads(frozen_path.read_text())
    need(len(frozen['sources']) == 12, 'Wrong frozen module count')
    for item in frozen['sources']:
        need(pin(item['path']) == item, f'Frozen module changed: {item["path"]}')
    imports = re.findall(r'^import (\S+)$', text, re.M)
    need(imports == [f'P196.FoldedDFAMonitor.Native22Refutation.{GLOBAL}'],
         'Unexpected consumer import')
    declarations = re.findall(r'^theorem (\S+)', text, re.M)
    need(declarations == ['selected_hints_initial', 'selected_compactCore_entails_learned'],
         'Unexpected theorem inventory')
    need(re.findall(r'^#print axioms (\S+)$', text, re.M) == declarations,
         'Incomplete public endpoint audit list')
    need(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|run_elab|run_meta|implemented_by)\b',
                       text), 'Forbidden proof token')
    need('all_hints_prior' not in text, 'Unnecessary all_hints_prior theorem/use')
    need(len(re.findall(r'\bentails_of_local_unsat\b', text)) == 1,
         'Generic entailment API is not used exactly once')
    case_line = re.search(r'^    have hjcases : (.*) := by omega$', text, re.M)
    need(case_line is not None, 'Missing interval case split')
    alternatives = case_line.group(1).split(' ∨ ')
    need(alternatives == [f'j.val = {n}' for n in range(449, 513)],
         'Interval cases have a gap, duplicate, or excess')
    case_pattern = (
        r'^    · have hj : j = \(⟨(\d+), by decide⟩ : Fin 11649\) := Fin\.ext h\n'
        r'      subst j\n'
        r'      unfold SavedTraceAssembly\.savedHintIndices\n'
        r'      rw \[SavedGlobalBindings19912_19975\.learnedHints(\d+)_binding\]\n'
        r'      decide \+kernel$')
    cases = [(int(a), int(b)) for a, b in re.findall(case_pattern, text, re.M)]
    need(cases == [(r['learned_index'], r['saved_id']) for r in rows],
         'A concrete initial-hint proof uses the wrong original action')
    need(len(cases) == text.count('      decide +kernel') == 64,
         'Unexpected finite-check count')
    hint_statement = (
        'theorem selected_hints_initial (j : Fin 11649)\n'
        '    (hl : 449 ≤ j.val) (hu : j.val < 513) :\n'
        '    ∀ k ∈ SavedTraceAssembly.savedHintIndices j, k < 19462 := by')
    need(hint_statement in text, 'Wrong initial-hint theorem statement')
    need('(SavedTraceAssembly.savedHintIndices j).all (fun k => decide (k < 19462)) = true' in text,
         'Boolean check has the wrong predicate')
    need('exact of_decide_eq_true (List.all_eq_true.mp hcheck k hk)' in text,
         'Missing Boolean-to-membership consequence')
    core_proof = (
        'theorem selected_compactCore_entails_learned (j : Fin 11649)\n'
        '    (hl : 449 ≤ j.val) (hu : j.val < 513) :\n'
        '    EntailsClause compactCore (SavedTraceAccess.learnedClause j) := by\n'
        '  apply entails_of_local_unsat\n'
        '    (hints := (SavedTraceAssembly.savedHintIndices j).map SavedTraceAssembly.savedClause)\n'
        '  · intro d hd\n'
        '    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩\n'
        '    exact SavedTraceAssembly.savedClause_initial_entailed\n'
        '      ⟨k, selected_hints_initial j hl hu k hk⟩\n'
        '  · exact SavedGlobalBindings19912_19975.selected_local_claims j hl hu')
    need(core_proof in text, 'Core entailment proof differs from the reviewed API composition')
    global_text = (ROOT / 'lean' / PREFIX / f'{GLOBAL}.lean').read_text()
    for row in rows:
        ordinal, sid = row['learned_index'], row['saved_id']
        raw = row['saved_hints']
        array = '#[' + ', '.join(map(str, raw)) + ']'
        expected = (f'theorem learnedHints{sid}_binding :\n'
                    f'    SavedTraceAccess.learnedHints ⟨{ordinal}, by decide⟩ = {array} := by')
        need(expected in global_text, 'Existing hint binding does not match independent input')
        need(row['saved_hint_indices'] == [n - 1 for n in raw], 'ID conversion mismatch')
        need(all(0 < n <= 19462 for n in raw), 'Original hint is not initial')
    global_statement = (
        'theorem selected_local_claims (j : Fin 11649)\n'
        '    (hl : 449 ≤ j.val) (hu : j.val < 513) :\n'
        '    CNF.Unsat\n'
        '      ((SavedTraceAssembly.savedHintIndices j).map SavedTraceAssembly.savedClause ++\n'
        '        negUnits (SavedTraceAccess.learnedClause j)) := by')
    need(global_statement in global_text, 'Wrong local UNSAT premise type')
    apis = {}
    for item in generation['accepted_api_sources']:
        need(pin(item['path']) == item, 'Accepted API source changed')
        apis[Path(item['path']).stem] = Path(item['path']).read_text()
    need('theorem entails_of_local_unsat {base hints : CNF α} {c : CNF.Clause α}\n'
         '    (hh : ∀ d ∈ hints, EntailsClause base d)\n'
         '    (h : CNF.Unsat (hints ++ negUnits c)) :\n'
         '    EntailsClause base c := by' in apis['RupComposition'],
         'Entailment composition API differs')
    need('theorem savedClause_initial_entailed (i : Fin 19462) :\n'
         '    EntailsClause compactCore (savedClause i.val) := by' in apis['SavedTraceAssembly'],
         'Initial-clause entailment API differs')
    need('def savedHintIndices (j : Fin 11649) : List Nat :=\n'
         '  (learnedHints j).toList.map (fun id => id - 1)' in apis['SavedTraceAssembly'],
         'Saved hint accessor differs')
    need(before == pin(source), 'Consumer changed during read-only review')
    result = {
        'schema': 'p196-r60-core-consequences-source-review-v1',
        'status': 'SOURCE_MATH_API_REVIEW_PASS_NOT_COMPILED',
        'reviewer': pin(Path(__file__)), 'source': before,
        'generation_manifest': pin(generation_path),
        'independent_input': generation['input'],
        'frozen_prerequisite_inventory': pin(frozen_path),
        'frozen_prerequisite_modules_unchanged': 12,
        'public_endpoints': generation['public_endpoints'],
        'endpoint_count': 2, 'exact_case_coverage': [449, 513],
        'hint_occurrences_checked': sum(len(r['saved_hints']) for r in rows),
        'distinct_initial_hint_ids': len(data['initial_hint_ids']),
        'largest_zero_based_hint_index': max(k for r in rows for k in r['saved_hint_indices']),
        'exact_original_learnedHints_bindings_reused': 64,
        'new_generic_entailment_or_hint_order_theorems': 0,
        'reasoning_interface': [
            'For each of the 64 exact original arrays, every saved zero-based hint index is below19462.',
            'List.all_eq_true and of_decide_eq_true extract the range-restricted initial-hint bound.',
            'Every mapped clause therefore uses savedClause_initial_entailed on a Fin19462 index.',
            'entails_of_local_unsat combines those initial-core entailments with selected_local_claims.',
        ],
        'dependency_status': 'Generic composition/initial-clause APIs use the accepted frozen manifest; the selected local/global modules and this new consumer remain pending native verification.',
        'added_to_pending022_or_initial_hosted_scope': False,
        'new_native_invocations': 0, 'runner_modified': False,
        'limitations': 'This is a source/API review, not Lean elaboration, kernel replay, or imported axiom acceptance. It proves no complete-trace refutation and asserts no P196 conclusion.',
    }
    target = ROOT / 'reviews/core_consequences_source_review.json'
    target.write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'review': pin(target),
                      'source': before, 'endpoint_count': 2}, indent=2))


if __name__ == '__main__':
    main()
