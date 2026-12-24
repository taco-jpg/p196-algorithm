#!/usr/bin/env python3
"""Independent source/API comparison only; no native gate or new census."""
import hashlib
import json
import re
from datetime import datetime, timezone
from pathlib import Path

WORK = Path('/workspace/scratch/e7d374d77b0e/work59')
PROV = WORK / 'global_provenance'
BASE = PROV.parent / 'global_lean_env/P196/FoldedDFAMonitor/Native22Refutation'
SOURCE_PIN = 'c61314bebee78901438f83235ff2f64b73507634e3c2a8a1ce5a9aec40bcfc83'
INPUT_PIN = '3ceb34d434bd123d8c960b04cfcf4135c7718106786a82908e27ffaf470ae8b2'

def record(path):
    b = path.read_bytes()
    return {'path': str(path), 'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}

p = WORK / 'drafts/SavedRup20040_20103OriginalCore64.lean.txt'
source_record = record(p)
assert source_record['sha256'] == SOURCE_PIN
source = p.read_text()
original_path = WORK / 'data/exact_saved_actions_20040_20103.json'
assert record(original_path)['sha256'] == INPUT_PIN
original = {r['saved_id']: r for r in json.loads(original_path.read_text())['records']}
owned = list(range(20040, 20104))
bindings = {}
binding_sources = []
pattern = r'theorem action_(\d+)_exact : learnedAction \(⟨(\d+), by decide⟩ : Fin 11649\) = \.addRup (\d+) #\[([^\]]*)\] #\[([^\]]*)\] := by'
for name in ['SavedRup20040_20103OriginalBindings37', 'SavedRup20040_20103OriginalBindingsRemaining27']:
    path = WORK / 'drafts' / (name + '.lean.txt')
    binding_sources.append(record(path))
    for sid, idx, ident, clause, hints in re.findall(pattern, path.read_text()):
        sid, idx, ident = int(sid), int(idx), int(ident)
        assert sid == ident and sid not in bindings
        cl = [int(x) for x in clause.split(',') if x.strip()]
        hs = [int(x) for x in hints.split(',') if x.strip()]
        row = original[sid]
        assert idx == row['learned_index'] == sid - 19463
        assert cl == row['learned_clause'] and hs == row['saved_hints']
        bindings[sid] = {'namespace': name, 'index': idx, 'hints': hs}
assert sorted(bindings) == owned

case_pattern = r'\(⟨(\d+), by decide⟩ : Fin 11649\)\)\.all \(fun k => decide \(k < 19462\)\) = true\s+simp only \[savedHintIndices, learnedHints, ([A-Za-z0-9_]+)\.action_(\d+)_exact\] <;>\s+decide \+kernel'
cases = [(int(i), ns, int(sid)) for i, ns, sid in re.findall(case_pattern, source)]
assert len(cases) == 64
assert source.count('refine Fin.cases ?_ ?_') == 64
assert source.count('exact Fin.elim0 j') == 1
assert [sid for _, _, sid in cases] == owned
for j, (idx, ns, sid) in enumerate(cases):
    assert idx == 577 + j == bindings[sid]['index']
    assert ns == bindings[sid]['namespace']
assert '⟨577 + j.val, Nat.lt_trans (Nat.add_lt_add_left j.isLt 577) (by decide)⟩' in source
assert 577 + 64 == 641 < 11649

occurrences = sum(len(bindings[sid]['hints']) for sid in owned)
distinct = {h for sid in owned for h in bindings[sid]['hints']}
assert occurrences == 4636 and len(distinct) == 698
assert all(0 < h <= 19462 for h in distinct)
assert all(0 <= h - 1 < 19462 for h in distinct)

apis = {n: record(BASE / (n + '.lean')) for n in ['SavedTraceAccess', 'SavedTraceAssembly', 'RupComposition']}
assembly = (BASE / 'SavedTraceAssembly.lean').read_text()
composition = (BASE / 'RupComposition.lean').read_text()
assert 'def savedHintIndices (j : Fin 11649) : List Nat :=\n  (learnedHints j).toList.map (fun id => id - 1)' in assembly
assert 'theorem savedClause_initial_entailed (i : Fin 19462) :\n    EntailsClause compactCore (savedClause i.val)' in assembly
assert 'theorem entails_of_local_unsat {base hints : CNF α} {c : CNF.Clause α}\n    (hh : ∀ d ∈ hints, EntailsClause base d)\n    (h : CNF.Unsat (hints ++ negUnits c)) :\n    EntailsClause base c' in composition

block_path = WORK / 'drafts/SavedRup20040_20103OriginalBlock64.lean.txt'
block = block_path.read_text()
assert re.search(r'theorem original_local_unsat_all :\s*∀ j : Fin 64,', block)
assert '(⟨577 + j.val, block_index_lt j⟩ : Fin 11649)' in block
assert 'CNF.Unsat ((savedHintIndices' in block
assert 'negUnits (learnedClause' in block

assert 'theorem original_hints_initial (j : Fin 64) :\n    ∀ k ∈ savedHintIndices (originalIndex j), k < 19462 := by' in source
assert 'exact of_decide_eq_true (List.all_eq_true.mp (hints_initial_checked j) k hk)' in source
assert 'theorem original_core_entails_all (j : Fin 64) :\n    EntailsClause compactCore (learnedClause (originalIndex j)) := by' in source
assert 'obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc' in source
assert 'exact savedClause_initial_entailed ⟨k, original_hints_initial j k hk⟩' in source
assert 'exact SavedRup20040_20103OriginalBlock64.original_local_unsat_all j' in source
assert source.count('theorem ') == 3
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|#eval|^\s*(?:axiom|unsafe)\b', source, re.M)

result = {
    'schema': 'p196-serotine59-original-core64-independent-source-review-v1',
    'status': 'SOURCE_API_MAPPING_PASS_NATIVE_VERIFICATION_PENDING',
    'reviewed_at': datetime.now(timezone.utc).isoformat(),
    'source': source_record,
    'generator': record(WORK / 'programs/generate_original_core64.py'),
    'producer_metadata': record(WORK / 'provenance/original_core64_source.json'),
    'original_records': record(original_path),
    'exact_binding_sources': binding_sources,
    'pending_block_source': record(block_path), 'accepted_api_sources': apis,
    'saved_action_interval': [20040, 20103], 'learned_index_interval': [577, 640],
    'reference_count': len(cases), 'hint_occurrences': occurrences, 'distinct_original_hint_ids': len(distinct),
    'raw_hint_id_min': min(distinct), 'raw_hint_id_max': max(distinct),
    'checked': {
        'all64_references_match_their_current_exact_action_declarations': True,
        'all_actual_hint_lists_and_learned_clauses_match_pinned_original_records': True,
        'all4636_hint_occurrences_belong_to_initial19462_clause_core': True,
        'raw_hint_subtraction_once_in_existing_savedHintIndices': True,
        'nested_Fin_cases_enumerates_exact577_plus_j': True,
        'private_Bool_fact_is_converted_to_public_membership_bound': True,
        'mapped_hint_entailment_uses_existing_original_core_theorem': True,
        'local_UNSAT_reuses_same_full_original_formula_from_pending_Block64': True,
        'different_bound_proof_terms_are_proof_irrelevant': True,
        'public_endpoints_have_only_j_as_argument_and_no_added_mathematical_hypotheses': True,
        'no_second_generic_sequence_theorem_or_full11649_claim': True,
        'no_prohibited_constructs_in_reviewed_source': True,
    },
    'semantic_assessment': 'The initial-only hint property permits direct compactCore entailment for each owned learned clause by the established entails_of_local_unsat lemma. This is stronger than treating these clauses merely as consequences of a learned-prefix base, but remains confined to these64 actions.',
    'native_limitations': [
        'Source and API review does not establish compilation, official replay or imported axiom-audit acceptance.',
        'OriginalBindings37, OriginalBindingsRemaining27 and OriginalBlock64 remain pending source dependencies in this review.',
        'The64 finite case reductions and kernel decide goals still require the actual native gate; no definite syntax/type issue was identified by inspection.'
    ],
    'native_runs': 0, 'solver_runs': 0, 'new_census': False,
    'reviewer': '/root/bindings_closure',
}
save_path = PROV / 'original_core64_source_review.json'
save_path.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'review': record(save_path),
                  'references': len(cases), 'hint_occurrences': occurrences, 'distinct_hint_ids': len(distinct)}, indent=2))
