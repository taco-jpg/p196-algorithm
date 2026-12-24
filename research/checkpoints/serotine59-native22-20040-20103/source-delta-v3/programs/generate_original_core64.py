"""Write the owned64 original-core consumer, reusing established semantic lemmas."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'Agent104.DFASafety.Native22Refutation'
MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalCore64'
INPUT_PIN = '3ceb34d434bd123d8c960b04cfcf4135c7718106786a82908e27ffaf470ae8b2'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    raw = (ROOT / 'data/exact_saved_actions_20040_20103.json').read_bytes()
    assert digest(raw) == INPUT_PIN
    rows = {r['saved_id']: r for r in json.loads(raw)['records']}
    local37 = set(json.loads((ROOT / 'data/local37_manifest.json').read_text())['covered_actions'])
    owned = list(range(20040, 20104))
    assert all(0 < h <= 19462 for sid in owned for h in rows[sid]['saved_hints'])
    lines = [
        'import P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalBlock64',
        '',
        '/-! Direct original-core consequences for the owned saved actions20040..20103.',
        'Every hint is an original initial clause. Existing semantic composition',
        'and original initial-clause entailment are applied without a new sequence theorem. -/',
        f'namespace {PREFIX}.SavedRup20040_20103OriginalCore64',
        'open Std.Sat',
        f'open {PREFIX}',
        'open SavedTraceAccess SavedTraceAssembly RupComposition InitialClauseTransport',
        'set_option autoImplicit false',
        'set_option Elab.async false',
        'set_option maxRecDepth 1000000',
        'set_option maxHeartbeats 20000000',
        '',
        'def originalIndex (j : Fin 64) : Fin 11649 :=',
        '  ⟨577 + j.val, Nat.lt_trans (Nat.add_lt_add_left j.isLt 577) (by decide)⟩',
        '',
        'private theorem hints_initial_checked :',
        '    ∀ j : Fin 64, (savedHintIndices (originalIndex j)).all',
        '      (fun k => decide (k < 19462)) = true := by',
    ]
    for sid in owned:
        idx = sid - 19463
        assert rows[sid]['learned_index'] == idx
        binding = ('SavedRup20040_20103OriginalBindings37' if sid in local37
                   else 'SavedRup20040_20103OriginalBindingsRemaining27')
        lines += [
            '  refine Fin.cases ?_ ?_',
            '  · change (savedHintIndices',
            f'      (⟨{idx}, by decide⟩ : Fin 11649)).all (fun k => decide (k < 19462)) = true',
            f'    simp only [savedHintIndices, learnedHints, {binding}.action_{sid}_exact] <;>',
            '      decide +kernel',
        ]
    lines += [
        '  intro j',
        '  exact Fin.elim0 j',
        '',
        '/-- Every hint of these exact64 saved actions belongs to the original19462-clause core. -/',
        'theorem original_hints_initial (j : Fin 64) :',
        '    ∀ k ∈ savedHintIndices (originalIndex j), k < 19462 := by',
        '  intro k hk',
        '  exact of_decide_eq_true (List.all_eq_true.mp (hints_initial_checked j) k hk)',
        '',
        '/-- These original learned clauses follow from compactCore itself. -/',
        'theorem original_core_entails_all (j : Fin 64) :',
        '    EntailsClause compactCore (learnedClause (originalIndex j)) := by',
        '  refine entails_of_local_unsat',
        '    (hints := (savedHintIndices (originalIndex j)).map savedClause) ?_ ?_',
        '  · intro c hc',
        '    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc',
        '    exact savedClause_initial_entailed ⟨k, original_hints_initial j k hk⟩',
        '  · exact SavedRup20040_20103OriginalBlock64.original_local_unsat_all j',
        '',
        '#print axioms original_hints_initial',
        '#print axioms original_core_entails_all',
        f'end {PREFIX}.SavedRup20040_20103OriginalCore64',
        '',
    ]
    source = ('\n'.join(lines)).encode()
    out = ROOT / 'drafts/SavedRup20040_20103OriginalCore64.lean.txt'
    assert not out.exists()
    out.write_bytes(source)
    endpoints = [f'{PREFIX}.SavedRup20040_20103OriginalCore64.{n}'
                 for n in ['original_hints_initial', 'original_core_entails_all']]
    record = {
        'schema': 'p196-r59-original-core64-source-v1',
        'status': 'GENERATED_UNCOMPILED',
        'source': {'path': str(out.relative_to(ROOT)), 'bytes': len(source), 'sha256': digest(source)},
        'generator_sha256': digest(Path(__file__).read_bytes()),
        'original_records_sha256': INPUT_PIN,
        'saved_action_interval': [20040, 20103],
        'learned_indices': [577, 640],
        'hint_occurrences': sum(len(rows[s]['saved_hints']) for s in owned),
        'distinct_initial_clause_ids': len({h for s in owned for h in rows[s]['saved_hints']}),
        'endpoints': endpoints,
        'existing_lemmas_reused': ['RupComposition.entails_of_local_unsat',
                                  'SavedTraceAssembly.savedClause_initial_entailed'],
        'pending_source_dependency': 'SavedRup20040_20103OriginalBlock64',
        'native_runs': 0,
        'scope': 'Range-restricted original-core entailments; no full11649 refutation or P196 verdict.',
    }
    (ROOT / 'provenance/original_core64_source.json').write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(record))


if __name__ == '__main__':
    main()
