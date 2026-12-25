#!/usr/bin/env python3
"""Transcribe saved20282 and its fixed accepted-donor transport; no proof search."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
NS = 'Agent104.DFASafety.Native22Refutation'
MOD = 'P196.FoldedDFAMonitor.Native22Refutation'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def clause(values):
    return '[' + ', '.join(f'({abs(v)-1}, {str(v>0).lower()})' for v in values) + ']'


def main():
    raw = (OUT/'original_intake.json').read_bytes()
    data = json.loads(raw)
    need(data['saved_action_id'] == 20282 and data['learned_index'] == 819, 'Exact action')
    originals = {}
    for name, row in data['inputs'].items():
        b = (ROOT/row['path']).read_bytes()
        need(sha(b) == row['sha256'], 'Original input pin: '+name)
        originals[name] = b.decode('ascii')
    records = [s for s in originals['lrat'].splitlines() if s.startswith('20282 ')]
    need(records == data['records'] and len(records) == 2 and
         records[1] == '20282 d 18212 0', 'Original addition and separate deletion')
    values = list(map(int, records[0].split()))
    stop = values.index(0)
    learned, hints = values[1:stop], values[stop+1:-1]
    need(learned == [-5773, -3837, 5020] and hints == data['hint_ids'] and
         len(hints) == len(set(hints)) == 183 and
         all(1 <= h <= 19462 for h in hints), 'Exact original clause and ordered hints')
    need('20282,20282' in originals['projection'].splitlines(), 'Existing projection row')
    core = [s for s in originals['core'].splitlines() if s and s[0] not in 'cp']
    need(len(core) == 19462, 'Original core count')
    clauses = {}
    for h in hints:
        need(core[h-1] == data['initial_clauses'][str(h)], 'Original initial clause '+str(h))
        words = list(map(int, core[h-1].split()))
        need(words[-1] == 0, 'Original clause terminator')
        clauses[h] = words[:-1]
    formula = [clauses[h] for h in hints] + [[-v] for v in learned]

    donor_root = ROOT/'post_v13_defect_delta/saved20279_binding'
    donor_source = donor_root/'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20279Literal.lean'
    need(sha(donor_source.read_bytes()) ==
         '600749ab0c285e19bffe7a3d1528c881d2199301f9734102a9ca77088ea0ffd6',
         'Exact accepted donor source')
    donor_data = json.loads((donor_root/'original_intake.json').read_bytes())
    donor_records = [s for s in originals['lrat'].splitlines() if s.startswith('20279 ')]
    need(donor_records == donor_data['records'], 'Exact accepted donor original records')
    donor_formula = []
    for h in donor_data['hint_ids']:
        need(core[h-1] == donor_data['initial_clauses'][str(h)], 'Exact donor clause')
        donor_formula.append(list(map(int, core[h-1].split()))[:-1])
    donor_formula += [[3771], [-5020]]
    # This fixed application-specific map collapses only the two old labels
    # 5284/5339 to5773, and sends3771 to3837. It does not search for a map.
    rename = {3771: 3837, 5284: 5773, 5339: 5773}
    tautology = [-5327, -5773, 5773]
    correspondence = []
    for index, c in enumerate(donor_formula):
        mapped = [(1 if v > 0 else -1)*rename.get(abs(v), abs(v)) for v in c]
        if mapped in formula:
            correspondence.append({'donor_index': index, 'kind': 'exact_original_clause',
                                   'target_index': formula.index(mapped), 'mapped_clause': mapped})
        else:
            need(mapped == tautology, 'Every mapped donor clause has an explicit target')
            correspondence.append({'donor_index': index, 'kind': 'explicit_tautology',
                                   'mapped_clause': mapped})
    need(len(formula) == 186 and len(donor_formula) == 187 and
         sum(r['kind'] == 'explicit_tautology' for r in correspondence) == 1,
         'Exact finite transport scope')

    literal = '\n'.join([
        f'import {MOD}.SavedRup20279Literal', '',
        '/-! The exact original saved20282 local formula:183 ordered initial hints',
        'and three negated learned literals. The accepted20279 theorem is reused',
        'through one fixed variable map and one explicitly tautological clause.',
        'No SAT/RUP checker or fresh literal refutation is used. -/',
        f'namespace {NS}.SavedRup20282Literal', 'open Std.Sat',
        'set_option autoImplicit false', 'set_option Elab.async false',
        'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
        'def literalFormula : CNF Nat :=',
        '  [' + ',\n   '.join(clause(c) for c in formula) + ']', '',
        'private def donorRename (v : Nat) : Nat :=',
        '  if v = 3770 then 3836 else if v = 5283 then 5772',
        '  else if v = 5338 then 5772 else v', '',
        'private def extraClause : CNF.Clause Nat :=',
        '  [(5326, false), (5772, false), (5772, true)]', '',
        'private theorem donor_coverage :',
        '    ∀ c ∈ CNF.relabel donorRename SavedRup20279Literal.literalFormula,',
        '      c ∈ literalFormula ∨ c = extraClause := by',
        '  decide +kernel', '',
        'private theorem extraClause_eval (a : Nat → Bool) :',
        '    CNF.Clause.eval a extraClause = true := by',
        '  cases h : a 5772 <;> simp [extraClause, CNF.Clause.eval, h]', '',
        'theorem literal_unsat : CNF.Unsat literalFormula := by',
        '  intro a', '  cases he : CNF.eval a literalFormula with',
        '  | false => rfl', '  | true =>',
        '    have hh := List.all_eq_true.mp he',
        '    have hd : CNF.eval a',
        '        (CNF.relabel donorRename SavedRup20279Literal.literalFormula) = true := by',
        '      apply List.all_eq_true.mpr', '      intro c hc',
        '      rcases donor_coverage c hc with h | h',
        '      · exact hh c h', '      · rw [h]', '        exact extraClause_eval a',
        '    have hn := CNF.unsat_relabel donorRename',
        '      SavedRup20279Literal.literal_unsat a',
        '    rw [hn] at hd', '    cases hd', '',
        '#print axioms literal_unsat', f'end {NS}.SavedRup20282Literal', '',
    ])

    original_path = donor_root/'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20279Original.lean'
    original_before = original_path.read_text()
    prior_readback = json.loads((donor_root/'result_artifact/readback.json').read_bytes())
    prior_original = next(row for row in prior_readback['modules']
                          if row['module'] == MOD+'.SavedRup20279Original')
    need(sha(original_before.encode()) == prior_original['source_sha256'],
         'Exact accepted original-binding source')
    old_indices = '[' + ', '.join(str(h-1) for h in donor_data['hint_ids']) + ']'
    new_indices = '[' + ', '.join(str(h-1) for h in hints) + ']'
    edits = [('20279', '20282'), ('learned index816', 'learned index819'),
             ('All185', 'All183'), ('⟨816, by decide⟩', '⟨819, by decide⟩'),
             (old_indices, new_indices)]
    original, recorded = original_before, []
    for before, after in edits:
        count = original.count(before)
        need(count > 0 and after not in original, 'Unique original-binding edit')
        original = original.replace(before, after)
        recorded.append({'before': before, 'after': after, 'occurrences': count})
    inverse = original
    for e in reversed(recorded):
        need(inverse.count(e['after']) == e['occurrences'], 'Original-binding inverse count')
        inverse = inverse.replace(e['after'], e['before'])
    need(inverse == original_before, 'Exact accepted original-binding inverse')
    target = OUT/'lean/P196/FoldedDFAMonitor/Native22Refutation'
    target.mkdir(parents=True, exist_ok=True)
    sources = []
    for name, text, endpoints in [
        ('SavedRup20282Literal', literal, ['literal_unsat']),
        ('SavedRup20282Original', original,
         ['formula_exact', 'local_unsat', 'hint_indices_exact',
          'hint_indices_initial', 'compactCore_entails']),
    ]:
        p = target/(name+'.lean')
        with p.open('x') as stream:
            stream.write(text)
        sources.append({'module': MOD+'.'+name, 'path': str(p.relative_to(OUT)),
                        'bytes': len(text.encode()), 'sha256': sha(text.encode()),
                        'endpoints': [NS+'.'+name+'.'+e for e in endpoints]})
    transfer = {'schema': 'p196-saved20282-fixed-donor-correspondence-v1',
                'status': 'SOURCE_CORRESPONDENCE_ONLY_PENDING_LEAN',
                'dimacs_rename': rename, 'extra_tautology': tautology,
                'donor_clause_count': 187, 'target_clause_count': 186,
                'correspondence': correspondence,
                'original_binding_edits': recorded,
                'original_binding_inverse': 'EXACT',
                'accepted_donor_source_sha256': sha(donor_source.read_bytes()),
                'original_binding_prior_sha256': sha(original_before.encode()),
                'proof_calls': 0, 'solver_calls': 0, 'new_census': False}
    (OUT/'donor_correspondence.json').write_text(json.dumps(transfer, indent=2, sort_keys=True)+'\n')
    manifest = {'schema': 'p196-saved20282-application-specific-source-v1',
                'status': 'SOURCE_ONLY_UNCOMPILED', 'action': 20282, 'learned_index': 819,
                'modules': sources, 'module_count': 2, 'endpoint_count': 6,
                'ordered_hints': hints, 'separate_deletion': records[1],
                'original_intake_sha256': sha(raw),
                'generator_sha256': sha(Path(__file__).read_bytes()),
                'donor_correspondence_sha256': sha((OUT/'donor_correspondence.json').read_bytes()),
                'accepted_literal_reused': True, 'new_literal_refutations': 0,
                'proof_executions': 0, 'solver_calls': 0, 'rup_checker_calls': 0,
                'new_census': False, 'accepted_proof_replays': 0,
                'scope': 'Exact original saved20282 local formula and compactCore consequence; full refutation remains unproved.'}
    (OUT/'source_manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'status': manifest['status'], 'sources': sources,
                      'original_hints': len(hints), 'extra_tautology_count': 1}))


if __name__ == '__main__':
    main()
