#!/usr/bin/env python3
"""Bind six frozen original records to an accepted donor; generate source only."""
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
BASE = ROOT / 'post_v13_defect_delta/saved20283_20288_binding'
NS = 'Agent104.DFASafety.Native22Refutation.'
MOD = 'P196.FoldedDFAMonitor.Native22Refutation.'
DIR = Path('lean/P196/FoldedDFAMonitor/Native22Refutation')
INTAKE_SHA = '114aa3687267744eab4f614a149627e48d2ba26d91a3fd6ea266a576625471ab'
LITERAL = ROOT / 'post_v13_defect_delta/saved20282_binding/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20282Literal.lean'
LITERAL_SHA = '33b6cc2e02d711734f496897712877430096e58838f920405f06ec53e9b4482a'
ORIGINAL = ROOT / 'post_v13_defect_delta/saved20281_binding/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20281Original.lean'
ORIGINAL_SHA = '033b0675e9d9e4ad307ccbdb52a9ea1fee4af7811f3cec23e02f51f23bc9f512'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def pinned(path, digest):
    b = path.read_bytes()
    assert sha(b) == digest, str(path)
    return b

def encoded(x):
    return (json.dumps(x, indent=2, ensure_ascii=False) + '\n').encode()

def binding(path, data):
    return {'path': str(path), 'bytes': len(data), 'sha256': sha(data)}

def clause(xs):
    return [(abs(x)-1, x > 0) for x in xs]

def local_formula(row):
    return [clause(xs) for xs in row['clauses']] + [clause([-x]) for x in row['learned']]

def lean_clause(c):
    return '[' + ', '.join(f'({v}, {str(b).lower()})' for v, b in c) + ']'

def lean_formula(cs):
    return '[' + ',\n   '.join(lean_clause(c) for c in cs) + ']'

def apply_edit(s, before, after, count, edits):
    assert s.count(before) == count, (before[:100], s.count(before), count)
    edits.append({'before': before, 'after': after, 'occurrences': count})
    return s.replace(before, after)

def inverse(s, edits):
    for e in reversed(edits):
        assert s.count(e['after']) == e['occurrences'], e['after'][:100]
        s = s.replace(e['after'], e['before'])
    return s

def main():
    intake_bytes = pinned(BASE / 'original_intake.json', INTAKE_SHA)
    intake = json.loads(intake_bytes)
    for desc in intake['inputs'].values():
        pinned(ROOT / desc['path'], desc['sha256'])
    rows = intake['actions']
    assert [r['action'] for r in rows] == list(range(20283, 20289))
    assert [r['index'] for r in rows] == list(range(820, 826))
    assert intake['new_census'] is False and intake['proof_calls'] == 0
    assert all(len(r['hints']) == len(r['clauses']) == 186 for r in rows)
    assert all(all(0 < h < 19463 for h in r['hints']) for r in rows)
    old_literal = pinned(LITERAL, LITERAL_SHA).decode()
    old_original = pinned(ORIGINAL, ORIGINAL_SHA).decode()
    old_formula = re.search(r'def literalFormula : CNF Nat :=\n  (.*?)\n\nprivate def donorRename', old_literal, re.S).group(1)
    donor = ast.literal_eval(old_formula.replace('true', 'True').replace('false', 'False'))
    assert len(donor) == 186
    formula = local_formula(rows[0])
    assert len(formula) == 188
    donor_map = {3836: 3837, 5019: 5020}
    renamed = [[(donor_map.get(v, v), b) for v, b in c] for c in donor]
    missing = [c for c in renamed if c not in formula]
    assert missing == [[(5020, False)]]
    assert rows[0]['hints'][1:3] == [5760, 9577]
    assert rows[0]['hints'][8] == 5759
    assert rows[0]['clauses'][1] == [-8059]
    assert rows[0]['clauses'][2] == [5385]
    assert rows[0]['clauses'][8] == [-5385, 8059, -5021]
    literal_edits = []
    s = old_literal
    s = apply_edit(s, 'import ' + MOD + 'SavedRup20279Literal', 'import ' + MOD + 'SavedRup20282Literal', 1, literal_edits)
    old_doc = re.search(r'/\-!.*?\-/', s, re.S).group(0)
    new_doc = '''/-! The exact original saved20283 local formula:186 ordered initial hints
and two negated learned literals. The accepted20282 theorem is reused
through one fixed variable map. The missing donor unit follows directly
from original clauses5759,5760,9577; all other donor clauses are retained.
No SAT/RUP checker or repeated accepted literal proof is used. -/'''
    s = apply_edit(s, old_doc, new_doc, 1, literal_edits)
    s = apply_edit(s, NS + 'SavedRup20282Literal', NS + 'SavedRup20283Literal', 2, literal_edits)
    s = apply_edit(s, old_formula, lean_formula(formula), 1, literal_edits)
    old_tail = s[s.index('private def donorRename'):s.index('#print axioms')]
    new_tail = '''private def donorRename (v : Nat) : Nat :=
  if v = 3836 then 3837 else if v = 5019 then 5020 else v

private def missingUnit : CNF.Clause Nat := [(5020, false)]

private theorem donor_coverage :
    ∀ c ∈ CNF.relabel donorRename SavedRup20282Literal.literalFormula,
      c ∈ literalFormula ∨ c = missingUnit := by
  decide +kernel

theorem literal_unsat : CNF.Unsat literalFormula := by
  intro a
  cases he : CNF.eval a literalFormula with
  | false => rfl
  | true =>
    have hh := List.all_eq_true.mp he
    have n8059 : a 8058 = false := by
      have h := hh [(8058, false)] (by decide +kernel)
      simpa [CNF.Clause.eval] using h
    have u5385 : a 5384 = true := by
      have h := hh [(5384, true)] (by decide +kernel)
      simpa [CNF.Clause.eval] using h
    have n5021 : a 5020 = false := by
      have h := hh [(5384, false), (8058, true), (5020, false)] (by decide +kernel)
      simpa [CNF.Clause.eval, u5385, n8059] using h
    have hd : CNF.eval a
        (CNF.relabel donorRename SavedRup20282Literal.literalFormula) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      rcases donor_coverage c hc with h | h
      · exact hh c h
      · rw [h]
        simp [missingUnit, CNF.Clause.eval, n5021]
    have hn := CNF.unsat_relabel donorRename
      SavedRup20282Literal.literal_unsat a
    rw [hn] at hd
    cases hd

'''
    s = apply_edit(s, old_tail, new_tail, 1, literal_edits)
    assert inverse(s, literal_edits) == old_literal
    literal_text = s
    original_edits = []
    individual = []
    action_bindings = []
    old_doc = re.search(r'/\-!.*?\-/', old_original, re.S).group(0)
    old_rename = re.search(r'private def donorRename.*?(?=\ndef savedIndex)', old_original, re.S).group(0)
    old_hints = re.search(r'savedHintIndices savedIndex = (\[.*?\]) := by', old_original, re.S).group(1)
    exports = ['formula_exact', 'local_unsat', 'hint_indices_exact', 'hint_indices_initial', 'compactCore_entails']
    endpoints = [NS + 'SavedRup20283Literal.literal_unsat']
    for row in rows:
        action = row['action']
        rename = {3837: abs(row['learned'][1])-1,
                  5020: row['clauses'][-1][-1]-1,
                  5384: row['clauses'][2][0]-1,
                  8058: abs(row['clauses'][1][0])-1}
        transformed = [[(rename.get(v, v), b) for v, b in c] for c in formula]
        assert transformed == local_formula(row), action
        assert row['records'][1] == f"{action} d {row['hints'][-1]} 0"
        edits = []
        t = apply_edit(old_original, 'SavedRup20279Literal', 'SavedRup20283Literal', 3, edits)
        t = apply_edit(t, NS + 'SavedRup20281Original', NS + f'SavedRup{action}Original', 2, edits)
        new_doc = f'''/-! Exact binding for original saved action{action}, learned index{row['index']}.
The accepted donor transport for20283 is reused by fixed variable labels.
All186 ordered hints are original compactCore clauses. -/'''
        t = apply_edit(t, old_doc, new_doc, 1, edits)
        cases = [(a, b) for a, b in rename.items() if a != b]
        expr = ' '.join(f'if v = {a} then {b} else' for a, b in cases) + (' ' if cases else '') + 'v'
        new_rename = 'private def donorRename (v : Nat) : Nat :=\n  ' + expr + '\n'
        t = apply_edit(t, old_rename, new_rename, 1, edits)
        t = apply_edit(t, '⟨818, by decide⟩', f"⟨{row['index']}, by decide⟩", 1, edits)
        new_hints = '[' + ', '.join(str(h-1) for h in row['hints']) + ']'
        t = apply_edit(t, old_hints, new_hints, 1, edits)
        assert inverse(t, edits) == old_original
        individual.append((f'original_sources/SavedRup{action}Original.lean', t.encode()))
        original_edits.append({'action': action, 'edits': edits, 'inverse': 'EXACT'})
        action_bindings.append({'action': action, 'learned_index': row['index'],
             'ordered_hint_count': len(row['hints']), 'local_clause_count': len(transformed),
             'rename_zero_based': [{'from': a, 'to': b} for a,b in rename.items()],
             'original_records': row['records'], 'formula_identity': 'EXACT_ORDERED_LIST'})
        endpoints.extend(NS + f'SavedRup{action}Original.' + e for e in exports)
    imports = 'import ' + MOD + 'SavedRup20283Literal\nimport ' + MOD + 'SavedLocalBindings\n\n'
    bodies = []
    for _, b in individual:
        t = b.decode()
        assert t.startswith(imports)
        bodies.append(t[len(imports):].strip() + '\n')
    grouped = imports + '\n'.join(bodies)
    assert len(endpoints) == 31
    assert literal_text.count('#print axioms ') == 1
    assert grouped.count('#print axioms ') == 30
    out = {}
    out[str(DIR / 'SavedRup20283Literal.lean')] = literal_text.encode()
    out[str(DIR / 'SavedRup20283_20288Original.lean')] = grouped.encode()
    out['history/SavedRup20282Literal.lean.txt'] = old_literal.encode()
    out['history/SavedRup20281Original.lean.txt'] = old_original.encode()
    out.update(individual)
    out['source_derivation.json'] = encoded({
        'schema': 'p196-saved20283_20288-exact-source-derivation-v1',
        'literal_parent': binding(str(LITERAL.relative_to(ROOT)), old_literal.encode()),
        'original_parent': binding(str(ORIGINAL.relative_to(ROOT)), old_original.encode()),
        'literal_edits': literal_edits, 'original_edits': original_edits,
        'inverse_recovery': 'EXACT', 'grouping': 'Two shared imports once, followed by six unchanged namespace bodies',
        'native_queries': 0, 'RUP_checks': 0, 'new_shape_census': False, 'proof_calls': 0})
    out['application_binding.json'] = encoded({
        'schema': 'p196-saved20283_20288-application-binding-v1',
        'original_intake': binding('original_intake.json', intake_bytes),
        'original_inputs': intake['inputs'], 'actions': action_bindings,
        'accepted_donor': {'module': MOD+'SavedRup20282Literal', 'source_sha256': LITERAL_SHA,
            'object_sha256': '82d86ab9bba55e44a92ae58b27b267d2263e76269ba3bcb95805713b0e6cdc4d',
            'object_bytes': 972568, 'official_receipt_sha256': '69dd66ea9d77dd4c1c5d2242c734e090908799ab2b8e37119412a5c3c0845e9e',
            'primary_receipt_sha256': '157bf216f9e6afb3f8e07f627d0bb6bd438323f69a2468ff191ab41f59ba371c',
            'accepted_result_commit': 'e73f55440d818fac54275b892fe8a405002344eb'},
        'donor_rename_zero_based': [{'from': a, 'to': b} for a,b in donor_map.items()],
        'literal_donor_clauses': 186, 'retained_donor_clauses': 185,
        'new_unit_consequence': {'zero_based': [(5020,False)], 'original_clause_ids': [5759,5760,9577]},
        'scope': 'Six exact original saved actions only; application-specific semantic donor transport.',
        'excluded_next_action': intake['excluded_next_action'], 'finite_equality_status': 'SOURCE_ONLY',
        'RUP_checks': 0, 'proof_calls': 0, 'accepted_proofs_repeated': 0})
    source_rows = [binding(p, b) | {'module': MOD + Path(p).stem} for p,b in out.items() if p.startswith('lean/')]
    out['source_manifest.json'] = encoded({
        'schema': 'p196-saved20283_20288-source-manifest-v1', 'status': 'UNCOMPILED',
        'modules': source_rows, 'endpoints': endpoints, 'module_count': 2, 'endpoint_count': 31,
        'actions': list(range(20283,20289)), 'learned_indices': list(range(820,826)),
        'ownership_comment_id': 8048099310, 'proof_calls': 0,
        'source_generator': binding('generate_sources.py', Path(__file__).read_bytes())})
    out['generation_receipt.json'] = encoded({
        'schema': 'p196-saved20283_20288-source-generation-v1', 'status': 'PASS_EXACT_SOURCE_DERIVATION_ONLY',
        'modules': 2, 'endpoints': 31, 'actions': list(range(20283,20289)),
        'files': [binding(p,b) for p,b in out.items()],
        'source_inverse': 'EXACT', 'ordered_formula_bindings': 6,
        'new_unit_consequence_proof': 'UNCOMPILED', 'Lean_calls': 0,
        'RUP_checks': 0, 'native_queries': 0, 'shape_census': 0, 'old_proof_replays': 0})
    for p,b in out.items():
        dest = BASE / p
        assert not dest.exists(), f'Existing output refused: {dest}'
    for p,b in out.items():
        dest = BASE / p
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open('xb') as f:
            f.write(b)
    print(json.dumps({'status':'PASS_EXACT_SOURCE_DERIVATION_ONLY','modules':source_rows,
                      'endpoints':31,'files_written':len(out),'proof_calls':0}))

if __name__ == '__main__':
    main()
