#!/usr/bin/env python3
"""Transcribe only saved20281 via the accepted20279 literal theorem.
No SAT/RUP, trajectory, shape census, or proof execution.
"""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
INPUT = HERE.parent / 'saved20168_binding/inputs'
DONOR = HERE.parent / 'saved20279_binding'
NS = 'Agent104.DFASafety.Native22Refutation'
MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20281Original'
PINS = {
 'core': ('rebased_core.cnf', '39e12842170f5c347992a5159eb34a86fb179af99d4116d331a51ac3b61b8529'),
 'lrat': ('rebased_core.lrat', '9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1'),
 'projection': ('saved_shape_representatives.csv', '84e14cf4d181e4ae55d773d689b470546e31d0714177b2a07752d84cd4fd5422')}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def pin(path):
    raw = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(raw), 'sha256': sha(raw)}

def write_json(path, value):
    with path.open('x') as handle:
        handle.write(json.dumps(value, indent=2, sort_keys=True) + '\n')

def main():
    need(not (HERE / 'source_manifest.json').exists(), 'Preserve existing freeze')
    inputs, input_rows = {}, {}
    for name, (filename, expected) in PINS.items():
        path = INPUT / filename
        raw = path.read_bytes()
        need(sha(raw) == expected, 'Original input pin: ' + name)
        inputs[name], input_rows[name] = raw.decode('ascii'), pin(path)
    core = [line for line in inputs['core'].splitlines() if line and line[0] not in 'cp']
    need(len(core) == 19462, 'Core size')
    projection = [line for line in inputs['projection'].splitlines() if line.startswith('20281,')]
    need(projection == ['20281,20279'], 'Existing projection row')
    parsed = {}
    for action, expected, closing in [(20279, [-3771, 5020], 18208), (20281, [-3792, 5041], 18211)]:
        records = [line for line in inputs['lrat'].splitlines() if line.startswith(str(action) + ' ')]
        need(len(records) == 2 and records[1] == f'{action} d {closing} 0', 'Separate deletion')
        words = list(map(int, records[0].split()))
        zero = words.index(0)
        clause, hints = words[1:zero], words[zero + 1:-1]
        need(words[0] == action and words[-1] == 0 and clause == expected, 'Original framing/clause')
        need(len(hints) == 185 and len(set(hints)) == 185 and hints[-1] == closing, 'Original hints')
        need(all(1 <= i <= 19462 for i in hints), 'Every hint initial')
        clauses = {}
        for i in hints:
            vals = list(map(int, core[i - 1].split()))
            need(vals and vals[-1] == 0 and 0 not in vals[:-1], 'Initial framing')
            clauses[i] = vals[:-1]
        parsed[action] = {'records': records, 'clause': clause, 'hint_ids': hints,
            'clauses': clauses, 'formula': [clauses[i] for i in hints] + [[-v] for v in clause]}
    old, new = parsed[20279], parsed[20281]
    need(old['hint_ids'][:-1] == new['hint_ids'][:-1], 'Same first184 hints')
    substitutions = {3771: 3792, 5020: 5041}
    def rename(lit):
        return (1 if lit > 0 else -1) * substitutions.get(abs(lit), abs(lit))
    need([[rename(v) for v in c] for c in old['formula']] == new['formula'], 'Exact ordered relabeling')
    occurrences = {v: sum(abs(x) == v for c in old['formula'] for x in c) for v in substitutions}
    need(occurrences == {3771: 2, 5020: 2}, 'Exact donor occurrences')
    old_source = DONOR / 'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20279Original.lean'
    old_raw = old_source.read_bytes()
    need(sha(old_raw) == '31427977a06ea72acdef03b6f261abddb120d036f833fc97f2ee08c9181d4800', 'Accepted source')
    literal = DONOR / 'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20279Literal.lean'
    need(sha(literal.read_bytes()) == '600749ab0c285e19bffe7a3d1528c881d2199301f9734102a9ca77088ea0ffd6', 'Literal source')
    edits = [
      ('/-! Exact binding for original saved action20279, learned index816.\nAll185 ordered hints are original compactCore clauses. -/',
       '/-! Exact binding for original saved action20281, learned index818.\nThe accepted20279 literal formula is reused by two fixed variable labels.\nAll185 ordered hints are original compactCore clauses. -/'),
      (f'namespace {NS}.SavedRup20279Original', f'namespace {NS}.SavedRup20281Original'),
      ('def savedIndex : Fin 11649 := ⟨816, by decide⟩',
       'private def donorRename (v : Nat) : Nat :=\n  if v = 3770 then 3791 else if v = 5019 then 5040 else v\n\ndef savedIndex : Fin 11649 := ⟨818, by decide⟩'),
      ('      SavedRup20279Literal.literalFormula := by', '      CNF.relabel donorRename SavedRup20279Literal.literalFormula := by'),
      ('  exact SavedRup20279Literal.literal_unsat', '  exact CNF.unsat_relabel donorRename SavedRup20279Literal.literal_unsat'),
      ('15814, 15815, 18207] := by', '15814, 15815, 18210] := by'),
      (f'end {NS}.SavedRup20279Original', f'end {NS}.SavedRup20281Original')]
    text, changes = old_raw.decode(), []
    for before, after in edits:
        need(text.count(before) == 1, 'Unique source edit')
        text = text.replace(before, after)
        changes.append({'before': before, 'after': after, 'occurrences': 1})
    inverse = text
    for row in reversed(changes):
        need(inverse.count(row['after']) == 1, 'Unique inverse edit')
        inverse = inverse.replace(row['after'], row['before'])
    need(inverse.encode() == old_raw, 'Exact accepted predecessor inverse')
    hint_text = '[' + ', '.join(str(i - 1) for i in new['hint_ids']) + ']'
    need('savedHintIndices savedIndex = ' + hint_text + ' := by' in text, 'Complete source hint order')
    path = HERE / 'lean' / Path(*MODULE.split('.')).with_suffix('.lean')
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x') as handle:
        handle.write(text)
    endpoints = ['formula_exact', 'local_unsat', 'hint_indices_exact', 'hint_indices_initial', 'compactCore_entails']
    need([s.removeprefix('#print axioms ') for s in text.splitlines() if s.startswith('#print axioms ')] == endpoints, 'Five audits')
    accepted = DONOR / 'result_artifact/publication'
    donor_pins = {name: pin(accepted / name) for name in [
        'primary_receipt.json', 'readback.json', 'SavedRup20279Literal/source.lean',
        'SavedRup20279Literal/module.olean', 'SavedRup20279Literal/official/receipt.json']}
    write_json(HERE / 'original_intake.json', {
        'schema': 'p196-saved20281-original-relabel-intake-v1',
        'saved_action_id': 20281, 'learned_index': 818,
        'inputs': input_rows, 'projection_row': projection[0],
        'records': new['records'], 'learned_clause': new['clause'], 'hint_ids': new['hint_ids'],
        'initial_clauses': {str(i): core[i - 1] for i in new['hint_ids']},
        'donor_records': old['records'],
        'donor_initial_clauses': {str(i): core[i - 1] for i in old['hint_ids']},
        'literal_substitutions_1_based': [{'before': k, 'after': v,
            'donor_occurrences': occurrences[k]} for k, v in substitutions.items()],
        'all_other_variables_identity': True, 'polarity_changes': False,
        'ordered_formula_identity': 'EXACT', 'formula_clauses': 187,
        'donor': {'accepted_commit': '2c46a9636c3cb005cbcd039252082c3298d529a2',
            'run_id': 51698913118, 'artifact_id': 17814016772,
            'library_file_id': 'libfile_f3350fad13b08191b5099e5eab7f741a',
            'theorem': NS + '.SavedRup20279Literal.literal_unsat',
            'type': 'Std.Sat.CNF.Unsat SavedRup20279Literal.literalFormula',
            'files': donor_pins},
        'new_shape_census': False, 'new_RUP_check': False, 'new_solver_query': False,
        'old_proof_replays': 0, 'target_proof_status': 'UNCOMPILED_SOURCE_ONLY'})
    write_json(HERE / 'source_derivation.json', {
        'schema': 'p196-saved20281-exact-source-delta-v1',
        'predecessor': pin(old_source), 'target': pin(path), 'changes': changes,
        'inverse_recovery': 'EXACT', 'old_statements_reproved': False,
        'standard_transfer': 'Std.Sat.CNF.unsat_relabel',
        'new_source_modules': 1, 'endpoints': 5, 'proof_execution': False})
    write_json(HERE / 'source_manifest.json', {
        'schema': 'p196-saved20281-one-module-source-v1',
        'status': 'UNCOMPILED_SOURCE_ONLY', 'action': 20281, 'learned_index': 818,
        'modules': [{'module': MODULE, 'path': str(path.relative_to(HERE)),
                     'bytes': len(text.encode()), 'sha256': sha(text.encode()),
                     'endpoints': [NS + '.SavedRup20281Original.' + n for n in endpoints]}],
        'endpoint_count': 5, 'formula_clauses': 187, 'original_hints': 185,
        'accepted_literal_reused': True, 'old_proof_replays': 0,
        'new_RUP_check': False, 'new_shape_census': False, 'new_solver_query': False,
        'full_saved_refutation': 'UNPROVED', 'p196_status': 'UNRESOLVED',
        'files': [pin(p) for p in [Path(__file__), HERE / 'original_intake.json',
                    HERE / 'source_derivation.json', HERE / 'ownership_intake.json',
                    HERE / 'current_claim.md', HERE / 'ownership_snapshot.json.gz',
                    HERE / 'generator_derivation.json',
                    HERE / 'history/prepare_saved20280.py.txt', path]]})
    print(json.dumps({'source': pin(path), 'manifest': pin(HERE / 'source_manifest.json'),
                      'scope': '1 module / 5 endpoints; UNCOMPILED'}))

if __name__ == '__main__':
    main()
