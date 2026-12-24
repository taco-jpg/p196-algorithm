"""Emit a kernel proof from the saved hint order; no SAT search."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / 'data' / 'saved_samples.json'
data = json.loads(SOURCE.read_text())
step = next(s for s in data['samples'] if s['saved_id'] == 30101)
records = step['unique_hint_clauses']
by_id = {r['id']: r['clause'] for r in records}
assert len(by_id) == len(records) == 595
assert len(step['saved_hints']) == 595
assert len(step['learned_clause']) == 14
hints = [by_id[i] for i in step['saved_hints']]
learned = step['learned_clause']
assert all(0 < i < 30101 for i in step['saved_hints'])

def clause(xs):
    return '[' + ', '.join(f'({abs(x)-1}, {str(x>0).lower()})' for x in xs) + ']'

lines = [
    'import P196.FoldedDFAMonitor.Native22Refutation.RupComposition',
    '',
    '/-! Exact local consequence for saved action30101. The proof follows the',
    'saved595 hints, preserves numeric variables and literal signs, and uses',
    'ordinary propositions with unchanged Std CNF semantics. No new RUP checker. -/',
    'namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep30101Direct',
    'open Std.Sat',
    'open Agent104.DFASafety.Native22Refutation.RupComposition',
    'set_option autoImplicit false',
    'set_option Elab.async false',
    'set_option maxRecDepth 100000',
    'set_option maxHeartbeats 4000000',
    '',
]
for i, c in enumerate(hints):
    lines += [f'def hint{i:03d} : CNF.Clause Nat := {clause(c)}']
lines += [
    '',
    'def savedHints : CNF Nat :=',
    '  [' + ', '.join(f'hint{i:03d}' for i in range(len(hints))) + ']',
    f'def savedLearned : CNF.Clause Nat := {clause(learned)}',
    'def localFormula : CNF Nat := savedHints ++ negUnits savedLearned',
    '',
    'private theorem clause_at (a : Nat → Bool) (f : CNF Nat)',
    '    (h : CNF.Sat a f) (i : Nat) (c : CNF.Clause Nat)',
    '    (he : f[i]? = some c) : c.eval a = true :=',
    '  List.all_eq_true.mp h c (List.mem_of_getElem? he)',
    '',
    'theorem saved_local_unsat : CNF.Unsat localFormula := by',
    '  intro a',
    '  cases he : CNF.eval a localFormula with',
    '  | false => rfl',
    '  | true =>',
]
assignments = {}
trace = []
for j, lit in enumerate(learned):
    variable = abs(lit)
    value = lit < 0
    assert variable not in assignments
    assignments[variable] = (value, f'v{variable}')
    lines += [
        f'    have v{variable} : a {variable-1} = {str(value).lower()} := by',
        f'      have hc := clause_at a localFormula he {len(hints)+j} {clause([-lit])} rfl',
        '      simpa [CNF.Clause.eval] using hc',
    ]
conflict = False
for i, c in enumerate(hints):
    unassigned = [x for x in c if abs(x) not in assignments]
    satisfied = [x for x in c if abs(x) in assignments and assignments[abs(x)][0] == (x > 0)]
    assert not satisfied, (i, 'saved hint already satisfied')
    assert len(unassigned) <= 1, (i, 'saved hint not unit/conflicting', unassigned)
    used = list(dict.fromkeys(assignments[abs(x)][1] for x in c if abs(x) in assignments))
    simp = ', '.join(['CNF.Clause.eval', f'hint{i:03d}'] + used)
    if unassigned:
        lit = unassigned[0]
        variable, value = abs(lit), lit > 0
        lines += [
            f'    have v{variable} : a {variable-1} = {str(value).lower()} := by',
            f'      have hc := clause_at a localFormula he {i} hint{i:03d} rfl',
            f'      simpa [{simp}] using hc',
        ]
        assignments[variable] = (value, f'v{variable}')
        trace.append({'index':i,'hint_id':step['saved_hints'][i],'unit':lit})
    else:
        assert i == len(hints)-1, 'unexpected early conflict'
        lines += [
            f'    have hc := clause_at a localFormula he {i} hint{i:03d} rfl',
            f'    simp [{simp}] at hc',
        ]
        trace.append({'index':i,'hint_id':step['saved_hints'][i],'conflict':True})
        conflict = True
assert conflict
lines += [
    '',
    'theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=',
    '  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat',
    '',
    '#print axioms saved_local_unsat',
    '#print axioms saved_clause_entailment',
    'end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep30101Direct',
    '',
]
target = ROOT/'lean'/'P196'/'FoldedDFAMonitor'/'Native22Refutation'/'SavedRupDirect30101.lean'
target.parent.mkdir(parents=True,exist_ok=True)
target.write_text('\n'.join(lines))
report = {
    'status':'GENERATED_UNCOMPILED','saved_id':30101,
    'input_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    'source_sha256':hashlib.sha256(target.read_bytes()).hexdigest(),
    'source_bytes':target.stat().st_size,
    'source_path':str(target.relative_to(ROOT)),
    'hint_count':len(hints),'negated_learned_units':len(learned),
    'assigned_variables':len(assignments),'unit_steps':len(trace)-1,
    'trace':trace,
    'scope':'Fixed saved local implication. No entailment of hints from compactCore asserted.',
}
(ROOT/'data'/'generation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='trace'},indent=2))
