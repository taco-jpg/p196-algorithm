#!/usr/bin/env python3
"""Emit ordinary Lean proofs for exact saved RUP actions19528..19591.

Adapted from researcher14's generate_direct.py at3e3757be5e37c68f3c5969d482793356edcdb380,
blob e194eb6ee53e5879e47ba64eb1b6b689fe43fc7f. No solver or Lean is invoked.
"""
from pathlib import Path
import argparse
import hashlib
import json

ROOT = Path(__file__).resolve().parent
FIRST, LAST = 19528, 19591
PREFIX = 'Agent104.DFASafety.Native22Refutation.RupComposition'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def require(ok, message):
    if not ok:
        raise ValueError(message)

def check_clause(c, label):
    require(isinstance(c, list), label + ': expected list')
    require(all(type(x) is int and x != 0 for x in c), label + ': invalid literal')
    require(len({abs(x) for x in c}) == len(c), label + ': repeated variable')
    return c

def clause(xs):
    return '[' + ', '.join(f'({abs(x)-1}, {str(x>0).lower()})' for x in xs) + ']'

def emit(step, input_hash):
    sid = step['saved_id']
    require(type(sid) is int and FIRST <= sid <= LAST, 'action outside owned interval')
    records = step['unique_hint_clauses']
    by_id = {}
    for r in records:
        hid = r['id']
        require(type(hid) is int and 0 < hid < sid, f'{sid}: nonprior hint')
        require(hid not in by_id, f'{sid}: duplicate hint table entry')
        by_id[hid] = check_clause(r['clause'], f'{sid}/{hid}')
    ids = step['saved_hints']
    require(ids and set(ids) == set(by_id), f'{sid}: mismatched hint order/table')
    hints = [by_id[i] for i in ids]
    learned = check_clause(step['learned_clause'], f'{sid}/learned')
    ns = f'{PREFIX}.SavedStep{sid}Direct'
    module = f'P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect{sid}'
    lines = [
        'import P196.FoldedDFAMonitor.Native22Refutation.RupComposition', '',
        f'/-! Exact local consequence for saved action{sid}. All{len(hints)} hints',
        'retain original compact variables, signs and order. Global entailment',
        'of the hints remains a separate premise. No new RUP checker. -/',
        f'namespace {ns}', 'open Std.Sat', f'open {PREFIX}',
        'set_option autoImplicit false', 'set_option Elab.async false',
        'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '',
        f'def savedLearnedId : Nat := {sid}',
        'def savedHintIds : List Nat := [' + ', '.join(map(str, ids)) + ']', '',
    ]
    for i, c in enumerate(hints):
        lines.append(f'def hint{i:03d} : CNF.Clause Nat := {clause(c)}')
    lines += [
        '', 'def savedHints : CNF Nat :=',
        '  [' + ', '.join(f'hint{i:03d}' for i in range(len(hints))) + ']',
        f'def savedLearned : CNF.Clause Nat := {clause(learned)}',
        'def localFormula : CNF Nat := savedHints ++ negUnits savedLearned', '',
        'private theorem clause_at (a : Nat → Bool) (f : CNF Nat)',
        '    (h : CNF.Sat a f) (i : Nat) (c : CNF.Clause Nat)',
        '    (he : f[i]? = some c) : c.eval a = true :=',
        '  List.all_eq_true.mp h c (List.mem_of_getElem? he)', '',
        'theorem saved_local_unsat : CNF.Unsat localFormula := by',
        '  intro a', '  cases he : CNF.eval a localFormula with',
        '  | false => rfl', '  | true =>',
    ]
    assignments, trace = {}, []
    for j, lit in enumerate(learned):
        variable, value = abs(lit), lit < 0
        require(variable not in assignments, f'{sid}: repeated negated variable')
        assignments[variable] = (value, f'v{variable}')
        lines += [
            f'    have v{variable} : a {variable-1} = {str(value).lower()} := by',
            f'      have hc := clause_at a localFormula he {len(hints)+j} {clause([-lit])} rfl',
            '      simpa [CNF.Clause.eval] using hc',
        ]
    for i, c in enumerate(hints):
        unassigned = [x for x in c if abs(x) not in assignments]
        satisfied = [x for x in c if abs(x) in assignments and assignments[abs(x)][0] == (x > 0)]
        require(not satisfied, f'{sid}/hint{i}: already satisfied')
        require(len(unassigned) <= 1, f'{sid}/hint{i}: not unit/conflicting')
        used = list(dict.fromkeys(assignments[abs(x)][1] for x in c if abs(x) in assignments))
        simp = ', '.join(['CNF.Clause.eval', f'hint{i:03d}'] + used)
        if unassigned:
            require(i < len(hints)-1, f'{sid}: missing final conflict')
            lit = unassigned[0]
            variable, value = abs(lit), lit > 0
            lines += [
                f'    have v{variable} : a {variable-1} = {str(value).lower()} := by',
                f'      have hc := clause_at a localFormula he {i} hint{i:03d} rfl',
                f'      simpa [{simp}] using hc',
            ]
            assignments[variable] = (value, f'v{variable}')
            trace.append({'index':i, 'hint_id':ids[i], 'unit':lit})
        else:
            require(i == len(hints)-1, f'{sid}: unexpected early conflict')
            lines += [
                f'    have hc := clause_at a localFormula he {i} hint{i:03d} rfl',
                f'    simp [{simp}] at hc',
            ]
            trace.append({'index':i, 'hint_id':ids[i], 'conflict':True})
    require(trace and trace[-1].get('conflict') is True, f'{sid}: no conflict')
    lines += [
        '', 'theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=',
        '  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat', '',
        '#print axioms saved_local_unsat', '#print axioms saved_clause_entailment',
        f'end {ns}', '',
    ]
    raw = '\n'.join(lines).encode()
    record = {
        'status':'GENERATED_UNCOMPILED', 'saved_id':sid,
        'sequence_clause_index':sid-1, 'saved_hint_ids':ids,
        'input_sha256':input_hash, 'source_sha256':sha(raw), 'source_bytes':len(raw),
        'source_path':'lean/' + module.replace('.', '/') + '.lean', 'module':module,
        'endpoints':[ns+'.saved_local_unsat', ns+'.saved_clause_entailment'],
        'hint_count':len(hints), 'negated_learned_units':len(learned),
        'assigned_variables':len(assignments), 'unit_steps':len(trace)-1, 'trace':trace,
        'scope':'Fixed saved local implication. No entailment of hints from compactCore asserted.',
    }
    return raw, record

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input', type=Path, default=ROOT/'data'/'saved_samples.json')
    p.add_argument('--input-sha256', required=True)
    args = p.parse_args()
    raw = args.input.read_bytes()
    require(sha(raw) == args.input_sha256, 'saved input pin mismatch')
    data = json.loads(raw)
    require([s['saved_id'] for s in data['samples']] == list(range(FIRST, LAST+1)),
            'exact ordered64-action interval required')
    generated = [emit(s, sha(raw)) for s in data['samples']]
    for source, rec in generated:
        target = ROOT/rec['source_path']
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            require(target.read_bytes() == source, 'refusing changed-source overwrite: '+str(target))
        else:
            target.write_bytes(source)
    report = {
        'schema':'p196-saved-rup-direct-batch-generation-v1', 'status':'GENERATED_UNCOMPILED',
        'saved_action_first':FIRST, 'saved_action_last':LAST, 'action_count':len(generated),
        'input_sha256':sha(raw), 'core_sha256':data.get('core_sha256'),
        'trace_sha256':data.get('trace_sha256'), 'generator_sha256':sha(Path(__file__).read_bytes()),
        'donor_commit':'3e3757be5e37c68f3c5969d482793356edcdb380',
        'donor_blob':'e194eb6ee53e5879e47ba64eb1b6b689fe43fc7f',
        'outputs':[r for _,r in generated],
        'scope':'64 local saved implications only. No Lean run, full refutation or new state bound.',
    }
    receipt = ROOT/'lean'/'generation.json'
    receipt.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({
        'status':report['status'], 'action_count':len(generated), 'input_sha256':sha(raw),
        'sources_bytes':sum(r['source_bytes'] for _,r in generated),
        'total_hints':sum(r['hint_count'] for _,r in generated),
        'total_unit_steps':sum(r['unit_steps'] for _,r in generated),
        'maximum_hint_count':max(r['hint_count'] for _,r in generated), 'receipt':str(receipt),
    }, indent=2))

if __name__ == '__main__':
    main()
