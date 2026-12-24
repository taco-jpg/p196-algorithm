#!/usr/bin/env python3
"""Serialize two supplied literal controls into Foundation-only Lean sources.
No search, Lean invocation, or checker invocation is performed.
"""
from pathlib import Path
import hashlib
import json
import re
import textwrap

BASE = Path(__file__).resolve().parent
DATA = json.loads((BASE / 'controls.json').read_text())
NS = 'P196.Prefix10176.SeventeenBranchControl'


def literal(value):
    return '[' + ','.join(map(str, value)) + ']' if isinstance(value, list) else str(value)


def table(name, typ, key, rows):
    lines = [f'def {name} (t : Fin {len(rows)}) : {typ} :=', '  match t.val with']
    for i, row in enumerate(rows):
        lines.append('  | ' + (str(i) if i < len(rows)-1 else '_') + ' => ' + literal(row[key]))
    return '\n'.join(lines) + '\n\n'


def conjuncts(parts):
    return ' ∧\n      '.join(parts)


def outer_conjunction(parts):
    return ' ∧\n'.join('    (\n' + textwrap.indent(p, '      ') + '\n    )' for p in parts)


source = '''import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Two complete ordinary Q17/Q17 controls.
The original seed31898566589890 first reaches a palindrome at time8.
The separately supplied seed6899394700000 retains two actual ancestors
before an alternative realization of the same C word, first hitting at10.
Both have all displayed rows zero modulo11 and nonzero modulo3.
Full original digit, pair, carry, clock and canonical tables are retained.
Neither endpoint asserts membership in the196 orbit. -/

namespace P196.Prefix10176.SeventeenBranchControl

open Lychrel196 DecimalDigits

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

'''

first = DATA['first_control']['rows']
second = DATA['second_control']['rows']
for name, typ, key in [('rowValue','Nat','value'), ('rowWidth','Nat','width'),
                       ('digitList','List Nat','digits_lsf')]:
    source += table(name, typ, key, first)
source += '''def digits (t : Fin 9) (i : Nat) : Nat :=
  (digitList t).getD i 0

'''
for name, key in [('pairList','pairword'), ('carryList','carries')]:
    source += table(name, 'List Nat', key, first)

source += '''/-- The second control shares the numeric suffix from D onward. -/
private def commonIndex (t : Fin 11) : Fin 9 :=
  ⟨t.val - 2, by have ht := t.isLt; omega⟩

'''
for name, typ, key, count, fallback in [
    ('earlierValue','Nat','value',3,'rowValue'),
    ('earlierWidth','Nat','width',2,'rowWidth'),
    ('earlierDigitList','List Nat','digits_lsf',3,'digitList'),
    ('earlierPairList','List Nat','pairword',2,'pairList'),
    ('earlierCarryList','List Nat','carries',2,'carryList')]:
    source += f'def {name} (t : Fin 11) : {typ} :=\n  match t.val with\n'
    for i in range(count):
        source += f'  | {i} => {literal(second[i][key])}\n'
    source += f'  | _ => {fallback} (commonIndex t)\n\n'
source += '''def earlierDigits (t : Fin 11) (i : Nat) : Nat :=
  (earlierDigitList t).getD i 0

'''

PUBLIC = []


def make_control(tag, control, names, endpoint):
    global source
    rows = control['rows']; n = len(rows); seed = control['seed']; hit = n-1
    val, width, digits, pairs, carries = names
    def ds(t): return f'({digits} ⟨{t}, by decide⟩)'
    def col(t,i): return f'columnSum {ds(t)} {rows[t]["width"]} {i}'
    def cut(t,k): return f'carry (columnSum {ds(t)} {rows[t]["width"]}) {k}'
    def theorem(short, statement, proof):
        global source
        source += f'private theorem {tag}_{short} {statement} := by\n{proof}\n\n'
    steps = conjuncts([f'step {rows[t]["value"]} = {rows[t+1]["value"]}' for t in range(hit)])
    orbit = f'∀ t : Fin {n},\n  orbit {seed} t.val = {val} t'
    canonical = f'∀ t : Fin {n},\n  Canonical (orbit {seed} t.val) ({digits} t) ({width} t)'
    pair = f'∀ t : Fin {n},\n  (List.range ({width} t)).map\n    (fun i => columnSum ({digits} t) ({width} t) i) = {pairs} t'
    carry = f'∀ t : Fin {n},\n  (List.range ({width} t + 1)).map\n    (carry (columnSum ({digits} t) ({width} t))) = {carries} t'
    cp = control.get('C_time', 0 if tag == 'first' else 2)
    prefix_parts = []
    if cp:
        for t in range(cp):
            prefix_parts += [f'{col(t,i)} = {v}' for i,v in enumerate(rows[t]['pairword'][:7])]
    for t, count in [(cp,6),(cp+1,6),(cp+2,6),(cp+3,6),(cp+4,7)]:
        prefix_parts += [f'{col(t,i)} = {v}' for i,v in enumerate(rows[t]['pairword'][:count])]
    assert rows[cp+5]['pairword'][1] == 9
    prefix_parts.append(f'{col(cp+5,1)} = 9')
    w = rows[cp]['width']
    cuts = [(cp,w-4,1),(cp,w-5,1),(cp,w-6,1),(cp+1,w-6,0),
            (cp+2,w-6,1),(cp+3,w-5,0),(cp+4,4,1),(cp+4,w-3,1)]
    if cp:
        ell = rows[0]['width']
        cuts += [(0,ell-4,0),(0,ell-5,1),(1,ell-4,0)]
    for t,k,v in cuts:
        assert rows[t]['carries'][k] == v
        prefix_parts.append(f'{cut(t,k)} = {v}')
    prefix = conjuncts(prefix_parts)
    clock = conjuncts([f'{cut(t,rows[t]["width"])} = {c}' for t,c in enumerate(control['clock'])])
    assert control['all_rows_mod11_zero']
    r11 = '0'
    residues = f'∀ t : Fin {n},\n  orbit {seed} t.val % 11 = {r11} ∧\n    orbit {seed} t.val % 3 ≠ 0'
    first_hit = f'Palindrome (orbit {seed} {hit}) ∧\n  ∀ t : Nat, t < {hit} → ¬ Palindrome (orbit {seed} t)'
    if tag == 'earlier':
        head = conjuncts([f'step {rows[t]["value"]} = {rows[t+1]["value"]}' for t in range(3)])
        theorem('literal_steps', ':\n    '+steps,
            '  have h : '+head+' := by\n    decide +kernel\n'
            '  exact ⟨h.1, h.2.1, h.2.2, first_literal_steps.2⟩')
    else:
        theorem('literal_steps', ':\n    '+steps, '  decide +kernel')
    theorem('orbit_rows', ': '+orbit, '  decide +kernel')
    theorem('finite_canonical', f': ∀ t : Fin {n},\n    0 < {width} t ∧\n      (∀ i : Fin ({width} t), {digits} t i.val ≤ 9) ∧\n      0 < {digits} t ({width} t - 1) ∧\n      value ({digits} t) ({width} t) = {val} t', '  decide +kernel')
    theorem('canonical_rows', f'(t : Fin {n}) :\n    Canonical ({val} t) ({digits} t) ({width} t)', f'  obtain ⟨hw, hd, hl, hv⟩ := {tag}_finite_canonical t\n  refine ⟨hw, ?_, hl, hv⟩\n  intro i hi\n  exact hd ⟨i, hi⟩')
    theorem('canonical_orbit_rows', f'(t : Fin {n}) :\n    Canonical (orbit {seed} t.val) ({digits} t) ({width} t)', f'  rw [{tag}_orbit_rows t]\n  exact {tag}_canonical_rows t')
    for short, prop in [('full_pair_rows',pair),('full_carry_rows',carry),('actual_prefixes',prefix),('actual_carry_clock',clock),('residues',residues)]:
        theorem(short, ': '+prop, '  decide +kernel')
    theorem('finite_nonpalindromes',f': ∀ t : Fin {hit},\n    ¬ Palindrome (orbit {seed} t.val)','  decide +kernel')
    theorem('first_hit', ': '+first_hit, f'  refine ⟨by decide +kernel, ?_⟩\n  intro t ht\n  exact {tag}_finite_nonpalindromes ⟨t, ht⟩')
    proposition = outer_conjunction([steps,orbit,canonical,pair,carry,prefix,clock,residues,first_hit])
    helpers=['literal_steps','orbit_rows','canonical_orbit_rows','full_pair_rows','full_carry_rows','actual_prefixes','actual_carry_clock','residues','first_hit']
    source += f'/-- Complete original ordinary control with its own exact residue conditions. -/\ntheorem {endpoint} :\n{proposition} := by\n  exact ⟨'+',\n    '.join(tag+'_'+h for h in helpers)+'⟩\n\n'
    PUBLIC.append((endpoint, proposition))


make_control('first', DATA['first_control'], ('rowValue','rowWidth','digits','pairList','carryList'), 'complete_seventeen_branch_control')
first_block_start = source.index('theorem complete_seventeen_branch_control :')
first_block = source[first_block_start:]
make_control('earlier', DATA['second_control'], ('earlierValue','earlierWidth','earlierDigits','earlierPairList','earlierCarryList'), 'complete_two_ancestor_seventeen_control')
assert source[first_block_start:first_block_start+len(first_block)] == first_block

assert len(PUBLIC) == 2
for name, _ in PUBLIC:
    source += '#print axioms ' + name + '\n'
source += '\nend ' + NS + '\n'

audit = f'''import {NS}

/-! SOURCE_ONLY_UNCOMPILED. Two complete expanded closed propositions.
All literal rows, original canonical representations, full pair/carry
tables, prefixes, clocks, first hits, and residue contracts are retained. -/

open Lychrel196 DecimalDigits
open {NS}

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

'''
for name, prop in PUBLIC:
    audit += f'example :\n{prop} := by\n  exact {NS}.{name}\n\n#print axioms {NS}.{name}\n\n'

outputs = {
    'SeventeenBranchControl.lean.txt': source,
    'SeventeenBranchControl.expected-audit.lean.txt': audit,
}
for name, body in outputs.items():
    path = BASE / name
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(body)
    assert tmp.read_text() == body
    tmp.replace(path)
binding = {
    'status': 'SOURCE_ONLY_UNCOMPILED',
    'module': NS,
    'endpoints': [NS + '.' + name for name, _ in PUBLIC],
    'first_public_block_unchanged_by_second_addition': True,
    'first_public_block_sha256': hashlib.sha256(first_block.encode()).hexdigest(),
    'second_literal_steps_reuse_first_literal_steps_tail': True,
    'shared_suffix_from_second_time3_to_first_time1': True,
    'native_invocations': 0,
    'files': {name: {'bytes': len(body.encode()),
                     'sha256': hashlib.sha256(body.encode()).hexdigest()}
              for name, body in outputs.items()},
}
(BASE / 'source-binding.json').write_text(json.dumps(binding, indent=2) + '\n')
print(json.dumps(binding, indent=2))
