#!/usr/bin/env python3
"""Serialize three supplied literal controls into Foundation-only Lean sources.
No search, Lean invocation, or checker invocation is performed.
"""
from pathlib import Path
import hashlib
import json
import re
import textwrap

BASE = Path(__file__).resolve().parent
DATA = json.loads((BASE / 'controls.json').read_text())
NS = 'P196.Prefix10176.FourthSixteenControl'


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

/-!
SOURCE_ONLY_UNCOMPILED. Three complete literal ordinary decimal controls.
The bounded complete-word search found seed3999947710 with first palindrome
at time8, C fourth coefficient16, and clock00101000. Every displayed row
of this first control is zero modulo11 and nonzero modulo3.

The separately supplied seed639964000 has two actual predecessors before
an alternative realization of the SAME C pairword. Its first palindrome
is at time10, with clock0100101000. Its first three residues modulo11 are
5,10,9; only the shared suffix from D is zero modulo11. Every row is
nonzero modulo3. No all-row-zero11 premise is attached to this second seed.

The third supplied seed1997890510 has four actual predecessors before C
and its first palindrome at time12. Its clock is000100101000. All thirteen
rows are zero modulo11 and nonzero modulo3. Its C row has physical width11,
fourth coefficient16, and actual inward carry at cut7 equal to one.

Only original step, orbit, Canonical, columnSum, carry and Palindrome are
used. Full physical digit, pair and carry tables are retained. No claim
is made that either seed occurs in the orbit of196.
-/

namespace P196.Prefix10176.FourthSixteenControl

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
            prefix_parts += [f'{col(t,i)} = {v}' for i,v in enumerate(rows[t]['pairword'][:5])]
    for t, count in [(cp,4),(cp+1,3),(cp+2,3),(cp+3,3),(cp+4,3)]:
        prefix_parts += [f'{col(t,i)} = {v}' for i,v in enumerate(rows[t]['pairword'][:count])]
    prefix_parts.append(f'{cut(cp,"("+str(rows[cp]["width"])+" - 4)")} = 1')
    prefix = conjuncts(prefix_parts)
    clock = conjuncts([f'{cut(t,rows[t]["width"])} = {c}' for t,c in enumerate(control['clock'])])
    r11 = '0' if control.get('all_rows_mod11_zero',False) else '(if t.val = 0 then 5 else if t.val = 1 then 10 else if t.val = 2 then 9 else 0)'
    residues = f'∀ t : Fin {n},\n  orbit {seed} t.val % 11 = {r11} ∧\n    orbit {seed} t.val % 3 ≠ 0'
    first_hit = f'Palindrome (orbit {seed} {hit}) ∧\n  ∀ t : Nat, t < {hit} → ¬ Palindrome (orbit {seed} t)'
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


make_control('first', DATA['first_control'], ('rowValue','rowWidth','digits','pairList','carryList'), 'complete_first_eight_control')
make_control('earlier', DATA['second_control'], ('earlierValue','earlierWidth','earlierDigits','earlierPairList','earlierCarryList'), 'complete_predecessor_first_ten_control')
third = DATA['third_control']['rows']
for name, typ, key in [('fourAncestorValue','Nat','value'), ('fourAncestorWidth','Nat','width'),
                       ('fourAncestorDigitList','List Nat','digits_lsf')]:
    source += table(name, typ, key, third)
source += '''def fourAncestorDigits (t : Fin 13) (i : Nat) : Nat :=
  (fourAncestorDigitList t).getD i 0

'''
for name,key in [('fourAncestorPairList','pairword'),('fourAncestorCarryList','carries')]:
    source += table(name,'List Nat',key,third)
make_control('fourAncestor', DATA['third_control'], ('fourAncestorValue','fourAncestorWidth','fourAncestorDigits','fourAncestorPairList','fourAncestorCarryList'), 'complete_four_ancestor_first_twelve_control')
source += '''/-- The supplied intermediate joint witness is checked privately only. -/
private theorem joint_first_ten_check :
    step 6399844000 = 6404333936 ∧
      Palindrome (orbit 6399844000 10) ∧
      (∀ t : Fin 10, ¬ Palindrome (orbit 6399844000 t.val)) ∧
      (∀ t : Fin 11, orbit 6399844000 t.val % 11 = 0 ∧
        orbit 6399844000 t.val % 3 ≠ 0) := by
  decide +kernel

'''
for name,_ in PUBLIC:
    source += '#print axioms '+name+'\n'
source += '\nend '+NS+'\n'
source_path=BASE/'FourthSixteenControl.lean.txt'
old_source=source_path.read_text() if source_path.exists() else ''
pattern=r'^theorem (complete_first_eight_control|complete_predecessor_first_ten_control) :\n.*? := by\n  exact ⟨.*?⟩\n'
old_blocks={m.group(1):m.group(0) for m in re.finditer(pattern,old_source,re.S|re.M)}
new_blocks={m.group(1):m.group(0) for m in re.finditer(pattern,source,re.S|re.M)}
assert len(old_blocks)==len(new_blocks)==2
assert old_blocks==new_blocks, 'The two earlier public statements/proofs must remain unchanged'
source_path.write_text(source)
(BASE/'extension-binding.json').write_text(json.dumps({'old_two_endpoint_source_sha256':hashlib.sha256(old_source.encode()).hexdigest(),'new_three_endpoint_source_sha256':hashlib.sha256(source.encode()).hexdigest(),'first_two_public_statement_and_proof_blocks_unchanged':True,'blocks':{n:hashlib.sha256(s.encode()).hexdigest() for n,s in new_blocks.items()}},indent=2)+'\n')

audit = f'''import {NS}

/-!
SOURCE_ONLY_UNCOMPILED. The three complete expected propositions below
retain all original numeric rows, full canonical/pair/carry tables,
prefixes, clocks, first-hit conditions, and separate residue contracts.
These closed examples apply the exact imported endpoints without any
unused external binder. They introduce no independent mathematical proof.
-/

open Lychrel196 DecimalDigits
open {NS}

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

'''
for name,prop in PUBLIC:
    audit += f'example :\n{prop} := by\n  exact {NS}.{name}\n\n#print axioms {NS}.{name}\n\n'
(BASE/'FourthSixteenControl.expected-audit.lean.txt').write_text(audit)
for name in ('FourthSixteenControl.lean.txt','FourthSixteenControl.expected-audit.lean.txt'):
    data=(BASE/name).read_bytes()
    print(json.dumps({'name':name,'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}))
print(json.dumps({'module':NS,'endpoints':[NS+'.'+n for n,_ in PUBLIC]}))
