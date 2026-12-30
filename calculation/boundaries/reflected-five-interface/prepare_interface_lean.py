#!/usr/bin/env python3
"""Emit a finite Lean audit of the existing U5 interface data only."""
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
target = json.loads((HERE / 'target.json').read_text())
root = json.loads((HERE / 'root_first_column.json').read_text())

def ls(xs):
    return '[' + ', '.join(map(str, xs)) + ']'

header = '''import P196.Bands.MultiCounterJunction.Cert

/-! Finite audit of an existing conditional periodic bulk/centre interface.
There is no rooted exterior or ordinary-integer orbit assertion in this file. -/
namespace U5Interface
open Agent120.Neutral
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure Frame where
  bulk : List Nat
  digits : List Nat
  axis : Nat
  parity : Nat
  cap : Nat
  gamma : Nat
  low : Nat
  high : Nat
  lag : Nat
  gain : Nat
  deriving DecidableEq, Inhabited

def frameOK (f next : Frame) : Bool :=
  let idx := (f.axis + 1) % 5
  decide (f.bulk.length = 5) &&
  f.bulk.all (fun x => decide (x ≤ 18)) &&
  f.bulk.any (fun x => decide (x ≠ 9)) &&
  decide (f.axis < 5 ∧ f.parity ≤ 1 ∧ f.gamma ≤ 1 ∧ f.low ≤ 1 ∧ f.high ≤ 1) &&
  decide (norm 10 f.bulk f.low = (f.digits, f.low)) &&
  (List.range 5).all (fun i => decide (f.bulk.getD i 0 = f.bulk.getD ((f.axis + 5 - i) % 5) 0)) &&
  decide (f.cap = (3 * (f.axis + 1 - f.parity)) % 5) &&
  decide (f.parity = 0 ∨ f.bulk.getD f.cap 0 % 2 = 0) &&
  decide ((norm 10 (f.bulk.take idx) f.low).2 = f.high) &&
  decide (f.gamma = 0 ∨ f.lag = f.digits.getD idx 0) &&
  decide (next.bulk = (List.range 5).map (fun i =>
    f.digits.getD i 0 + f.digits.getD ((f.axis + f.gamma + 5 - i) % 5) 0)) &&
  decide (next.axis = (f.axis + f.gamma) % 5) &&
  decide (next.parity = (f.parity + f.gamma) % 2) &&
  decide (next.cap = (f.cap + (f.parity + f.gamma) / 2) % 5) &&
  decide (f.gain = (f.cap + (f.parity + f.gamma) / 2) / 5)

def frames : List Frame := [
'''
rows = []
for row in target['rows']:
    lag = 0 if row['lag'] is None else row['lag']
    rows.append('  ⟨' + ', '.join([ls(row['bulk']), ls(row['normalized'])] +
        list(map(str, [row['axis'], row['parity'], row['cap_length'], row['gamma'],
                      row['low'], row['high'], lag, row['counter_gain']]))) + '⟩')
footer = '''
]

def interfaceOK : Bool :=
  decide (frames.length = 124) &&
    (List.range 124).all (fun i => frameOK (frames.getD i default) (frames.getD ((i+1)%124) default))

theorem interface_ok : interfaceOK = true := by decide +kernel

theorem initial_data : (frames.getD 0 default).bulk = [17,8,17,12,12] ∧
    (frames.getD 0 default).axis = 2 ∧ (frames.getD 0 default).parity = 1 ∧
    (frames.getD 0 default).cap = 1 := by decide +kernel

theorem total_gain : (frames.map Frame.gain).sum = 5 ∧
    (frames.map Frame.gamma).sum = 50 := by decide +kernel

#print axioms interface_ok
#print axioms initial_data
#print axioms total_gain
end U5Interface
'''
require_length = len(root['coefficients']) == len(root['high_incoming']) == 124
if not require_length:
    raise ValueError('Wrong first-column data length.')
for t, x in enumerate(root['coefficients']):
    d = int(root['high_incoming'][t])
    g = int(target['clock'][t])
    if not (1 <= x <= 18 and (x+d)//10 == g and
            root['coefficients'][(t+1)%124] == x%10 + (1 if g else (x+d)%10)):
        raise ValueError(f'First-column equation failed at phase {t}.')
extra = f'''
theorem clock_matches : (frames.map Frame.gamma) = {ls(list(map(int,target['clock'])))} := by decide +kernel

def bulkSafety (f : Frame) : Bool :=
  if f.gamma = 0 then f.bulk.any (fun x => decide (10 ≤ x))
  else f.bulk.any (fun x => decide (x ≠ 0 ∧ x ≠ 11))

def exteriorGuardPhases : List Nat :=
  (List.range 124).filter (fun i => !(bulkSafety (frames.getD i default)))

theorem exterior_guard_phases : exteriorGuardPhases = {ls(target['exterior_guard_phases'])} := by decide +kernel

theorem exterior_guard_only_nongrowth :
    exteriorGuardPhases.all (fun i => decide ((frames.getD i default).gamma = 0)) = true := by decide +kernel

def firstColumn : List Nat := {ls(root['coefficients'])}
def highIncoming : List Nat := {ls(list(map(int,root['high_incoming'])))}

def firstColumnOK : Bool :=
  decide (firstColumn.length = 124 ∧ highIncoming.length = 124) &&
  (List.range 124).all (fun t =>
    let x := firstColumn.getD t 0
    let d := highIncoming.getD t 0
    let g := (frames.getD t default).gamma
    decide (1 ≤ x ∧ x ≤ 18 ∧ d ≤ 1 ∧ (x+d)/10 = g ∧
      firstColumn.getD ((t+1)%124) 0 = x%10 + (if g=1 then 1 else (x+d)%10)))

/-- A positive cyclic first column; this asserts no deeper column. -/
theorem first_column_ok : firstColumnOK = true := by decide +kernel

#print axioms exterior_guard_phases
#print axioms exterior_guard_only_nongrowth
#print axioms first_column_ok
'''
footer = footer.replace('#print axioms interface_ok',extra+'\n#print axioms interface_ok')
output = next(p for p in Path(__file__).resolve().parents if (p / "AGENTS.md").is_file() and (p / "lean").is_dir()) / 'lean/P196/Periodic/Bulk/ConditionalInterface124/Basic.lean'
output.parent.mkdir(parents=True, exist_ok=True)
output.write_text(header + ',\n'.join(rows) + footer)
print('Wrote', output)
