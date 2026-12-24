#!/usr/bin/env python3
"""Emit an algebraic delta to the already proved1005 count; no search."""
from pathlib import Path
import hashlib

root = Path(__file__).resolve().parent
out = root / 'lean_env' / 'P196' / 'NeutralNineCap' / 'TransparentFourthSccCount.lean'
s = '''import P196.NeutralNineCap.TransparentFourthSccData
import P196.NeutralNineCap.TransparentFourthCountSplit
import Lean.PrivateName
namespace NeutralNineCap.TransparentFourthSccCount
open NeutralNineCap.TransparentFourthScc NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def sccCountPair (a x : Nat) : Nat :=
  ((List.range 19).filter (fun w => fourthSupport a x w && recurrent a x w)).length
def sccCountRow (a : Nat) : Nat := ((List.range 19).map (sccCountPair a)).sum

/-- No old finite count is reevaluated for an unchanged pair. -/
theorem unchanged_pair (a x : Nat) (h4 : a≠4 ∨ x≠9) (h10 : a≠10 ∨ x≠8) :
    sccCountPair a x = countPair a x := by
  have hr (w : Nat) : recurrent a x w=true := by
    rcases h4 with h4|h4 <;> rcases h10 with h10|h10 <;>
      simp [recurrent,h4,h10]
  have hp : (fun w => fourthSupport a x w && recurrent a x w) =
      (fun w => fourthSupport a x w) := by
    funext w
    simp only [hr w,Bool.and_true]
  exact congrArg (fun p : Nat → Bool => ((List.range 19).filter p).length) hp

theorem unchanged_row (a : Nat) (h4 : a≠4) (h10 : a≠10) :
    sccCountRow a = countRow a := by
  have heq : sccCountPair a = countPair a :=
    funext (fun x => unchanged_pair a x (Or.inl h4) (Or.inl h10))
  simp only [sccCountRow,countRow,heq]

/-- Only the two changed nineteen-element filters are newly evaluated. -/
theorem scc_pair49 : sccCountPair 4 9 = 5 := by decide
theorem scc_pair108 : sccCountPair 10 8 = 6 := by decide

macro "sccOld49" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentFourthCountRow04
    `NeutralNineCap.TransparentFourthCountSplit.pair9))
macro "sccOld108" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentFourthCountRow10
    `NeutralNineCap.TransparentFourthCountSplit.pair8))
'''
for a, x0, old_pair, new_row, macro in [(4,9,8,5,'sccOld49'),(10,8,10,41,'sccOld108')]:
    s += f'\ntheorem scc_row{a} : sccCountRow {a} = {new_row} := by\n'
    s += f'  have H := row{a}\n'
    s += f'  have HP : countPair {a} {x0} = {old_pair} := {macro}\n'
    others = [x for x in range(19) if x != x0]
    for x in others:
        s += f'  have e{x} := unchanged_pair {a} {x} (by decide) (by decide)\n'
    s += '''  unfold countRow at H
  unfold sccCountRow
  rw [range19] at H ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at H ⊢
  rw [HP] at H
'''
    s += '  rw [' + ','.join(f'e{x}' for x in others) + f',scc_pair{a}{x0}]\n'
    s += '  omega\n'

s += '''
/-- Exact retained-triple count, using the original1005 theorem algebraically. -/
theorem scc_fourth_counts : (List.range 19 |>.map sccCountRow).sum = 998 := by
  have H := fourth_counts
'''
for a in range(19):
    if a not in (4,10):
        s += f'  have e{a} := unchanged_row {a} (by decide) (by decide)\n'
s += '''  rw [range19] at H ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at H ⊢
  rw [row4,row10] at H
'''
s += '  rw [' + ','.join(f'e{a}' for a in range(19) if a not in (4,10)) + ',scc_row4,scc_row10]\n'
s += '''  omega

#print axioms unchanged_pair
#print axioms unchanged_row
#print axioms scc_pair49
#print axioms scc_pair108
#print axioms scc_row4
#print axioms scc_row10
#print axioms scc_fourth_counts
end NeutralNineCap.TransparentFourthSccCount
'''
out.write_text(s)
print(str(out))
print(hashlib.sha256(out.read_bytes()).hexdigest())
