import P196.FoldedCarryTransducer.Definitions
import Mathlib.Tactic

/-! Uncompiled local arithmetic draft. No claim of kernel verification or orbit closure. -/
namespace Opp9GappedShell
open Agent107.FoldedTransducer

def flatEmit (q l h : Nat) : Nat :=
  emit ⟨0, l, 0, -1, true⟩ q h

theorem flatNineIff (q l h : Nat) (hq : q ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1) :
    flatEmit q l h = 9 ↔ (q = 4 ∨ q = 9 ∨ q = 14) ∧ l+h=1 := by
  unfold flatEmit emit
  simp
  omega

theorem strictReset (q l : Nat) (hq : q ≤ 18) (hn : q ≠ 9) (hl : l ≤ 1) :
    (q+l)/10 = q/10 := by omega

theorem nineTransmit (l : Nat) (hl : l ≤ 1) :
    (9+l)/10=l := by omega

theorem zeroReset (l : Nat) (hl : l ≤ 1) :
    (0+l)/10=0 := by omega

theorem flatInteriorZero : flatEmit 0 0 0=0 := by decide

theorem growInteriorZero :
    emit ⟨1,0,0,0,true⟩ 0 0=0 := by decide

end Opp9GappedShell
