import P196.FoldedCarryTransducer.Definitions

/-! Local arithmetic only. The full physical classification and erosion proof are separate. -/
namespace Opp9GappedShell
open Agent107.FoldedTransducer

def flatEmit (q l h : Nat) : Nat :=
  emit ⟨0, l, 0, -1, true⟩ q h

theorem flatNineIff (q l h : Nat) (hq : q ≤ 18) (hl : l ≤ 1) (hh : h ≤ 1) :
    flatEmit q l h = 9 ↔ (q = 4 ∨ q = 9 ∨ q = 14) ∧ l+h=1 := by
  change ((q+l)%10 + (q+h)%10 = 9) ↔ (q = 4 ∨ q = 9 ∨ q = 14) ∧ l+h=1
  have hl' : l = 0 ∨ l = 1 := by omega
  have hh' : h = 0 ∨ h = 1 := by omega
  rcases hl' with rfl | rfl <;> rcases hh' with rfl | rfl <;> omega

theorem strictReset (q l : Nat) (hq : q ≤ 18) (hn : q ≠ 9) (hl : l ≤ 1) :
    (q+l)/10 = q/10 := by omega

theorem nineTransmit (l : Nat) (hl : l ≤ 1) :
    (9+l)/10=l := by omega

theorem zeroReset (l : Nat) (hl : l ≤ 1) :
    (0+l)/10=0 := by omega

theorem flatInteriorZero : flatEmit 0 0 0=0 := by decide

theorem growInteriorZero :
    emit ⟨1,0,0,0,true⟩ 0 0=0 := by decide

#print axioms flatNineIff
#print axioms strictReset
#print axioms nineTransmit
#print axioms zeroReset
#print axioms flatInteriorZero
#print axioms growInteriorZero

end Opp9GappedShell
