import Std

/-!
Source-only arithmetic checks for first-contact.md.
The physical folded deletion argument is in the paper note; these proofs
certify the individual normalization identities only, not a global recurrence.
Pending independent strict Lean 4.19 and kernel replay.
-/
namespace Opp9ContactShortening

set_option autoImplicit false

theorem carry18 (b : Nat) (hb : b ≤ 1) :
    (18+b)/10 = 1 ∧ (18+b)%10 = 8+b := by
  omega

theorem flatSingleRetention (l h : Nat) (hl : l ≤ 1) (hh : h ≤ 1) :
    (18+l)%10+(18+h)%10 = 18 ↔ l=1 ∧ h=1 := by
  omega

theorem flatSingleDelete (l h : Nat) (hl : l ≤ 1) (_hh : h ≤ 1)
    (hbit : l=1 ∨ h=1) :
    (18+l)%10+(18+h)%10 =
      (if l=1 then 9+(18+h)%10 else (18+l)%10+9) := by
  by_cases heq : l=1
  · simp [heq] <;> omega
  · simp [heq] <;> omega

theorem flatDoubleLowFails :
    (18+0)%10+(18+0)%10 = 16 ∧
    (18+0)%10+9 = 17 ∧ 9+(18+0)%10 = 17 := by
  decide

#print axioms carry18
#print axioms flatSingleRetention
#print axioms flatSingleDelete
#print axioms flatDoubleLowFails

end Opp9ContactShortening
