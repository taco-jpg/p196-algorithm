import P196.NeutralNineCap.EightBulkThirteenPredecessors
import P196.NeutralNineCap.EightBulkEightSevenTail

/-! Arbitrary-prefix exclusion of the complete root13 branch.
The existing corridor provides the actual phase3 suffix
and its own carry; the reusable physical obstruction retains both
crops and every edge through20. -/
namespace NeutralNineCap.EightBulkThirteenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open NeutralNineCap.EightBulkRotation
set_option Elab.async false

/-- The full retained source row cannot end in the root13 suffix.
No condition is imposed on its actual prefix. -/
theorem returning_full_not_thirteen_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[13,9,0,1,1,4]) : False := by
  have hlen : (word 0).length=8 := by decide
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hlen] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
  · exact False.elim (hPne hz)
  · rw [List.concat_eq_append] at hQ
    have hs : word 0++R 0=Q++[a,13,9,0,1,1,4] := by
      simpa only [hQ,List.append_assoc,List.singleton_append] using hroot
    obtain ⟨_,_,P3,_,_,_,h3,hc3,_,_⟩ :=
      EightBulkThirteenPredecessors.returning_full_thirteen_correlated
        k R hk h Q a hs
    exact EightBulkEightSevenTail.returning_phase_three_eight_seven_impossible
      k R hk h P3 h3 hc3

/-- Free-cap form with the same complete physical return. -/
theorem returning_cap_not_thirteen_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[13,9,0,1,1,4]) : False := by
  apply returning_full_not_thirteen_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_thirteen_tail
#print axioms returning_cap_not_thirteen_tail
end NeutralNineCap.EightBulkThirteenTail
