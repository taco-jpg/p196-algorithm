import P196.NeutralNineCap.EightBulkClosingPair
import P196.NeutralNineCap.EightBulkZeroOneOneFourTail

/-! The original closing pair forces fourth0 before root[1,1,4].
Compose this with the existing physical zero-one-one-four obstruction.
The original returned family and every actual closing edge are unchanged. -/
namespace NeutralNineCap.EightBulkClosingOneTail
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 1000000

/-- At arbitrary width, the complete root of the same positive304*k
physical return cannot end in[1,1,4]. -/
theorem returning_full_not_one_one_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[1,1,4]) : False := by
  have hbulk : (word 0).length=8 := by
    simpa only [EightBulkCuts.wordAt_time,EightBulkCuts.cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      using EightBulkWidth.wordAt_length 0 0
  have hPne : P≠[] := by
    intro hz
    have hh := congrArg List.length hroot
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hbulk] at hh
    omega
  obtain ⟨Q,a,hP⟩ : ∃ Q a, P=Q++[a] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hQ⟩
  have hs : word 0++R 0=Q++[a,1,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  have ha := EightBulkClosingPair.returning_full_closing_fourth_zero
    k R hk h Q a hs
  subst a
  exact EightBulkZeroOneOneFourTail.returning_full_not_zero_one_one_four_tail
    k R hk h Q hs

/-- The free-cap suffix is interpreted with the same full bulk collar. -/
theorem returning_cap_not_one_one_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[1,1,4]) : False := by
  apply returning_full_not_one_one_four_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_one_one_four_tail
#print axioms returning_cap_not_one_one_four_tail
end NeutralNineCap.EightBulkClosingOneTail
