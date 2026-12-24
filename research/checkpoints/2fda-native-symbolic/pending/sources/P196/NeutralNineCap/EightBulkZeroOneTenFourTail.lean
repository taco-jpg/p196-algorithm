import P196.NeutralNineCap.EightBulkTenRootAlphabet
import P196.NeutralNineCap.EightBulkTenTenTail
import P196.NeutralNineCap.EightBulkElevenTenTail
import P196.NeutralNineCap.EightBulkTenThirteenTail
import P196.NeutralNineCap.EightBulkTenFifteenTail
import P196.NeutralNineCap.EightBulkTenSixteenTail

/-! Close the ten-penultimate zero/one branch by its actual first images.
The six predecessor exclusions all concern the same original returned
family. No modified first row or shortened return is used. -/
namespace NeutralNineCap.EightBulkZeroOneTenFourTail
open N152CarrySeparation
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

private theorem returning_full_not_nine_zero_one_ten_four
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,0,1,10,4]) : False := by
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    have hb : (word 0).length=8 := by decide
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hb] at hl
    omega
  obtain ⟨Q,b,hP⟩ : ∃ Q b, P=Q++[b] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,b,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,b,by simpa only [List.concat_eq_append] using hQ⟩
  have hr : word 0++R 0=Q++[b,9,0,1,10,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  have hb := EightBulkTenRootAlphabet.returning_full_ten_predecessor_options
    k R hk h Q b hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with hb10|hb11|hb13|hb15|hb16|hb17
  · exact EightBulkTenTenTail.returning_full_not_ten_ten_tail
      k R hk h Q (by simpa only [hb10] using hr)
  · exact EightBulkElevenTenTail.returning_full_not_eleven_ten_tail
      k R hk h Q (by simpa only [hb11] using hr)
  · exact EightBulkTenThirteenTail.returning_full_not_thirteen_ten_tail
      k R hk h Q (by simpa only [hb13] using hr)
  · exact EightBulkTenFifteenTail.returning_full_not_fifteen_ten_tail
      k R hk h Q (by simpa only [hb15] using hr)
  · exact EightBulkTenSixteenTail.returning_full_not_sixteen_ten_tail
      k R hk h Q (by simpa only [hb16] using hr)
  · exact EightBulkTenOpeningImages.returning_full_not_seventeen_ten_tail
      k R hk h Q (by simpa only [hb17] using hr)

/-- Every width is covered: the physical bulk supplies the predecessor
needed by the accepted ten first-window gate, and the same actual return
then meets one of the six incompatible predecessor branches. -/
theorem returning_full_not_zero_one_ten_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[0,1,10,4]) : False := by
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    have hb : (word 0).length=8 := by decide
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hb] at hl
    omega
  obtain ⟨Q,a,hP⟩ : ∃ Q a, P=Q++[a] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hQ⟩
  have hr : word 0++R 0=Q++[a,0,1,10,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  have ha := (EightBulkTenSuffixTransport.returning_full_ten_five_tail_gate
    k R hk h Q a hr).1
  have hr9 : word 0++R 0=Q++[9,0,1,10,4] := by
    simpa only [ha] using hr
  exact returning_full_not_nine_zero_one_ten_four k R hk h Q hr9

/-- Free-cap form with the complete original bulk retained in the prefix. -/
theorem returning_cap_not_zero_one_ten_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[0,1,10,4]) : False := by
  apply returning_full_not_zero_one_ten_four_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

end NeutralNineCap.EightBulkZeroOneTenFourTail
#print axioms NeutralNineCap.EightBulkZeroOneTenFourTail.returning_full_not_zero_one_ten_four_tail
#print axioms NeutralNineCap.EightBulkZeroOneTenFourTail.returning_cap_not_zero_one_ten_four_tail
