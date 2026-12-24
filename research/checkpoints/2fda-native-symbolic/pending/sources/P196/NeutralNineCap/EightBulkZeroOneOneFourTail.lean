import P196.NeutralNineCap.EightBulkFiveTailCorridor
import P196.NeutralNineCap.EightBulkRootSeventeen
import P196.NeutralNineCap.EightBulkSeventeenTail

/-! The complete root suffix[0,1,1,4] is impossible at arbitrary width.
The actual eight-cell collar supplies a predecessor, the existing opening
gate forces9, and the remaining predecessor17 has been excluded physically. -/
namespace NeutralNineCap.EightBulkZeroOneOneFourTail
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The full physical root cannot end in[0,1,1,4] under a positive
whole-clock return. No width or period reduction is assumed. -/
theorem returning_full_not_zero_one_one_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[0,1,1,4]) : False := by
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    have hbulk : (word 0).length=8 := by decide
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hbulk] at hl
    omega
  obtain ⟨Q,a,hP⟩ : ∃ Q a, P=Q++[a] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hQ⟩
  have hroot5 : word 0++R 0=Q++[a,0,1,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  have ha : a=9 :=
    (EightBulkFiveTailCorridor.returning_full_five_tail_corridor
      k R hk h Q a hroot5).root_gate.1
  have hroot9 : word 0++R 0=Q++[9,0,1,1,4] := by
    simpa only [ha] using hroot5
  obtain ⟨Q17,_,hroot17⟩ :=
    EightBulkRootSeventeen.returning_full_nine_tail_has_seventeen
      k R hk h Q hroot9
  exact EightBulkSeventeenTail.returning_full_not_seventeen_tail
    k R hk h Q17 hroot17

/-- The free-cap form keeps the complete collar in the inherited proof. -/
theorem returning_cap_not_zero_one_one_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[0,1,1,4]) : False := by
  apply returning_full_not_zero_one_one_four_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_zero_one_one_four_tail
#print axioms returning_cap_not_zero_one_one_four_tail
end NeutralNineCap.EightBulkZeroOneOneFourTail
