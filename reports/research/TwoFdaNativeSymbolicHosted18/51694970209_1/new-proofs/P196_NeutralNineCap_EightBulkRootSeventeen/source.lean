import P196.NeutralNineCap.EightBulkRootPredecessorAlphabet
import P196.NeutralNineCap.EightBulkTenTail
import P196.NeutralNineCap.EightBulkElevenTail
import P196.NeutralNineCap.EightBulkThirteenTail
import P196.NeutralNineCap.EightBulkFifteenTail
import P196.NeutralNineCap.EightBulkSixteenTail

/-! The existing full-root predecessor alphabet and five physical
exclusions leave only17. This module adds no window calculation or finite
case table. Every statement retains the actual positive whole-clock return. -/
namespace NeutralNineCap.EightBulkRootSeventeen

open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The already-classified predecessor is uniquely17 after the five
existing arbitrary-prefix full-root exclusions are applied. -/
theorem returning_full_root_predecessor_seventeen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat)
    (hroot : word 0++R 0=P++[b,9,0,1,1,4]) : b=17 := by
  have hb := EightBulkRootPredecessorAlphabet.returning_full_root_predecessor_options
    k R hk h P b hroot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with h10|h11|h13|h15|h16|h17
  · subst b
    exact False.elim (EightBulkTenTail.returning_full_not_ten_tail k R hk h P hroot)
  · subst b
    exact False.elim (EightBulkElevenTail.returning_full_not_eleven_tail k R hk h P hroot)
  · subst b
    exact False.elim (EightBulkThirteenTail.returning_full_not_thirteen_tail k R hk h P hroot)
  · subst b
    exact False.elim (EightBulkFifteenTail.returning_full_not_fifteen_tail k R hk h P hroot)
  · subst b
    exact False.elim (EightBulkSixteenTail.returning_full_not_sixteen_tail k R hk h P hroot)
  · exact h17

/-- The complete eight-cell collar supplies a genuine preceding coefficient.
The conclusion identifies its actual prefix; it assumes no lower bound on
the free cap width and no shorter period for its rows. -/
theorem returning_full_nine_tail_has_seventeen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,0,1,1,4]) :
    ∃ Q, P=Q++[17] ∧ word 0++R 0=Q++[17,9,0,1,1,4] := by
  have hlen : (word 0).length=8 := by
    change (wordAt 0 0).length=8
    exact EightBulkWidth.wordAt_length 0 0
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,hlen,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨Q,b,hP⟩
  · exact False.elim (hPne hz)
  · rw [List.concat_eq_append] at hP
    have hs : word 0++R 0=Q++[b,9,0,1,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hb := returning_full_root_predecessor_seventeen k R hk h Q b hs
    subst b
    exact ⟨Q,hP,hs⟩

/-- A free-cap suffix gives the same full-source conclusion. The complete
bulk remains in the conclusion; the predecessor is not assumed to lie
inside the free cap. -/
theorem returning_cap_nine_tail_has_full_seventeen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[9,0,1,1,4]) :
    ∃ Q, word 0++R 0=Q++[17,9,0,1,1,4] := by
  have hs : word 0++R 0=(word 0++P)++[9,0,1,1,4] := by
    rw [hroot,List.append_assoc]
  obtain ⟨Q,_,hQ⟩ := returning_full_nine_tail_has_seventeen k R hk h (word 0++P) hs
  exact ⟨Q,hQ⟩

#print axioms returning_full_root_predecessor_seventeen
#print axioms returning_full_nine_tail_has_seventeen
#print axioms returning_cap_nine_tail_has_full_seventeen
end NeutralNineCap.EightBulkRootSeventeen
