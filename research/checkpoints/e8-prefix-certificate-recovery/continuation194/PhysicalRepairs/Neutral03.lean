import P196.NeutralNineCap.AlternatingOverflowHeadRigidity

/-! The neutral leading cycle9/18 is incompatible with five actual
alternating clock values0,1,0,1,0. Only the first two physical
coefficients are used. Width1 is excluded by original center parity;
width2 is included. No orbit entry or returning cap is asserted. -/
namespace NeutralNineCap.AlternatingOverflowNeutralHeadExclusion

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowHeadRigidity

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem head_nine_width (L : Nat) (q : Nat→Nat)
    (hAd : Admissible L q) (hhead : q 0=9) : 2≤L := by
  by_cases h : 2≤L
  · exact h
  · have hL := hAd.1
    have hL1 : L=1 := by omega
    have hm := hAd.2.2.2.2 0 hL (by omega)
    rw [hhead] at hm
    omega

private theorem flat_nine_reverse_and_second
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hhead : q 0=9) (hflat : carry q L=0) :
    carry q (L-1)=0 ∧ q 1≤9 := by
  have hL := head_nine_width L q hAd hhead
  have hzero := (folded_carry_transition q L 0 hAd.1 hAd.2.2.2.1).2
  simp only [Nat.sub_zero,hhead,hflat] at hzero
  have hlast : carry q (L-1)=0 := by omega
  have hone := (folded_carry_transition q L 1 (by omega) hAd.2.2.2.1).2
  rw [hlast] at hone
  exact ⟨hlast,by omega⟩

/-- A flat9 source followed by growth and another flat can only have
second coefficient0 or4. The corresponding second coefficient after
two actual steps is8 or9. All reverse inlet bits remain actual carries. -/
theorem head_nine_pair_second_coefficients
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hhead : q 0=9) (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) (nextWidth q L)=1)
    (hflatNext : carry
      (nextColumns (nextColumns q L) (nextWidth q L))
      (nextWidth (nextColumns q L) (nextWidth q L))=0) :
    nextColumns (nextColumns q L) (nextWidth q L) 0=9 ∧
    (q 1=0 ∨ q 1=4) ∧
    (nextColumns (nextColumns q L) (nextWidth q L) 1=8 ∨
      nextColumns (nextColumns q L) (nextWidth q L) 1=9) := by
  have hp := three_clock_values_give_pair_head_law
    L q hAd hflat hgrow hflatNext
  have hwidth : nextWidth q L=L := by simp only [nextWidth,hflat,ite_true]
  rw [hwidth] at hgrow hflatNext hp ⊢
  let Q : Nat→Nat := nextColumns q L
  let R : Nat→Nat := nextColumns Q L
  have hgrowQ : carry Q L=1 := hgrow
  change R 0=9 ∧ (q 1=0 ∨ q 1=4) ∧ (R 1=8 ∨ R 1=9)
  have hL := head_nine_width L q hAd hhead
  obtain ⟨hlast,hsecond⟩ := flat_nine_reverse_and_second L q hAd hhead hflat
  have hQ : Admissible L Q := by
    simpa only [hwidth] using NormalizationBridge.admissible_next q L hAd
  have hR : Admissible (nextWidth Q L) R :=
    NormalizationBridge.admissible_next Q L hQ
  have hQhead : Q 0=18 := by
    have he := hp.2.2.1
    rw [hhead,hlast] at he
    exact he
  have hRhead : R 0=9 := by
    have he : R 0+9=2*q 0+carry q (L-1) := hp.2.2.2
    rw [hhead,hlast] at he
    omega
  have hRsecond : R 1≤9 :=
    (flat_nine_reverse_and_second (nextWidth Q L) R hR hRhead hflatNext).2
  have hsub : L-1-1=L-2 := by omega
  have hback : L-1+1=L := by omega
  have hc1 : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [hhead]
  have hc2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [hc1]
    omega
  have hflat1 := next_column_no_overflow q L 1 (by omega) hAd.2.2.2.1 hflat
  simp only [Nat.reduceAdd,hc1,hc2,hlast,hsub,
    Nat.add_zero,Nat.mul_zero] at hflat1
  have hQone : Q 1=2*q 1+carry q (L-2) := hflat1
  have hd := carry_bounded q L hAd.2.2.1 (L-2) (by omega)
  have hcQ1 : carry Q 1=1 := by
    change (Q 0+0)/10=1
    rw [hQhead]
  have hcQ2 := (folded_carry_transition Q L 1 (by omega) hQ.2.2.2.1).1
  simp only [Nat.reduceAdd,hcQ1] at hcQ2
  have hrevQ := (folded_carry_transition Q L 1 (by omega) hQ.2.2.2.1).2
  rw [hsub] at hrevQ
  have hf := carry_bounded Q L hQ.2.2.1 (L-2) (by omega)
  have he := carry_bounded Q L hQ.2.2.1 (L-1) (by omega)
  have htwo := carry_bounded Q L hQ.2.2.1 2 (by omega)
  have hgrowth1 := next_column_overflow_interior Q L 1
    (by decide) (by omega) hQ.2.2.2.1 hgrow
  simp only [Nat.reduceAdd,Nat.sub_self,hback,hQhead,hcQ1,hgrowQ] at hgrowth1
  have htwoCases : carry Q 2=0 ∨ carry Q 2=1 := by omega
  have heCases : carry Q (L-1)=0 ∨ carry Q (L-1)=1 := by omega
  have hsmall : (q 1=0 ∨ q 1=4) ∧ (R 1=8 ∨ R 1=9) := by
    change R 1+10*(carry Q 2+1)=Q 1+18+1+carry Q (L-1) at hgrowth1
    rcases htwoCases with htwoCases|htwoCases <;>
      rcases heCases with heCases|heCases <;> constructor <;> omega
  exact ⟨hRhead,hsmall⟩

/-- Five clock values suffice: the middle row would need its second
coefficient simultaneously in0/4 and8/9. There is no infinite-schedule
premise in this finite original-orbit obstruction. -/
theorem head_nine_cannot_support_five_alternating_clocks
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q) (hhead : q 0=9)
    (h0 : carry (iterPairs q L 0).2 (iterPairs q L 0).1=0)
    (h1 : carry (iterPairs q L 1).2 (iterPairs q L 1).1=1)
    (h2 : carry (iterPairs q L 2).2 (iterPairs q L 2).1=0)
    (h3 : carry (iterPairs q L 3).2 (iterPairs q L 3).1=1)
    (h4 : carry (iterPairs q L 4).2 (iterPairs q L 4).1=0) : False := by
  have hp := head_nine_pair_second_coefficients L q hAd hhead h0 h1 h2
  have hmiddle : (iterPairs q L 2).2 0=9 := hp.1
  have hm := head_nine_pair_second_coefficients
    (iterPairs q L 2).1 (iterPairs q L 2).2
    (CarryHistory.iterPairs_admissible q L 2 hAd) hmiddle h2 h3 h4
  have hl : (iterPairs q L 2).2 1=8 ∨ (iterPairs q L 2).2 1=9 := hp.2.2
  have hr : (iterPairs q L 2).2 1=0 ∨ (iterPairs q L 2).2 1=4 := hm.2.1
  omega

/-- Every actual history with indefinite0,1 alternation must start
with the physical leading pair8/17 and reverse inlet1. The earlier
9/18 alternative is removed by the finite second-coefficient theorem. -/
theorem infinite_alternation_initial_head_eight
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hflat : ∀ n,carry (iterPairs q L (2*n)).2 (iterPairs q L (2*n)).1=0)
    (hgrow : ∀ n,carry (iterPairs q L (2*n+1)).2 (iterPairs q L (2*n+1)).1=1) :
    q 0=8 ∧ nextColumns q L 0=17 ∧ carry q (L-1)=1 := by
  have h := iterPairs_alternation_forces_two_head_cycles L q hAd hflat hgrow 0
  rcases h with h|h
  · simpa only [Nat.mul_zero,Nat.zero_add,iterPairs] using h
  · have hnine : q 0=9 := h.1
    exact False.elim (head_nine_cannot_support_five_alternating_clocks
      L q hAd hnine (hflat 0) (hgrow 0) (hflat 1) (hgrow 1) (hflat 2))

#print axioms head_nine_pair_second_coefficients
#print axioms head_nine_cannot_support_five_alternating_clocks
#print axioms infinite_alternation_initial_head_eight

end NeutralNineCap.AlternatingOverflowNeutralHeadExclusion
