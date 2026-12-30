import P196.NeutralNineCap.AlternatingOverflowNeutralHeadExclusion

/-! Finite necessary head conditions for the exact original overflow
clock. Seven consecutive clock values0,1,0,1,0,1,0 force head8.
Nine consecutive alternating values additionally force the next head17
and actual reverse inlet1. No indefinite clock or actual196 entry is
assumed or established. -/
namespace NeutralNineCap.AlternatingOverflowFiniteHeadWindow

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowHeadRigidity
open NeutralNineCap.AlternatingOverflowNeutralHeadExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- An admissible original row with seven actual alternating clock
values has head8. All intermediate rows are the canonical iterPairs
successors, including their changing widths. -/
theorem seven_clock_values_force_head_eight
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (h0 : carry (iterPairs q L 0).2 (iterPairs q L 0).1=0)
    (h1 : carry (iterPairs q L 1).2 (iterPairs q L 1).1=1)
    (h2 : carry (iterPairs q L 2).2 (iterPairs q L 2).1=0)
    (h3 : carry (iterPairs q L 3).2 (iterPairs q L 3).1=1)
    (h4 : carry (iterPairs q L 4).2 (iterPairs q L 4).1=0)
    (h5 : carry (iterPairs q L 5).2 (iterPairs q L 5).1=1)
    (h6 : carry (iterPairs q L 6).2 (iterPairs q L 6).1=0) :
    q 0=8 := by
  have p0 := three_clock_values_give_pair_head_law
    L q hAd h0 h1 h2
  have p2 := three_clock_values_give_pair_head_law
    (iterPairs q L 2).1 (iterPairs q L 2).2
    (CarryHistory.iterPairs_admissible q L 2 hAd) h2 h3 h4
  have p4 := three_clock_values_give_pair_head_law
    (iterPairs q L 4).1 (iterPairs q L 4).2
    (CarryHistory.iterPairs_admissible q L 4 hAd) h4 h5 h6
  have e0 : (iterPairs q L 2).2 0+9=
      2*q 0+carry q (L-1) := p0.2.2.2
  have e2 : (iterPairs q L 4).2 0+9=
      2*(iterPairs q L 2).2 0+
        carry (iterPairs q L 2).2 ((iterPairs q L 2).1-1) := p2.2.2.2
  have e4 : (iterPairs q L 6).2 0+9=
      2*(iterPairs q L 4).2 0+
        carry (iterPairs q L 4).2 ((iterPairs q L 4).1-1) := p4.2.2.2
  have b0 : carry q (L-1)≤1 := p0.2.1
  have b2 : carry (iterPairs q L 2).2 ((iterPairs q L 2).1-1)≤1 := p2.2.1
  have b4 : carry (iterPairs q L 4).2 ((iterPairs q L 4).1-1)≤1 := p4.2.1
  have hp6 : 0<(iterPairs q L 6).2 0 :=
    (CarryHistory.iterPairs_admissible q L 6 hAd).2.1
  have hlo : 8≤q 0 := by omega
  have hhi : q 0≤9 := p0.1
  have hne : q 0≠9 := by
    intro hnine
    exact head_nine_cannot_support_five_alternating_clocks
      L q hAd hnine h0 h1 h2 h3 h4
  omega

/-- Nine actual alternating clock values force the first physical
head pair8/17 and the actual reverse inlet1. This conclusion uses only
a finite original orbit window. -/
theorem nine_clock_values_force_initial_pair
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (h0 : carry (iterPairs q L 0).2 (iterPairs q L 0).1=0)
    (h1 : carry (iterPairs q L 1).2 (iterPairs q L 1).1=1)
    (h2 : carry (iterPairs q L 2).2 (iterPairs q L 2).1=0)
    (h3 : carry (iterPairs q L 3).2 (iterPairs q L 3).1=1)
    (h4 : carry (iterPairs q L 4).2 (iterPairs q L 4).1=0)
    (h5 : carry (iterPairs q L 5).2 (iterPairs q L 5).1=1)
    (h6 : carry (iterPairs q L 6).2 (iterPairs q L 6).1=0)
    (h7 : carry (iterPairs q L 7).2 (iterPairs q L 7).1=1)
    (h8 : carry (iterPairs q L 8).2 (iterPairs q L 8).1=0) :
    q 0=8 ∧ nextColumns q L 0=17 ∧ carry q (L-1)=1 := by
  have hfirst := seven_clock_values_force_head_eight
    L q hAd h0 h1 h2 h3 h4 h5 h6
  have hnext : (iterPairs q L 2).2 0=8 :=
    seven_clock_values_force_head_eight
      (iterPairs q L 2).1 (iterPairs q L 2).2
      (CarryHistory.iterPairs_admissible q L 2 hAd) h2 h3 h4 h5 h6 h7 h8
  have hp := three_clock_values_give_pair_head_law L q hAd h0 h1 h2
  have he : (iterPairs q L 2).2 0+9=
      2*q 0+carry q (L-1) := hp.2.2.2
  have hreverse : carry q (L-1)=1 := by omega
  have hforward : nextColumns q L 0=17 := by
    have hvalue : nextColumns q L 0=2*q 0+carry q (L-1) := hp.2.2.1
    omega
  exact ⟨hfirst,hforward,hreverse⟩

#print axioms seven_clock_values_force_head_eight
#print axioms nine_clock_values_force_initial_pair

end NeutralNineCap.AlternatingOverflowFiniteHeadWindow
