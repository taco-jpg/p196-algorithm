import P196.NeutralNineCap.AlternatingOverflowFiniteHeadWindow

/-! Exact second-coefficient transitions under finite original alternating
carry windows. All inlet bits are actual carries of the complete row. -/
namespace NeutralNineCap.AlternatingOverflowSecondCoefficient

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFiniteHeadWindow

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Necessary second-coordinate edge for a physical flat/growing pair
whose source and target have the forced reverse inlet1. -/
def SecondEdge (x z : Nat) : Prop :=
  (x=10 ∧ z=9) ∨
  (x=11 ∧ (z=10 ∨ z=11)) ∨
  (x=12 ∧ (z=12 ∨ z=13)) ∨
  (x=13 ∧ (z=14 ∨ z=15)) ∨
  (x=14 ∧ z=16) ∨
  (x=15 ∧ (z=9 ∨ z=10)) ∨
  (x=16 ∧ (z=11 ∨ z=12)) ∨
  (x=17 ∧ (z=13 ∨ z=14)) ∨
  (x=18 ∧ (z=15 ∨ z=16))

private theorem second_edge_of_arithmetic (x y z d e f : Nat)
    (hx : x≤18) (hd : d≤1) (hf : f≤1) (hz : 9≤z)
    (hback : 1=(x+d)/10)
    (hflat : y+10*(x/10+1)=2*x+d)
    (hgrow : z+10*((y+1)/10+1)=y+17+1+e)
    (hreverse : e=(y+f)/10) : SecondEdge x z := by
  have hxlo : 9≤x := by omega
  have hxCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  have hdCases : d=0 ∨ d=1 := by omega
  have hfCases : f=0 ∨ f=1 := by omega
  have hy : y=2*x+d-10*(x/10+1) := by omega
  rw [hy] at *
  rcases hxCases with h|h|h|h|h|h|h|h|h|h <;>
    rcases hdCases with hD|hD <;> rcases hfCases with hF|hF <;>
    subst x <;> subst d <;> subst f <;>
    simp only [Nat.reduceDiv,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] at * <;>
    unfold SecondEdge <;> omega

/-- This transition table is derived from complete-row addition, rather
than freely assigned reverse carry bits. -/
theorem actual_pair_second_edge
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hhead : q 0=8) (hback : carry q (L-1)=1)
    (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1)
    (hbackNext : carry (nextColumns (nextColumns q L) L)
      (nextWidth (nextColumns q L) L-1)=1) :
    SecondEdge (q 1) (nextColumns (nextColumns q L) L 1) := by
  have hL : 2≤L := by
    by_cases h : 2≤L
    · exact h
    · have hpos := hAd.1
      have hL1 : L=1 := by omega
      have hc : carry q (L-1)=0 := by rw [hL1]; rfl
      omega
  let Q : Nat→Nat := nextColumns q L
  let R : Nat→Nat := nextColumns Q L
  have hw : nextWidth q L=L := by simp only [nextWidth,hflat,ite_true]
  have hQ : Admissible L Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q L hAd
  have hR : Admissible (nextWidth Q L) R :=
    NormalizationBridge.admissible_next Q L hQ
  have hg : carry Q L=1 := hgrow
  have hwR : nextWidth Q L=L+1 := by
    simp only [nextWidth,hg,Nat.one_ne_zero,if_false]
  have hQzero : Q 0=17 := by
    have he := next_column_no_overflow q L 0 hAd.1 hAd.2.2.2.1 hflat
    have hc : carry q 1=0 := by change (q 0+0)/10=0; rw [hhead]
    change Q 0+10*(carry q 1+carry q L)=2*q 0+0+carry q (L-1) at he
    rw [hc,hflat,hhead,hback] at he
    omega
  have hc1 : carry q 1=0 := by change (q 0+0)/10=0; rw [hhead]
  have hc2 : carry q 2=(q 1)/10 := by
    change (q 1+carry q 1)/10=q 1/10
    rw [hc1,Nat.add_zero]
  have hs : L-1-1=L-2 := by omega
  have hd := carry_bounded q L hAd.2.2.1 (L-2) (by omega)
  have hx := hAd.2.2.1 1 (by omega)
  have hrev := (folded_carry_transition q L 1 (by omega) hAd.2.2.2.1).2
  rw [hs,hback] at hrev
  have hfirst := next_column_no_overflow q L 1 (by omega) hAd.2.2.2.1 hflat
  simp only [Nat.reduceAdd,hc1,hc2,hback,hs,Nat.add_zero] at hfirst
  have hQ1 : carry Q 1=1 := by change (Q 0+0)/10=1; rw [hQzero]
  have hQ2 : carry Q 2=(Q 1+1)/10 := by
    change (Q 1+carry Q 1)/10=(Q 1+1)/10
    rw [hQ1]
  have hf := carry_bounded Q L hQ.2.2.1 (L-2) (by omega)
  have hrevQ := (folded_carry_transition Q L 1 (by omega) hQ.2.2.2.1).2
  rw [hs] at hrevQ
  have hsecond := next_column_overflow_interior Q L 1
    (by decide) (by omega) hQ.2.2.2.1 hg
  have hs1 : L-1+1=L := by omega
  simp only [Nat.reduceAdd,Nat.sub_self,hs1,hQzero,hQ1,hQ2,hg] at hsecond
  have hRb := carry_bounded R (nextWidth Q L) hR.2.2.1
    (nextWidth Q L-2) (by omega)
  have hrevR := (folded_carry_transition R (nextWidth Q L) 1
    (by omega) hR.2.2.2.1).2
  have hsR : nextWidth Q L-1-1=nextWidth Q L-2 := by omega
  rw [hsR] at hrevR
  have hRb1 : carry R (nextWidth Q L-1)=1 := hbackNext
  rw [hRb1] at hrevR
  change SecondEdge (q 1) (R 1)
  change Q 1+10*(q 1/10+1)=2*q 1+carry q (L-2) at hfirst
  change R 1+10*((Q 1+1)/10+1)=Q 1+17+1+carry Q (L-1) at hsecond
  have hz : 9≤R 1 := by omega
  exact second_edge_of_arithmetic (q 1) (Q 1) (R 1)
    (carry q (L-2)) (carry Q (L-1)) (carry Q (L-2))
    hx hd hf hz hrev hfirst hsecond hrevQ

/-- Eleven consecutive original clock values already enforce the
second-coordinate edge. The two nine-clock windows overlap exactly. -/
theorem eleven_clocks_force_second_edge
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,i<11→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2) :
    SecondEdge (q 1) ((iterPairs q L 2).2 1) := by
  have h0 := nine_clock_values_force_initial_pair L q hAd
    (hclock 0 (by decide)) (hclock 1 (by decide)) (hclock 2 (by decide))
    (hclock 3 (by decide)) (hclock 4 (by decide)) (hclock 5 (by decide))
    (hclock 6 (by decide)) (hclock 7 (by decide)) (hclock 8 (by decide))
  have h2 := nine_clock_values_force_initial_pair
    (iterPairs q L 2).1 (iterPairs q L 2).2
    (CarryHistory.iterPairs_admissible q L 2 hAd)
    (hclock 2 (by decide)) (hclock 3 (by decide)) (hclock 4 (by decide))
    (hclock 5 (by decide)) (hclock 6 (by decide)) (hclock 7 (by decide))
    (hclock 8 (by decide)) (hclock 9 (by decide)) (hclock 10 (by decide))
  have hf : carry q L=0 := hclock 0 (by decide)
  have hw : nextWidth q L=L := by simp only [nextWidth,hf,ite_true]
  have hg : carry (nextColumns q L) L=1 := by
    simpa only [iterPairs,hw] using hclock 1 (by decide)
  have hb : carry (nextColumns (nextColumns q L) L)
      (nextWidth (nextColumns q L) L-1)=1 := by
    simpa only [iterPairs,hw] using h2.2.2
  have he := actual_pair_second_edge L q hAd h0.1 h0.2.2 hf hg hb
  simpa only [iterPairs,hw] using he

#print axioms actual_pair_second_edge
#print axioms eleven_clocks_force_second_edge
end NeutralNineCap.AlternatingOverflowSecondCoefficient
