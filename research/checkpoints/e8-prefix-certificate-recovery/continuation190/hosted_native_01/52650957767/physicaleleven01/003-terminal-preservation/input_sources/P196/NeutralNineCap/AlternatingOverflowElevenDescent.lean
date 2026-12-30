import P196.NeutralNineCap.AlternatingOverflowSecondCoefficient

/-! A persistent physical second-coordinate11 edge forces strict
decrease of the third coefficient under the actual alternating clock. -/
namespace NeutralNineCap.AlternatingOverflowElevenDescent

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowSecondCoefficient

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem scalar_third_descent (x y z d g : Nat)
    (hx : x≤18) (hd : d≤1) (hg : g≤1)
    (hback : 1=(x+d)/10)
    (hflat : y+10*((x+1)/10+1)=2*x+1+d)
    (hnext : z+10*(y/10)=y+3+(y+g)/10) : z<x := by
  have hlo : 9≤x := by omega
  have hxs : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  have hds : d=0 ∨ d=1 := by omega
  have hgs : g=0 ∨ g=1 := by omega
  have hy : y=2*x+1+d-10*((x+1)/10+1) := by omega
  rw [hy] at *
  rcases hxs with h|h|h|h|h|h|h|h|h|h <;>
    rcases hds with hD|hD <;> rcases hgs with hG|hG <;>
    subst x <;> subst d <;> subst g <;>
    simp only [Nat.reduceDiv,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] at * <;>
    omega

/-- A real flat/growing pair preserving second coefficient11 strictly
decreases the third coefficient. Every reverse bit is an actual carry. -/
theorem actual_eleven_pair_third_descent
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hhead : q 0=8) (hsecond : q 1=11)
    (hback : carry q (L-1)=1) (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1)
    (hsecondNext : nextColumns (nextColumns q L) L 1=11) :
    nextColumns (nextColumns q L) L 2<q 2 := by
  have hL2 : 2≤L := by
    by_cases h : 2≤L
    · exact h
    · have hpos := hAd.1
      have hL1 : L=1 := by omega
      have hc : carry q (L-1)=0 := by rw [hL1]; rfl
      omega
  have hL : 3≤L := by
    by_cases h : 3≤L
    · exact h
    · have hLtwo : L=2 := by omega
      have hs := hAd.2.2.2.1 0 hAd.1
      have he : q 0=q 1 := by
        simpa only [hLtwo,Nat.sub_zero,Nat.reduceSub] using hs
      omega
  let Q : Nat→Nat := nextColumns q L
  let R : Nat→Nat := nextColumns Q L
  have hw : nextWidth q L=L := by simp only [nextWidth,hflat,ite_true]
  have hQ : Admissible L Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q L hAd
  have hg : carry Q L=1 := hgrow
  have hc1 : carry q 1=0 := by change (q 0+0)/10=0; rw [hhead]
  have hc2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [hc1,hsecond]
  have hQ0 : Q 0=17 := by
    have he := next_column_no_overflow q L 0 hAd.1 hAd.2.2.2.1 hflat
    change Q 0+10*(carry q 1+carry q L)=2*q 0+0+carry q (L-1) at he
    rw [hc1,hflat,hhead,hback] at he
    omega
  have hs1 : L-1-1=L-2 := by omega
  have hd2 := carry_bounded q L hAd.2.2.1 (L-2) (by omega)
  have he1 := next_column_no_overflow q L 1 (by omega) hAd.2.2.2.1 hflat
  simp only [Nat.reduceAdd,hc1,hc2,hback,hs1,hsecond] at he1
  change Q 1+10*(1+1)=2*11+0+carry q (L-2) at he1
  have hQ1range : 2≤Q 1 ∧ Q 1≤3 := by omega
  have hcQ1 : carry Q 1=1 := by change (Q 0+0)/10=1; rw [hQ0]
  have hcQ2def : carry Q 2=(Q 1+1)/10 := by
    change (Q 1+carry Q 1)/10=(Q 1+1)/10
    rw [hcQ1]
  have hcQ2 : carry Q 2=0 := by omega
  have hf2 := carry_bounded Q L hQ.2.2.1 (L-2) (by omega)
  have hrevQ1 := (folded_carry_transition Q L 1 (by omega) hQ.2.2.2.1).2
  rw [hs1] at hrevQ1
  have heQ : carry Q (L-1)=0 := by omega
  have heGrow1 := next_column_overflow_interior Q L 1
    (by decide) (by omega) hQ.2.2.2.1 hg
  have hsBack1 : L-1+1=L := by omega
  simp only [Nat.reduceAdd,Nat.sub_self,hsBack1,hg,hcQ1,hcQ2,hQ0,heQ] at heGrow1
  have hR1 : R 1=11 := hsecondNext
  change R 1+10*(0+1)=Q 1+17+1+0 at heGrow1
  have hQ1 : Q 1=3 := by omega
  have hd2one : carry q (L-2)=1 := by omega
  have hs2 : L-1-2=L-3 := by omega
  have hd3 := carry_bounded q L hAd.2.2.1 (L-3) (by omega)
  have hx := hAd.2.2.1 2 (by omega)
  have hrev2 := (folded_carry_transition q L 2 (by omega) hAd.2.2.2.1).2
  rw [hs2,hd2one] at hrev2
  have hc3 : carry q 3=(q 2+1)/10 := by
    change (q 2+carry q 2)/10=(q 2+1)/10
    rw [hc2]
  have he2 := next_column_no_overflow q L 2 (by omega) hAd.2.2.2.1 hflat
  simp only [Nat.reduceAdd,hc3,hc2,hd2one,hs2] at he2
  change Q 2+10*((q 2+1)/10+1)=2*q 2+1+carry q (L-3) at he2
  have hcQ3 : carry Q 3=Q 2/10 := by
    change (Q 2+carry Q 2)/10=Q 2/10
    rw [hcQ2,Nat.add_zero]
  have hg3 := carry_bounded Q L hQ.2.2.1 (L-3) (by omega)
  have hrevQ2 := (folded_carry_transition Q L 2 (by omega) hQ.2.2.2.1).2
  rw [hs2] at hrevQ2
  have heGrow2 := next_column_overflow_interior Q L 2
    (by decide) (by omega) hQ.2.2.2.1 hg
  have hsBack2 : L-2+1=L-1 := by omega
  simp only [Nat.reduceAdd,Nat.reduceSub,hsBack2,hcQ3,hcQ2,hQ1,heQ] at heGrow2
  change R 2+10*(Q 2/10+0)=Q 2+3+0+carry Q (L-2) at heGrow2
  rw [hrevQ2] at heGrow2
  have heGrow2' : R 2+10*(Q 2/10)=Q 2+3+(Q 2+carry Q (L-3))/10 := by
    simpa only [Nat.add_zero] using heGrow2
  exact scalar_third_descent (q 2) (Q 2) (R 2)
    (carry q (L-3)) (carry Q (L-3)) hx hd3 hg3 hrev2 he2 heGrow2'

#print axioms actual_eleven_pair_third_descent
end NeutralNineCap.AlternatingOverflowElevenDescent
