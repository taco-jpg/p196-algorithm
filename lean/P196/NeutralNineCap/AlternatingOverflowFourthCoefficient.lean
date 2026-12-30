import P196.Foundations.LychrelDigitSums

/-! Exact fourth-coefficient arithmetic for one original flat/growing pair.
The two relaxed inputs are named by their actual reflected carries.
The growing outer coefficient is not used as an extra reflected port.
-/
namespace NeutralNineCap.AlternatingOverflowFourthCoefficient
open DecimalDigits FoldedDecimal OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def fourthStep (a x y u v : Nat) : Nat :=
  let d := (y+u)/10
  let c := (x+1)/10
  let b := (x+d)/10
  let A := 2*a+b-20
  let X := 2*x+1+d-10*(c+b)
  let Y := 2*y+c+u-10*((y+c)/10+d)
  let z := (X+(A+1)/10)/10
  let e := (Y+v)/10
  Y+X+z+e-10*((Y+z)/10+(X+e)/10)

/-- The fourth output coefficient uses the SAME original row and its
actual flat successor. The two incoming ports are original carries,
not independently chosen witnesses. -/
theorem actual_pair_fourth_step
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hL : 4≤L) (hhead : q 0=8) (hsecond : 10≤q 1)
    (hback : carry q (L-1)=1) (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1) :
    nextColumns (nextColumns q L) L 3 =
      fourthStep (q 1) (q 2) (q 3)
        (carry q (L-4)) (carry (nextColumns q L) (L-4)) := by
  let Q : Nat→Nat := nextColumns q L
  let R : Nat→Nat := nextColumns Q L
  let u := carry q (L-4)
  let v := carry Q (L-4)
  have hw : nextWidth q L=L := by simp only [nextWidth,hflat,ite_true]
  have hQ : Admissible L Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q L hAd
  have hg : carry Q L=1 := hgrow
  have hc1 : carry q 1=0 := by change (q 0+0)/10=0; rw [hhead]
  have ha := hAd.2.2.1 1 (by omega)
  have hc2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [hc1]
    omega
  have hc3 : carry q 3=(q 2+1)/10 := by
    change (q 2+carry q 2)/10=(q 2+1)/10
    rw [hc2]
  have hc4 : carry q 4=(q 3+(q 2+1)/10)/10 := by
    change (q 3+carry q 3)/10=(q 3+(q 2+1)/10)/10
    rw [hc3]
  have hs1 : L-1-1=L-2 := by omega
  have hs2 : L-1-2=L-3 := by omega
  have hs3 : L-1-3=L-4 := by omega
  have hd : carry q (L-3)=(q 3+u)/10 := by
    simpa only [hs3] using
      (folded_carry_transition q L 3 (by omega) hAd.2.2.2.1).2
  have hb : carry q (L-2)=(q 2+(q 3+u)/10)/10 := by
    simpa only [hs2,hd] using
      (folded_carry_transition q L 2 (by omega) hAd.2.2.2.1).2
  have hQ0 : Q 0=17 := by
    have he := next_column_no_overflow q L 0 hAd.1 hAd.2.2.2.1 hflat
    change Q 0+10*(carry q 1+carry q L)=2*q 0+0+carry q (L-1) at he
    rw [hc1,hflat,hhead,hback] at he
    omega
  have hQ1eq : Q 1+20=2*q 1+(q 2+(q 3+u)/10)/10 := by
    have he := next_column_no_overflow q L 1
      (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc1,hc2,hback,hs1,hb,
      Nat.add_zero,Nat.reduceMul] using he
  have hQ1 : Q 1=2*q 1+(q 2+(q 3+u)/10)/10-20 := by omega
  have hQ2eq : Q 2+10*((q 2+1)/10+(q 2+(q 3+u)/10)/10)=
      2*q 2+1+(q 3+u)/10 := by
    have he := next_column_no_overflow q L 2
      (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc2,hc3,hs2,hd,hb] using he
  have hQ2 : Q 2=2*q 2+1+(q 3+u)/10-
      10*((q 2+1)/10+(q 2+(q 3+u)/10)/10) := by omega
  have hQ3eq : Q 3+10*((q 3+(q 2+1)/10)/10+(q 3+u)/10)=
      2*q 3+(q 2+1)/10+u := by
    have he := next_column_no_overflow q L 3
      (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc3,hc4,hs3,hd] using he
  have hQ3 : Q 3=2*q 3+(q 2+1)/10+u-
      10*((q 3+(q 2+1)/10)/10+(q 3+u)/10) := by omega
  have hQc1 : carry Q 1=1 := by change (Q 0+0)/10=1; rw [hQ0]
  have hQc2 : carry Q 2=(Q 1+1)/10 := by
    change (Q 1+carry Q 1)/10=(Q 1+1)/10
    rw [hQc1]
  have hQc3 : carry Q 3=(Q 2+(Q 1+1)/10)/10 := by
    change (Q 2+carry Q 2)/10=(Q 2+(Q 1+1)/10)/10
    rw [hQc2]
  have hQc4 : carry Q 4=(Q 3+(Q 2+(Q 1+1)/10)/10)/10 := by
    change (Q 3+carry Q 3)/10=(Q 3+(Q 2+(Q 1+1)/10)/10)/10
    rw [hQc3]
  have he : carry Q (L-3)=(Q 3+v)/10 := by
    simpa only [hs3] using
      (folded_carry_transition Q L 3 (by omega) hQ.2.2.2.1).2
  have hf : carry Q (L-2)=(Q 2+(Q 3+v)/10)/10 := by
    simpa only [hs2,he] using
      (folded_carry_transition Q L 2 (by omega) hQ.2.2.2.1).2
  have hGrow3 : L-3+1=L-2 := by omega
  have hR3eq : R 3+
      10*((Q 3+(Q 2+(Q 1+1)/10)/10)/10+(Q 2+(Q 3+v)/10)/10)=
      Q 3+Q 2+(Q 2+(Q 1+1)/10)/10+(Q 3+v)/10 := by
    have ht := next_column_overflow_interior Q L 3
      (by omega) (by omega) hQ.2.2.2.1 hg
    simpa only [Nat.reduceAdd,Nat.reduceSub,hGrow3,hQc3,hQc4,he,hf] using ht
  have hR3 : R 3=Q 3+Q 2+(Q 2+(Q 1+1)/10)/10+(Q 3+v)/10-
      10*((Q 3+(Q 2+(Q 1+1)/10)/10)/10+(Q 2+(Q 3+v)/10)/10) := by omega
  change R 3=fourthStep (q 1) (q 2) (q 3) u v
  rw [hR3,hQ3,hQ2,hQ1]
  rfl

#print axioms actual_pair_fourth_step
end NeutralNineCap.AlternatingOverflowFourthCoefficient
