import P196.NeutralNineCap.AlternatingOverflowSecondCoefficient

/-! Exact two-coordinate arithmetic for an actual flat/growing pair.
The two innermost ports below are the original carries of the source
and its actual flat successor, at the same reflected column boundary. -/
namespace NeutralNineCap.AlternatingOverflowJointStep
open DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def jointStep (a x u v : Nat) : Nat×Nat :=
  let d := (x+u)/10
  let A := 2*a+d-20
  let B := (A+1)/10
  let y := 2*x+1+u-10*((x+1)/10+d)
  let f := (y+v)/10
  let e := (A+f)/10
  (A+18+e-10*(B+1), y+A+B+f-10*((y+B)/10+e))

/-- With a physical second coordinate at least10, the next pair of
second/third coefficients is exactly jointStep at the two actual
reflected carries. No free-port choice or return assumption appears. -/
theorem actual_pair_joint_step
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hhead : q 0=8) (hsecond : 10≤q 1)
    (hback : carry q (L-1)=1) (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1) :
    (nextColumns (nextColumns q L) L 1,
      nextColumns (nextColumns q L) L 2) =
      jointStep (q 1) (q 2) (carry q (L-3))
        (carry (nextColumns q L) (L-3)) := by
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
  let d := carry q (L-2)
  let u := carry q (L-3)
  let v := carry Q (L-3)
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
  have hQ0 : Q 0=17 := by
    have he := next_column_no_overflow q L 0 hAd.1 hAd.2.2.2.1 hflat
    change Q 0+10*(carry q 1+carry q L)=2*q 0+0+carry q (L-1) at he
    rw [hc1,hflat,hhead,hback] at he
    omega
  have hs1 : L-1-1=L-2 := by omega
  have hs2 : L-1-2=L-3 := by omega
  have hsGrow1 : L-1+1=L := by omega
  have hsGrow2 : L-2+1=L-1 := by omega
  have hd : d=(q 2+u)/10 := by
    have he := (folded_carry_transition q L 2
      (by omega) hAd.2.2.2.1).2
    simpa only [hs2] using he
  have hQ1eq : Q 1+20=2*q 1+d := by
    have he := next_column_no_overflow q L 1
      (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc1,hc2,hback,hs1,
      Nat.add_zero,Nat.reduceMul] using he
  have hQ1 : Q 1=2*q 1+d-20 := by omega
  have hQc1 : carry Q 1=1 := by change (Q 0+0)/10=1; rw [hQ0]
  have hQc2 : carry Q 2=(Q 1+1)/10 := by
    change (Q 1+carry Q 1)/10=(Q 1+1)/10
    rw [hQc1]
  have hQc3 : carry Q 3=(Q 2+(Q 1+1)/10)/10 := by
    change (Q 2+carry Q 2)/10=(Q 2+(Q 1+1)/10)/10
    rw [hQc2]
  have hc3 : carry q 3=(q 2+1)/10 := by
    change (q 2+carry q 2)/10=(q 2+1)/10
    rw [hc2]
  have hQ2eq : Q 2+10*((q 2+1)/10+d)=2*q 2+1+u := by
    have he := next_column_no_overflow q L 2
      (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc2,hc3,hs2] using he
  have hQ2 : Q 2=2*q 2+1+u-10*((q 2+1)/10+d) := by omega
  have hf : carry Q (L-2)=(Q 2+v)/10 := by
    simpa only [hs2] using
      (folded_carry_transition Q L 2 (by omega) hQ.2.2.2.1).2
  have he : carry Q (L-1)=(Q 1+(Q 2+v)/10)/10 := by
    have ht := (folded_carry_transition Q L 1 (by omega) hQ.2.2.2.1).2
    simpa only [hs1,hf] using ht
  have hR1eq :
      R 1+10*((Q 1+1)/10+1)=Q 1+18+(Q 1+(Q 2+v)/10)/10 := by
    have ht := next_column_overflow_interior Q L 1
      (by omega) (by omega) hQ.2.2.2.1 hg
    simpa only [Nat.reduceAdd,Nat.sub_self,hsGrow1,hQ0,hQc1,hQc2,
      hg,he,Nat.add_assoc] using ht
  have hR1 :
      R 1=Q 1+18+(Q 1+(Q 2+v)/10)/10-10*((Q 1+1)/10+1) := by omega
  have hR2eq :
      R 2+10*((Q 2+(Q 1+1)/10)/10+(Q 1+(Q 2+v)/10)/10)=
        Q 2+Q 1+(Q 1+1)/10+(Q 2+v)/10 := by
    have ht := next_column_overflow_interior Q L 2
      (by omega) (by omega) hQ.2.2.2.1 hg
    simpa only [Nat.reduceAdd,Nat.reduceSub,hsGrow2,hQc2,hQc3,he,hf] using ht
  have hR2 :
      R 2=Q 2+Q 1+(Q 1+1)/10+(Q 2+v)/10-
        10*((Q 2+(Q 1+1)/10)/10+(Q 1+(Q 2+v)/10)/10) := by omega
  change (R 1,R 2)=jointStep (q 1) (q 2) u v
  rw [hR1,hR2,hQ1,hQ2,hd]
  rfl

#print axioms actual_pair_joint_step
end NeutralNineCap.AlternatingOverflowJointStep
