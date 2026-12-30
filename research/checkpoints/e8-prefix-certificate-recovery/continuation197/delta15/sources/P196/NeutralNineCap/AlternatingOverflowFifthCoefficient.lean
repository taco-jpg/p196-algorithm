import P196.NeutralNineCap.AlternatingOverflowFourthCoefficient

/-! Exact fifth-coordinate lift of an original flat/growing pair.
The fourth-coordinate ports are induced by the actual fifth coefficient
and the two actual deeper reflected carries. No outer trajectory, graph
liveness, uniform stock or independent fourth-port choice is assumed. -/
namespace NeutralNineCap.AlternatingOverflowFifthCoefficient
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFourthCoefficient
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def flatFifth (x y z u : Nat) : Nat :=
  let c := (x+1)/10
  let p := (y+c)/10
  2*z+p+u-10*((z+p)/10+(z+u)/10)

def fifthStep (a x y z u v : Nat) : Nat :=
  let d4 := (z+u)/10
  let d3 := (y+d4)/10
  let d2 := (x+d3)/10
  let c := (x+1)/10
  let p := (y+c)/10
  let A := 2*a+d2-20
  let X := 2*x+1+d3-10*(c+d2)
  let Y := 2*y+c+d4-10*(p+d3)
  let Z := flatFifth x y z u
  let C := (X+(A+1)/10)/10
  let D := (Y+C)/10
  let e4 := (Z+v)/10
  Z+Y+D+e4-10*((Z+D)/10+(Y+e4)/10)

private theorem actual_fifth_pair_values
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hL : 5≤L) (hhead : q 0=8) (hsecond : 10≤q 1)
    (hback : carry q (L-1)=1) (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1) :
    let Q := nextColumns q L
    let u := carry q (L-5)
    let v := carry Q (L-5)
    Q 4=flatFifth (q 2) (q 3) (q 4) u ∧
      nextColumns Q L 4=fifthStep (q 1) (q 2) (q 3) (q 4) u v := by
  let Q : Nat→Nat := nextColumns q L
  let R : Nat→Nat := nextColumns Q L
  let u := carry q (L-4)
  let v := carry Q (L-4)
  let w := carry q (L-5)
  let z := carry Q (L-5)
  have hw : nextWidth q L=L := by simp only [nextWidth,hflat,ite_true]
  have hQ : Admissible L Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q L hAd
  have hg : carry Q L=1 := hgrow
  have hc1 : carry q 1=0 := by change (q 0+0)/10=0;rw [hhead]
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
  have hc5 : carry q 5=(q 4+(q 3+(q 2+1)/10)/10)/10 := by
    change (q 4+carry q 4)/10=(q 4+(q 3+(q 2+1)/10)/10)/10
    rw [hc4]
  have hs1 : L-1-1=L-2 := by omega
  have hs2 : L-1-2=L-3 := by omega
  have hs3 : L-1-3=L-4 := by omega
  have hs4 : L-1-4=L-5 := by omega
  have hu : u=(q 4+w)/10 := by
    simpa only [hs4] using
      (folded_carry_transition q L 4 (by omega) hAd.2.2.2.1).2
  have hd : carry q (L-3)=(q 3+u)/10 := by
    simpa only [hs3] using
      (folded_carry_transition q L 3 (by omega) hAd.2.2.2.1).2
  have hb : carry q (L-2)=(q 2+(q 3+u)/10)/10 := by
    simpa only [hs2,hd] using
      (folded_carry_transition q L 2 (by omega) hAd.2.2.2.1).2
  have hQ0 : Q 0=17 := by
    have he:=next_column_no_overflow q L 0 hAd.1 hAd.2.2.2.1 hflat
    change Q 0+10*(carry q 1+carry q L)=2*q 0+0+carry q (L-1) at he
    rw [hc1,hflat,hhead,hback] at he
    omega
  have hQ1eq : Q 1+20=2*q 1+(q 2+(q 3+u)/10)/10 := by
    have he:=next_column_no_overflow q L 1 (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc1,hc2,hback,hs1,hb,
      Nat.add_zero,Nat.reduceMul] using he
  have hQ1 : Q 1=2*q 1+(q 2+(q 3+u)/10)/10-20 := by omega
  have hQ2eq : Q 2+10*((q 2+1)/10+(q 2+(q 3+u)/10)/10)=
      2*q 2+1+(q 3+u)/10 := by
    have he:=next_column_no_overflow q L 2 (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc2,hc3,hs2,hd,hb] using he
  have hQ2 : Q 2=2*q 2+1+(q 3+u)/10-
      10*((q 2+1)/10+(q 2+(q 3+u)/10)/10) := by omega
  have hQ3eq : Q 3+10*((q 3+(q 2+1)/10)/10+(q 3+u)/10)=
      2*q 3+(q 2+1)/10+u := by
    have he:=next_column_no_overflow q L 3 (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc3,hc4,hs3,hd] using he
  have hQ3 : Q 3=2*q 3+(q 2+1)/10+u-
      10*((q 3+(q 2+1)/10)/10+(q 3+u)/10) := by omega
  have hQ4eq : Q 4+
      10*((q 4+(q 3+(q 2+1)/10)/10)/10+u)=
      2*q 4+(q 3+(q 2+1)/10)/10+w := by
    have he:=next_column_no_overflow q L 4 (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc4,hc5,hs4] using he
  have hQ4 : Q 4=flatFifth (q 2) (q 3) (q 4) w := by
    rw [hu] at hQ4eq
    unfold flatFifth
    omega
  have hQc1 : carry Q 1=1 := by change (Q 0+0)/10=1;rw [hQ0]
  have hQc2 : carry Q 2=(Q 1+1)/10 := by
    change (Q 1+carry Q 1)/10=(Q 1+1)/10
    rw [hQc1]
  have hQc3 : carry Q 3=(Q 2+(Q 1+1)/10)/10 := by
    change (Q 2+carry Q 2)/10=(Q 2+(Q 1+1)/10)/10
    rw [hQc2]
  have hQc4 : carry Q 4=(Q 3+(Q 2+(Q 1+1)/10)/10)/10 := by
    change (Q 3+carry Q 3)/10=(Q 3+(Q 2+(Q 1+1)/10)/10)/10
    rw [hQc3]
  have hQc5 : carry Q 5=(Q 4+(Q 3+(Q 2+(Q 1+1)/10)/10)/10)/10 := by
    change (Q 4+carry Q 4)/10=
      (Q 4+(Q 3+(Q 2+(Q 1+1)/10)/10)/10)/10
    rw [hQc4]
  have hv : v=(Q 4+z)/10 := by
    simpa only [hs4] using
      (folded_carry_transition Q L 4 (by omega) hQ.2.2.2.1).2
  have he : carry Q (L-3)=(Q 3+v)/10 := by
    simpa only [hs3] using
      (folded_carry_transition Q L 3 (by omega) hQ.2.2.2.1).2
  have hGrow4 : L-4+1=L-3 := by omega
  have hR4eq : R 4+
      10*((Q 4+(Q 3+(Q 2+(Q 1+1)/10)/10)/10)/10+(Q 3+v)/10)=
      Q 4+Q 3+(Q 3+(Q 2+(Q 1+1)/10)/10)/10+v := by
    have ht:=next_column_overflow_interior Q L 4
      (by omega) (by omega) hQ.2.2.2.1 hg
    simpa only [Nat.reduceAdd,Nat.reduceSub,hGrow4,hQc4,hQc5,he] using ht
  have hR4 : R 4=Q 4+Q 3+(Q 3+(Q 2+(Q 1+1)/10)/10)/10+v-
      10*((Q 4+(Q 3+(Q 2+(Q 1+1)/10)/10)/10)/10+(Q 3+v)/10) := by omega
  change Q 4=flatFifth (q 2) (q 3) (q 4) w ∧
    R 4=fifthStep (q 1) (q 2) (q 3) (q 4) w z
  refine ⟨hQ4,?_⟩
  rw [hR4,hv,hQ4,hQ3,hQ2,hQ1,hu]
  rfl

/-- The actual fifth lift names both deeper original ports, derives
the fourth ports from them, and retains the original fourth output.
The width is the source width: the first step is flat and the second
grows. The growing equation uses L-4+1=L-3 for its outer reverse carry. -/
theorem actual_pair_fifth_lift
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hL : 5≤L) (hhead : q 0=8) (hsecond : 10≤q 1)
    (hback : carry q (L-1)=1) (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1) :
    let Q := nextColumns q L
    let u := carry q (L-5)
    let v := carry Q (L-5)
    carry q (L-4)=(q 4+u)/10 ∧
    carry Q (L-4)=(Q 4+v)/10 ∧
    Q 4=flatFifth (q 2) (q 3) (q 4) u ∧
    nextColumns Q L 3=fourthStep (q 1) (q 2) (q 3)
      ((q 4+u)/10) ((Q 4+v)/10) ∧
    nextColumns Q L 4=fifthStep (q 1) (q 2) (q 3) (q 4) u v := by
  let Q : Nat→Nat := nextColumns q L
  let u := carry q (L-5)
  let v := carry Q (L-5)
  have hw : nextWidth q L=L := by simp only [nextWidth,hflat,ite_true]
  have hQ : Admissible L Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q L hAd
  have hs : L-1-4=L-5 := by omega
  have hu4 : carry q (L-4)=(q 4+u)/10 := by
    simpa only [hs] using
      (folded_carry_transition q L 4 (by omega) hAd.2.2.2.1).2
  have hv4 : carry Q (L-4)=(Q 4+v)/10 := by
    simpa only [hs] using
      (folded_carry_transition Q L 4 (by omega) hQ.2.2.2.1).2
  have hfour : nextColumns Q L 3=fourthStep (q 1) (q 2) (q 3)
      ((q 4+u)/10) ((Q 4+v)/10) := by
    have h:=actual_pair_fourth_step L q hAd (by omega)
      hhead hsecond hback hflat hgrow
    change nextColumns Q L 3=fourthStep (q 1) (q 2) (q 3)
      (carry q (L-4)) (carry Q (L-4)) at h
    simpa only [hu4,hv4] using h
  have hvalues:=actual_fifth_pair_values L q hAd hL
    hhead hsecond hback hflat hgrow
  exact ⟨hu4,hv4,hvalues.1,hfour,hvalues.2⟩

#print axioms actual_pair_fifth_lift
end NeutralNineCap.AlternatingOverflowFifthCoefficient
