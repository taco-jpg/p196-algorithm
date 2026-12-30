import P196.NeutralNineCap.AlternatingOverflowSecondCoefficient

/-! The original fixed second coefficient12 forces strict increase of
the third coefficient. Every inlet is the carry of the SAME whole row. -/
namespace NeutralNineCap.AlternatingOverflowTwelveThirdIncrease
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowFiniteHeadWindow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem third_increases_of_arithmetic
    (x y z u v : Nat) (hu : u≤1) (hv : v≤1)
    (hback : 0=(x+u)/10)
    (hflat : y+10*((x+1)/10)=2*x+1+u)
    (hgrow : z+10*(y/10)=y+4+(y+v)/10) :
    x≤9 ∧ x<z := by
  have hx : x≤9 := by omega
  refine ⟨hx,?_⟩
  by_cases hx9 : x=9
  · have hu0 : u=0 := by omega
    have hy9 : y=9 := by omega
    omega
  · have hx8 : x≤8 := by omega
    have hdivx : (x+1)/10=0 := by omega
    have hy : y=2*x+1+u := by omega
    have hy18 : y≤18 := by omega
    by_cases hy10 : y<10
    · have hdivy : y/10=0 := by omega
      omega
    · have hdivy : y/10=1 := by omega
      have hdivv : (y+v)/10=1 := by omega
      omega

/-- A physical flat/growing pair whose second coefficient returns to12
has source reverse port0, intermediate second coefficient4, and a
strictly larger third coefficient. No returning exterior is assumed. -/
theorem actual_pair_twelve_raises_third
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hhead : q 0=8) (hback : carry q (L-1)=1)
    (hflat : carry q L=0)
    (hgrow : carry (nextColumns q L) L=1)
    (hsecond : q 1=12)
    (hsecondNext : nextColumns (nextColumns q L) L 1=12) :
    carry q (L-2)=0 ∧ nextColumns q L 1=4 ∧
      q 2≤9 ∧ q 2<nextColumns (nextColumns q L) L 2 := by
  have hL : 3≤L := by
    have hpos := hAd.1
    by_cases hlarge : 3≤L
    · exact hlarge
    · have hcases : L=1 ∨ L=2 := by omega
      rcases hcases with hL1|hL2
      · have hz : carry q (L-1)=0 := by rw [hL1]; rfl
        omega
      · have hs := hAd.2.2.2.1 0 hpos
        have he : q 0=q 1 := by
          simpa only [hL2,Nat.sub_zero,Nat.reduceSub] using hs
        omega
  let Q : Nat→Nat := nextColumns q L
  let R : Nat→Nat := nextColumns Q L
  have hw : nextWidth q L=L := by
    simp only [nextWidth,hflat,ite_true]
  have hQ : Admissible L Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q L hAd
  have hg : carry Q L=1 := hgrow
  have hc1 : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [hhead]
  have hc2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [hsecond,hc1]
  have hQzero : Q 0=17 := by
    have he := next_column_no_overflow q L 0 hAd.1 hAd.2.2.2.1 hflat
    change Q 0+10*(carry q 1+carry q L)=2*q 0+0+carry q (L-1) at he
    rw [hc1,hflat,hhead,hback] at he
    omega
  have hs1 : L-1-1=L-2 := by omega
  have hd := carry_bounded q L hAd.2.2.1 (L-2) (by omega)
  have hfirst : Q 1+20=24+carry q (L-2) := by
    have he := next_column_no_overflow q L 1 (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc1,hc2,hback,hs1,hsecond,
      Nat.add_zero,Nat.reduceMul] using he
  have hQoneBound : Q 1≤5 := by omega
  have hQc1 : carry Q 1=1 := by
    change (Q 0+0)/10=1
    rw [hQzero]
  have hQc2 : carry Q 2=0 := by
    change (Q 1+carry Q 1)/10=0
    rw [hQc1]
    omega
  have hf := carry_bounded Q L hQ.2.2.1 (L-2) (by omega)
  have hreverseQ : carry Q (L-1)=(Q 1+carry Q (L-2))/10 := by
    simpa only [hs1] using
      (folded_carry_transition Q L 1 (by omega) hQ.2.2.2.1).2
  have hreverseQ0 : carry Q (L-1)=0 := by omega
  have hsGrow1 : L-1+1=L := by omega
  have hRone : R 1=12 := hsecondNext
  have hsecondEq : R 1+10=Q 1+18 := by
    have he := next_column_overflow_interior Q L 1
      (by omega) (by omega) hQ.2.2.2.1 hg
    simpa only [Nat.reduceAdd,Nat.sub_self,hsGrow1,hQzero,
      hQc1,hQc2,hg,hreverseQ0,Nat.zero_add,Nat.add_zero,
      Nat.mul_one,Nat.add_assoc] using he
  have hQone : Q 1=4 := by omega
  have hd0 : carry q (L-2)=0 := by omega
  have hs2 : L-1-2=L-3 := by omega
  have hsGrow2 : L-2+1=L-1 := by omega
  have hu := carry_bounded q L hAd.2.2.1 (L-3) (by omega)
  have hv := carry_bounded Q L hQ.2.2.1 (L-3) (by omega)
  have hthirdBack : 0=(q 2+carry q (L-3))/10 := by
    have he := (folded_carry_transition q L 2
      (by omega) hAd.2.2.2.1).2
    simpa only [hs2,hd0] using he
  have hc3 : carry q 3=(q 2+1)/10 := by
    change (q 2+carry q 2)/10=(q 2+1)/10
    rw [hc2]
  have hthirdFlat :
      Q 2+10*((q 2+1)/10)=2*q 2+1+carry q (L-3) := by
    have he := next_column_no_overflow q L 2
      (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd,hc2,hc3,hd0,hs2,Nat.add_zero] using he
  have hQc3 : carry Q 3=Q 2/10 := by
    change (Q 2+carry Q 2)/10=Q 2/10
    rw [hQc2,Nat.add_zero]
  have hthirdReverseQ :
      carry Q (L-2)=(Q 2+carry Q (L-3))/10 := by
    simpa only [hs2] using
      (folded_carry_transition Q L 2 (by omega) hQ.2.2.2.1).2
  have hthirdGrow :
      R 2+10*(Q 2/10)=Q 2+4+(Q 2+carry Q (L-3))/10 := by
    have he := next_column_overflow_interior Q L 2
      (by omega) (by omega) hQ.2.2.2.1 hg
    simpa only [Nat.reduceAdd,Nat.reduceSub,hsGrow2,hQc3,
      hreverseQ0,hQone,hQc2,hthirdReverseQ,Nat.add_zero] using he
  have hr := third_increases_of_arithmetic (q 2) (Q 2) (R 2)
    (carry q (L-3)) (carry Q (L-3)) hu hv hthirdBack hthirdFlat hthirdGrow
  exact ⟨hd0,hQone,hr⟩

/-- Nine original clocks supply the forced head and reverse port.
A second coordinate12 returning after two actual steps therefore
forces strict third-coordinate increase on that same finite orbit. -/
theorem nine_clocks_twelve_fixed_raises_third
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,i<9→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (hsecond : q 1=12) (hsecondNext : (iterPairs q L 2).2 1=12) :
    q 2≤9 ∧ q 2<(iterPairs q L 2).2 2 := by
  have hh := nine_clock_values_force_initial_pair L q hAd
    (hclock 0 (by omega)) (hclock 1 (by omega)) (hclock 2 (by omega))
    (hclock 3 (by omega)) (hclock 4 (by omega)) (hclock 5 (by omega))
    (hclock 6 (by omega)) (hclock 7 (by omega)) (hclock 8 (by omega))
  have hf : carry q L=0 := hclock 0 (by omega)
  have hw : nextWidth q L=L := by simp only [nextWidth,hf,ite_true]
  have hg : carry (nextColumns q L) L=1 := by
    simpa only [iterPairs,hw] using hclock 1 (by omega)
  have hs : nextColumns (nextColumns q L) L 1=12 := by
    simpa only [iterPairs,hw] using hsecondNext
  have he := actual_pair_twelve_raises_third L q hAd
    hh.1 hh.2.2 hf hg hsecond hs
  simpa only [iterPairs,hw] using he.2.2

#print axioms actual_pair_twelve_raises_third
#print axioms nine_clocks_twelve_fixed_raises_third
end NeutralNineCap.AlternatingOverflowTwelveThirdIncrease
