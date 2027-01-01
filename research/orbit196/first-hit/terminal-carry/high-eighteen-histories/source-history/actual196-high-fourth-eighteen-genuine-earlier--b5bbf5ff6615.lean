import Lean
import P196.Actual196FiveFourteenNineNineGrowingRestriction
import P196.Actual196ThreeNineTenNineSmallFifthObstruction
import P196.Actual196FifteenZeroSixteenSixNineObstruction

/-! SAME earlier actual rows of the genuine high-fourth-eighteen branch.
The two nongrowing inverse steps retain both nine aliases until the
actual predecessor obstructions apply. -/
namespace Actual196HighFourthEighteenGenuineEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196ThreeLargeSecondObstruction
open Actual196ThreeNineTenNineSmallFifthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "genuineEarlierPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FiveFourteenNineNineGrowingRestriction
    (`Actual196FiveFourteenNineNineGrowingRestriction ++ n.getId)))

macro "genuineEarlierNine%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenZeroSixteenSixNineObstruction
    (`Actual196FifteenZeroSixteenSixNineObstruction ++ n.getId)))

private theorem fourteen_eighteen_genuine_six_source
    (p r : Nat) (hp : p<2) (hr : r<2) (s : List Nat)
    (h : NoOverflow [14,18,0,18,4+9*p,8+9*r] s 0 0) :
    s=[7,9,0,9,2+4*p,4+10*p+4*r] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=7 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 14 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,_hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (genuineEarlierPrior% nongrowing_eighteen_zero_zero_source)
    B b hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,_hC,_hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneReturnAccepted% nongrowing_zero_zero) C c hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z,s4,hs3,_hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 := (genuineEarlierPrior% nongrowing_eighteen_zero_zero_source)
    D z hz hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,v,s5,hs4,hE,hv,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : E=2+4*p ∧ v=p ∧ SevenColumn.carry E 0=0 := by
    have hi := nongrowing_inverse_unique (4+9*p) E 0 0 v
      (by omega) (by omega) (by omega) hE (by decide) hv hy4 he4
    have hp01 : p=0 ∨ p=1 := by omega
    rcases hp01 with rfl | rfl <;> simpa using hi
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,w,s6,hs5,hF,hw,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have h5 : F=4+10*p+4*r := by
    have hi := nongrowing_inverse_unique (8+9*r) F 0 p w
      (by omega) (by omega) (by omega) hF (by decide) hw hy5 he5
    have hr01 : r=0 ∨ r=1 := by omega
    rcases hr01 with rfl | rfl <;> omega
  have hs6 : s6=[] := by cases tail5 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1,h5]

private theorem seven_nine_zero_nine_six_source
    (p r : Nat) (hp : p<2) (hr : r<2) (s : List Nat)
    (h : NoOverflow [7,9,0,9,2+4*p,4+10*p+4*r] s 0 0) :
    (∃ xs, s=3::14::xs) ∨
    s=[3,9,10,4,1+2*p,2+5*p+2*r] ∨
    (∃ U, s=[3,9,10,9,2*p,U]) := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 7 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  rcases (upperThirdPrior% nongrowing_nine_zero_one) B b hB hb hy1 he1 with
    ⟨hB9,hb1,hBlow⟩ | ⟨hB14,_hb1,_hBlow⟩
  · rw [hBlow,hb1] at tail1
    obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 := (kOneReturnAccepted% nongrowing_zero_reverse_one) C c hC hc hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,z,s4,hs3,_hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hz0,hDcases⟩ := (genuineEarlierNine% nongrowing_nine_lower_one)
      D z hz hy3 he3
    rw [hz0] at tail3
    rcases hDcases with ⟨hD4,hDlow⟩ | ⟨hD9,hDlow⟩
    · rw [hDlow] at tail3
      obtain ⟨E,v,s5,hs4,hE,hv,hy4,he4,tail4⟩ := nongrowing_uncons tail3
      have h4 : E=1+2*p ∧ v=0 ∧ SevenColumn.carry E 0=0 := by
        have hi := nongrowing_inverse_unique (2+4*p) E 0 0 v
          (by omega) (by omega) (by omega) hE (by decide) hv hy4 he4
        have hp01 : p=0 ∨ p=1 := by omega
        rcases hp01 with rfl | rfl <;> simpa using hi
      rw [h4.2.2,h4.2.1] at tail4
      obtain ⟨F,w,s6,hs5,hF,hw,hy5,he5,tail5⟩ := nongrowing_uncons tail4
      have h5 : F=2+5*p+2*r := by
        by_cases h18 : 4+10*p+4*r=18
        · have he18 : 18=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F w := by
            rw [← h18]
            exact he5
          have hi := (genuineEarlierPrior% nongrowing_eighteen_zero_zero_source)
            F w hw hy5 he18
          omega
        · have hi := nongrowing_inverse_unique (4+10*p+4*r) F 0 0 w
            (by omega) (by omega) (by omega) hF (by decide) hw hy5 he5
          omega
      have hs6 : s6=[] := by cases tail5 <;> rfl
      right
      left
      rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,hB9,h2.1,hD4,h4.1,h5]
    · rw [hDlow] at tail3
      obtain ⟨E,v,s5,hs4,hE,hv,hy4,he4,tail4⟩ := nongrowing_uncons tail3
      have h4 : E=2*p := by
        have hi := nongrowing_inverse_unique (2+4*p) E 1 0 v
          (by omega) (by omega) (by omega) hE (by decide) hv hy4 he4
        have hp01 : p=0 ∨ p=1 := by omega
        rcases hp01 with rfl | rfl <;> omega
      obtain ⟨F,_w,s6,hs5,_hF,_hw,_hy5,_he5,tail5⟩ := nongrowing_uncons tail4
      have hs6 : s6=[] := by cases tail5 <;> rfl
      right
      right
      refine ⟨F,?_⟩
      rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,hB9,h2.1,hD9,h4]
  · left
    refine ⟨s2,?_⟩
    rw [hs0,hs1,h0.1,hB14]

/-- The identical actual predecessors at t-1 and (t-1)-1 are retained,
including their full canonical rows, widths, maps and nongrowing modes. -/
private theorem actual_fourteen_eighteen_genuine_two_predecessors
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    2≤t ∧ ∃ e f : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      wordPrefix (columnSum e L) 6=[7,9,0,9,2+4*p,4+10*p+4*r] ∧
      wordPrefix (columnSum f L) 6=[3,9,10,4,1+2*p,2+5*p+2*r] := by
  have hp4 : wordPrefix (columnSum d L) 4=[14,18,0,18] := by
    exact congrArg (fun xs : List Nat => xs.take 4) hp
  obtain ⟨e,K,he,hKL,hwe,hme,hne,_hno4⟩ :=
    actual_nongrowing_four_relation t L 14 18 0 18 d (by omega) hd hp4 (by
      intro q J ha _hJ hip
      have hh : nextColumns q J 0=14 :=
        congrArg (fun xs : List Nat => xs.headD 0) hip
      exact forward_head_gt_ten_nongrowing q J ha (by omega))
  subst K
  have hae := canonical_admissible _ _ _ he
  have hie := ((upperThirdPrior% image_six) (columnSum e L) L L d hL hme).trans hp
  have hnoe := nongrowing_prefix (columnSum e L) L 6
    [14,18,0,18,4+9*p,8+9*r] hae hL hne hie
  have hep := fourteen_eighteen_genuine_six_source p r hpbit hrbit _ hnoe
  have hep4 : wordPrefix (columnSum e L) 4=[7,9,0,9] := by
    exact congrArg (fun xs : List Nat => xs.take 4) hep
  obtain ⟨f,J,hf,hJL,hwf,hmf,hnf,_hnof4⟩ :=
    actual_nongrowing_four_relation (t-1) L 7 9 0 9 e (by omega) he hep4 (by
      intro q J ha hJ hip
      exact short_forward_nongrowing 7 [9,0,9]
        (by decide) (by decide)
        (genuineEarlierPrior% growing_seven_nine_zero_false 9) q J ha hJ hip)
  subst J
  have haf := canonical_admissible _ _ _ hf
  have hif := ((upperThirdPrior% image_six) (columnSum f L) L L e hL hmf).trans hep
  have hnof := nongrowing_prefix (columnSum f L) L 6
    [7,9,0,9,2+4*p,4+10*p+4*r] haf hL hnf hif
  have hfp : wordPrefix (columnSum f L) 6=
      [3,9,10,4,1+2*p,2+5*p+2*r] := by
    rcases seven_nine_zero_nine_six_source p r hpbit hrbit _ hnof with
      ⟨xs,hlarge⟩ | hgood | ⟨U,hsmall⟩
    · have h0 : columnSum f L 0=3 :=
        congrArg (fun ys : List Nat => ys.getD 0 0) hlarge
      have h1 : columnSum f L 1=14 :=
        congrArg (fun ys : List Nat => ys.getD 1 0) hlarge
      have htwo : wordPrefix (columnSum f L) 2=[3,14] := by
        change [columnSum f L 0,columnSum f L 1]=_
        rw [h0,h1]
      exact False.elim
        (actual_three_large_second_impossible ((t-1)-1) L 14 f
          (by omega) (by decide) hf htwo)
    · exact hgood
    · have hfive : wordPrefix (columnSum f L) 5=[3,9,10,9,2*p] := by
        exact congrArg (fun ys : List Nat => ys.take 5) hsmall
      exact False.elim
        (actual_three_nine_ten_nine_small_fifth_impossible ((t-1)-1) L (2*p) f
          hL (by omega) hf hfive)
  have hte := actual_width_four_positive (t-1) L e (by omega) he
  exact ⟨by omega,e,f,he,hf,hwe,hme,hne,hwf,hmf,hnf,hep,hfp⟩

private theorem growing_one_nine_fifteen_one_false
    (s : List Nat) (h : OverflowTail [9,15,1] s 10 1 1) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 1 8 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 8 7 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.2] at he2
  rw [h1.1] at hy2 he2
  have hbnd := growing_output_bounds 7 b 1 C c hb hc hy2 he2
  omega

private theorem nongrowing_three_nine_ten_four_source
    (s : List Nat) (h : NoOverflow [3,9,10,4] s 0 0) :
    s=[1,9,15,1] ∨ ∃ xs, s=1::14::xs := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  rcases (upperThirdPrior% nongrowing_nine_zero_one) B b hB hb hy1 he1 with
    ⟨hB9,hb1,hBlow⟩ | ⟨hB14,_hb1,_hBlow⟩
  · rw [hBlow,hb1] at tail1
    obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=15 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 10 C 0 1 c
        (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,z,s4,hs3,hD,hz,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : D=1 ∧ z=1 ∧ SevenColumn.carry D 1=0 := by
      simpa using nongrowing_inverse_unique 4 D 1 0 z
        (by decide) (by decide) (by decide) hD (by decide) hz hy3 he3
    have hs4 : s4=[] := by cases tail3 <;> rfl
    left
    rw [hs0,hs1,hs2,hs3,hs4,h0.1,hB9,h2.1,h3.1]
  · right
    refine ⟨s2,?_⟩
    rw [hs0,hs1,h0.1,hB14]

private theorem three_nine_ten_four_same_predecessor_growing
    (t L K : Nat) (d e : Nat → Nat) (hL : 5≤L)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hw : nextWidth (columnSum e K) K=L)
    (hmap : ∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j)
    (hp : wordPrefix (columnSum d L) 4=[3,9,10,4]) :
    DecimalDigits.carry (columnSum e K) K=1 := by
  have ha := canonical_admissible _ _ _ he
  have hb := DecimalDigits.carry_bounded (columnSum e K) K ha.2.2.1 K (Nat.le_refl K)
  by_cases hn : DecimalDigits.carry (columnSum e K) K=0
  · have hKL : K=L := by simpa [nextWidth,hn] using hw
    subst K
    have hip := (image_four (columnSum e L) L L d (by omega) hmap).trans hp
    have hno := nongrowing_prefix (columnSum e L) L 4 [3,9,10,4]
      ha (by omega) hn hip
    rcases nongrowing_three_nine_ten_four_source _ hno with hsmall | ⟨xs,hlarge⟩
    · exact False.elim ((nineTwelveReturn% actual_one_four_dead)
        9 15 1 growing_one_nine_fifteen_one_false (t-1) L e hL he hsmall)
    · have h0 : columnSum e L 0=1 :=
        congrArg (fun ys : List Nat => ys.getD 0 0) hlarge
      have h1 : columnSum e L 1=14 :=
        congrArg (fun ys : List Nat => ys.getD 1 0) hlarge
      have hfour : wordPrefix (columnSum e L) 4=
          [1,14,columnSum e L 2,columnSum e L 3] := by
        rw [prefix_four,h0,h1]
      exact False.elim ((kOneReturnAccepted% actual_one_large_second_impossible)
        (t-1) L 14 (columnSum e L 2) (columnSum e L 3) e
        hL (by decide) he hfour)
  · omega

/-- All three identical actual ancestors remain. The earliest map grows;
the next two maps do not. No extra occurrence or carry-history premise is added. -/
theorem actual_fourteen_eighteen_genuine_three_predecessors
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    3≤t ∧ ∃ (e f q : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      K+1=L ∧ nextWidth (columnSum q K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum q K) K j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum q K) K=1 ∧
      wordPrefix (columnSum e L) 6=[7,9,0,9,2+4*p,4+10*p+4*r] ∧
      wordPrefix (columnSum f L) 6=[3,9,10,4,1+2*p,2+5*p+2*r] := by
  obtain ⟨_ht2,e,f,he,hf,hwe,hme,hne,hwf,hmf,hnf,hep,hfp⟩ :=
    actual_fourteen_eighteen_genuine_two_predecessors t L p r d
      hL hpbit hrbit hd hp
  have htf := actual_width_four_positive ((t-1)-1) L f (by omega) hf
  obtain ⟨q,K,hq,hwq,hmq⟩ :=
    ZeroGapASecondActual.previous_columns ((t-1)-1) L f htf hf
  have hfp4 : wordPrefix (columnSum f L) 4=[3,9,10,4] := by
    exact congrArg (fun xs : List Nat => xs.take 4) hfp
  have hg := three_nine_ten_four_same_predecessor_growing ((t-1)-1) L K f q
    (by omega) hq hwq hmq hfp4
  have hKL : K+1=L := by simpa only [nextWidth,hg] using hwq
  exact ⟨by omega,e,f,q,K,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,hep,hfp⟩

end Actual196HighFourthEighteenGenuineEarlier

#print axioms Actual196HighFourthEighteenGenuineEarlier.actual_fourteen_eighteen_genuine_three_predecessors
