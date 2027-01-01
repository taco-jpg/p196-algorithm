import Lean
import P196.CapActualEightEightSelectedGrowingCorrelation
import P196.Actual196SevenNineTenCorrelatedFifthObstruction

/-!
A connected actual obstruction for the upper first source bit in the
selected [8,8,4,11,7] growing ancestry. All generic predecessor and
carry interfaces are reused from their exact accepted sources.
The full original T history and the lower first-bit alternative remain.
-/
namespace CapActualSeventeenNineThirteenUpperSourceObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open CapActualSixFourteenThirteenFifthIncomingModes
open CapActualFifteenEightFourteenAncestorModes
open CapActualFourFourTwoFiveThirdEleven
open CapActualEightEightSelectedGrowingCorrelation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capAOneNine%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SevenNineTenCorrelatedFifthObstruction
    (`Actual196TwoFourteenOuterOneZero ++ n.getId)))

private theorem actual_one_one_large_impossible
    (t L V : Nat) (d : Nat → Nat) (hL : 4≤L) (hV : 11≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,1,V]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hno := nongrowing_prefix q K 3 [1,1,V] ha (by omega) ho hip
    obtain ⟨A,z,_s,hs,hA,hz,hy,hev,_tail⟩ := nongrowing_uncons hno
    have h0 : A=0 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 1 A 0 0 z
        (by decide) (by decide) (by decide) hA (by decide) hz hy hev
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have hpos := ha.2.1
    omega
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
      1 1 V (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,z0,_s1,_hs0,hA,hz0,_hy0,he0,tail0⟩ := overflow_uncons htail
    obtain ⟨B,z1,_s2,_hs1,_hB,hz1,hy1,he1,_tail1⟩ := overflow_uncons tail0
    have hten : SevenColumn.lowDigit 10 z0=z0 := by
      unfold SevenColumn.lowDigit
      omega
    have hres : 1=SevenColumn.lowDigit A 1+z0 := by omega
    obtain ⟨hAshape,hAlower⟩ :=
      (capFifteenAncestor% zero_residue_source) A z0 z1 hA hz0 hz1 hy1 hres
    have hrA : SevenColumn.carry (0+9*z0) z1=z0 := by
      simpa only [hAshape,Nat.zero_add] using hy1
    have hem : V=SevenColumn.lowDigit B z0+
        SevenColumn.lowDigit (0+9*z0) z1 := by
      have heq := he1
      rw [hAlower,hAshape] at heq
      simpa only [Nat.zero_add] using heq
    have hbound := growing_output_bounds 0 z0 V B z1 hz0 hz1 hrA hem
    omega

private theorem actual_two_three_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,3,14]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 3 [2,3,14] ha (by omega) ho hip
    obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=1 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 2 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=1 ∧ z1=1 ∧ SevenColumn.carry B 0=0 := by
      simpa using nongrowing_inverse_unique 3 B 0 0 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    rw [h1.2.2,h1.2.1] at tail1
    obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=17 ∧ z2=0 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 14 C 0 1 z2
        (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
    have hs3 : s3=[] := by cases tail2 <;> rfl
    have hsource : wordPrefix q 3=[1,1,17] := by
      rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]
    exact actual_one_one_large_impossible (t-1) K 17 e
      (by omega) (by decide) he hsource
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
      2 3 14 (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,z0,_s1,_hs0,hA,hz0,hy0,he0,tail0⟩ := overflow_uncons htail
    obtain ⟨B,z1,_s2,_hs1,_hB,hz1,hy1,he1,_tail1⟩ := overflow_uncons tail0
    obtain ⟨hAshape,hAlower⟩ := growing_source_balance
      2 1 1 A z0 z1 (by decide) (by decide) (by decide)
        hA hz0 hz1 hy0 he0 hy1
    have hrA : SevenColumn.carry (1+9*z0) z1=z0 := by
      simpa only [hAshape] using hy1
    have hem : 14=SevenColumn.lowDigit B z0+
        SevenColumn.lowDigit (1+9*z0) z1 := by
      have heq := he1
      rw [hAlower,hAshape] at heq
      exact heq
    have hbound := growing_output_bounds 1 z0 14 B z1 hz0 hz1 hrA hem
    omega

private theorem actual_four_seven_eight_small_impossible
    (t L W : Nat) (d : Nat → Nat) (hL : 5≤L) (hW : W≤3)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,7,8,W]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 4 [4,7,8,W] ha (by omega) ho hip
    obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=2 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 4 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=3 ∧ z1=1 ∧ SevenColumn.carry B 0=0 := by
      simpa using nongrowing_inverse_unique 7 B 0 0 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    rw [h1.2.2,h1.2.1] at tail1
    obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
    have h2 : C=14 ∧ z2=0 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 8 C 0 1 z2
        (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
    have hsource : wordPrefix q 4=A::B::C::s3 := by rw [hs0,hs1,hs2]
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
    have hq1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
    have hq2 : q 2=C := congrArg (fun xs : List Nat => xs.getD 2 0) hsource
    have hprefix : wordPrefix q 3=[2,3,14] := by
      rw [prefix_three,hq0,hq1,hq2,h0.1,h1.1,h2.1]
    exact actual_two_three_fourteen_impossible (t-1) K e (by omega) he hprefix
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := growing_four_frame
      4 7 8 W (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,z0,_s1,_hs0,hA,hz0,hy0,he0,tail0⟩ := overflow_uncons htail
    obtain ⟨B,z1,_s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
    obtain ⟨C,z2,_s3,_hs2,_hC,hz2,hy2,he2,_tail2⟩ := overflow_uncons tail1
    obtain ⟨hAshape,hAlower⟩ := growing_source_balance
      4 3 1 A z0 z1 (by decide) (by decide) (by decide)
        hA hz0 hz1 hy0 he0 hy1
    have hrA : SevenColumn.carry (3+9*z0) z1=z0 := by
      simpa only [hAshape] using hy1
    have hemB : 3+5=SevenColumn.lowDigit B z0+
        SevenColumn.lowDigit (3+9*z0) z1 := by
      have heq := he1
      rw [hAlower,hAshape] at heq
      exact heq
    obtain ⟨hBshape,hBlower⟩ := growing_source_balance
      3 5 z0 B z1 z2 (by decide) (by decide) hz0
        hB hz1 hz2 hrA hemB hy2
    have hrB : SevenColumn.carry (5+9*z1) z2=z1 := by
      simpa only [hBshape] using hy2
    have hemC : W=SevenColumn.lowDigit C z1+
        SevenColumn.lowDigit (5+9*z1) z2 := by
      have heq := he2
      rw [hAlower,hBlower,hBshape] at heq
      exact heq
    have hbound := growing_output_bounds 5 z1 W C z2 hz1 hz2 hrB hemC
    omega

private theorem growing_six_sixteen_maximum
    (a B r s : Nat) (ha : a<2) (hB : B<19) (hr : r<2) (hs : s<2)
    (_hprev : SevenColumn.carry (6+9*a) r=a)
    (he : 16=SevenColumn.lowDigit B a+SevenColumn.lowDigit (6+9*a) r)
    (hnext : SevenColumn.carry B s=r) :
    a=0 ∧ B=9 ∧ r=1 ∧ s=1 ∧ SevenColumn.carry B a=0 := by
  have hlow : SevenColumn.lowDigit B a<10 := by
    unfold SevenColumn.lowDigit
    exact Nat.mod_lt _ (by decide)
  have ha0 : a=0 := by
    by_contra hne
    have ha1 : a=1 := by omega
    have hbase : SevenColumn.lowDigit (6+9*a) r=5+r := by
      rw [ha1]
      unfold SevenColumn.lowDigit
      omega
    omega
  have hbase : SevenColumn.lowDigit (6+9*a) r=6+r := by
    rw [ha0]
    unfold SevenColumn.lowDigit
    omega
  have hr1 : r=1 := by omega
  have hB9 : B=9 := by
    have hem := he
    rw [ha0,hr1] at hem
    simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] at hem
    omega
  have hs1 : s=1 := by
    have hrev := hnext
    rw [hB9,hr1] at hrev
    unfold SevenColumn.carry at hrev
    omega
  refine ⟨ha0,hB9,hr1,hs1,?_⟩
  rw [hB9,ha0]
  all_goals decide +kernel

private theorem actual_eight_fourteen_sixteen_three_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[8,14,16,3,0]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((capSixFourteenAccepted% image_five)
    q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 5 [8,14,16,3,0] ha (by omega) ho hip
    obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=4 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 8 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=7 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
      simpa using nongrowing_inverse_unique 14 B 0 0 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    rw [h1.2.2,h1.2.1] at tail1
    obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=8 ∧ z2=0 ∧ SevenColumn.carry C 0=0 := by
      simpa using nongrowing_inverse_unique 16 C 0 0 z2
        (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,z3,s4,hs3,hD,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
    have h3 : D=1 ∧ z3=1 ∧ SevenColumn.carry D 0=0 := by
      simpa using nongrowing_inverse_unique 3 D 0 0 z3
        (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
    have hsource : wordPrefix q 5=A::B::C::D::s4 := by rw [hs0,hs1,hs2,hs3]
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
    have hq1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
    have hq2 : q 2=C := congrArg (fun xs : List Nat => xs.getD 2 0) hsource
    have hq3 : q 3=D := congrArg (fun xs : List Nat => xs.getD 3 0) hsource
    have hprefix : wordPrefix q 4=[4,7,8,1] := by
      rw [prefix_four,hq0,hq1,hq2,hq3,h0.1,h1.1,h2.1,h3.1]
    exact actual_four_seven_eight_small_impossible (t-1) K 1 e
      (by omega) (by decide) he hprefix
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
      8 14 16 3 0 (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,z0,_s1,_hs0,hA,hz0,hy0,he0,tail0⟩ := overflow_uncons htail
    obtain ⟨B,z1,_s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
    obtain ⟨C,z2,_s3,_hs2,hC,hz2,hy2,he2,tail2⟩ := overflow_uncons tail1
    obtain ⟨D,z3,_s4,_hs3,_hD,hz3,hy3,he3,_tail3⟩ := overflow_uncons tail2
    obtain ⟨hAshape,hAlower⟩ := growing_source_balance
      8 6 1 A z0 z1 (by decide) (by decide) (by decide)
        hA hz0 hz1 hy0 he0 hy1
    have hrA : SevenColumn.carry (6+9*z0) z1=z0 := by
      simpa only [hAshape] using hy1
    have hemB : 16=SevenColumn.lowDigit B z0+
        SevenColumn.lowDigit (6+9*z0) z1 := by
      have heq := he1
      rw [hAlower,hAshape] at heq
      exact heq
    obtain ⟨_hz00,hB9,_hz11,hz21,hBlower⟩ :=
      growing_six_sixteen_maximum z0 B z1 z2 hz0 hB hz1 hz2 hrA hemB hy2
    have hemC : 3=SevenColumn.lowDigit C 0 := by
      have heq := he2
      rw [hAlower,hBlower,hB9,hz21] at heq
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using heq
    have hreverseC : SevenColumn.carry C z3=1 := by
      simpa only [hz21] using hy3
    have hC13 : C=13 := by
      unfold SevenColumn.lowDigit at hemC
      unfold SevenColumn.carry at hreverseC
      omega
    have hClower : SevenColumn.carry C 0=1 := by
      rw [hC13]
      all_goals decide +kernel
    have hemD := he3
    rw [hAlower,hBlower,hClower,hC13] at hemD
    have hprev : 3≤SevenColumn.lowDigit 13 z3 := by
      unfold SevenColumn.lowDigit
      omega
    omega

private theorem seventeen_nine_thirteen_seven_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [17,9,13,7,0] s 0 0) :
    s=[8,14,16,3,0] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 17 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hsplit := (capAOneNine% nine_zero_one_complete_sources) B z1 hB hz1 hy1 he1
  rcases hsplit with hB9 | hB14
  · rw [hB9.2.2,hB9.2.1] at tail1
    obtain ⟨C,z2,_s3,_hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=16 ∧ z2=1 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 13 C 0 1 z2
        (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,z3,_s4,_hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : D=13 ∧ z3=0 ∧ SevenColumn.carry D 1=1 := by
      simpa using nongrowing_inverse_unique 7 D 1 1 z3
        (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
    rw [h3.2.2,h3.2.1] at tail3
    obtain ⟨E,z4,_s5,_hs4,_hE,hz4,hy4,he4,_tail4⟩ := nongrowing_uncons tail3
    have hzero := (capFifteenAncestor% zero_output_cell) E 1 0 z4
      (by decide) hz4 hy4 he4
    have hfalse : False := by omega
    exact False.elim hfalse
  · rw [hB14.2.2,hB14.2.1] at tail1
    obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=16 ∧ z2=0 ∧ SevenColumn.carry C 1=1 := by
      simpa using nongrowing_inverse_unique 13 C 1 1 z2
        (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : D=3 ∧ z3=0 ∧ SevenColumn.carry D 1=0 := by
      simpa using nongrowing_inverse_unique 7 D 1 0 z3
        (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
    rw [h3.2.2,h3.2.1] at tail3
    obtain ⟨E,z4,s5,hs4,_hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have hzero := (capFifteenAncestor% zero_output_cell) E 0 0 z4
      (by decide) hz4 hy4 he4
    have hE0 : E=0 := by omega
    have hs5 : s5=[] := by cases tail4 <;> rfl
    rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,hB14.1,h2.1,h3.1,hE0]

theorem actual_seventeen_nine_thirteen_seven_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[17,9,13,7,0]) : False := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=17 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=0 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hL5 : L=5
    · have href := hv.2.2.2.1 0 (by omega)
      rw [hL5] at href
      change v 0=v 4 at href
      omega
    · omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := ((capSixFourteenAccepted% image_five)
    q K L d (by omega) hcols).trans hp
  have hhead : nextColumns q K 0=17 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := nongrowing_prefix q K 5 [17,9,13,7,0] ha (by omega) ho hip
  have hsource := seventeen_nine_thirteen_seven_zero_nongrowing_source _ hno
  exact actual_eight_fourteen_sixteen_three_zero_impossible
    (t-1) K e (by omega) he hsource

def EightEightUpperSourceOrderedHistory
    (t L U : Nat) (d : Nat → Nat) : Prop :=
  EightEightSelectedGrowingHistory t L U d ∧
  0<t ∧ ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      (columnSum e K) 0=17 ∧
      OverflowTail [8,4,11,U] (segment (columnSum e K) 1 4) 17 1 1 ∧
      U=7 ∧ 5≤K ∧
      ∃ a b c d r, a<2 ∧ b<2 ∧ c<2 ∧ d<2 ∧ r<2 ∧
        a≤b ∧ a≤c ∧ d≤c ∧ d≤r ∧
        wordPrefix (columnSum e K) 5=[17,9*a,4+9*b,7+9*c,9*d] ∧
        SevenColumn.carry (9*d) r=d) ∨
     (K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      ∃ V, 10≤V ∧ wordPrefix (columnSum e K) 5=[4,4,2,5,V] ∧
        FourFourThirdElevenHistory (t-1) K V e))


theorem refine_eight_eight_upper_source_ordered
    (t L U : Nat) (d : Nat → Nat)
    (old : EightEightSelectedGrowingHistory t L U d) :
    EightEightUpperSourceOrderedHistory t L U d := by
  obtain ⟨ht,e,K,he,hage,hw,hcols,hmodes⟩ := old.2
  refine ⟨old,ht,e,K,he,hage,hw,hcols,?_⟩
  rcases hmodes with
    ⟨hKL,hmode,hhead,htail,hU7,hK,a,b,c,f,r,
      ha,hb,hc,hf,hr,hab,hfc,hfr,hsource,hlast⟩ | hng
  · have hac : a≤c := by
      by_contra hnot
      have ha1 : a=1 := by omega
      have hc0 : c=0 := by omega
      have hb1 : b=1 := by omega
      have hf0 : f=0 := by omega
      have hbad : wordPrefix (columnSum e K) 5=[17,9,13,7,0] := by
        simpa only [ha1,hb1,hc0,hf0,Nat.mul_zero,Nat.mul_one,
          Nat.add_zero,Nat.reduceAdd] using hsource
      exact actual_seventeen_nine_thirteen_seven_zero_impossible
        (t-1) K e hK he hbad
    exact Or.inl ⟨hKL,hmode,hhead,htail,hU7,hK,a,b,c,f,r,
      ha,hb,hc,hf,hr,hab,hac,hfc,hfr,hsource,hlast⟩
  · exact Or.inr hng

def FifteenEightUpperSourceOrderedHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  FifteenEightSelectedGrowingHistory t L d ∧
  Canonical (orbit 196 t) d L ∧ 9≤L ∧
  wordPrefix (columnSum d L) 5=[15,8,14,4,9] ∧ 0<t ∧
  ∃ e K f J g M V c U,
    Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ 0<t-1 ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
    (V=4 ∨ V=9) ∧ wordPrefix (columnSum e K) 5=[7,14,6,12,V] ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ (t-1)-1<t-1 ∧ 0<(t-1)-1 ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    J+1=K ∧ DecimalDigits.carry (columnSum f J) J=1 ∧ c<2 ∧
    wordPrefix (columnSum f J) 5=[16,16,9,2,V-2+9*c] ∧
    Canonical (orbit 196 (((t-1)-1)-1)) g M ∧ ((t-1)-1)-1<(t-1)-1 ∧
    nextWidth (columnSum g M) M=J ∧
    (∀ i, i<J → nextColumns (columnSum g M) M i=columnSum f J i) ∧
    M=J ∧ DecimalDigits.carry (columnSum g M) M=0 ∧
    (U=0 ∨ U=3 ∨ U=5 ∨ U=7) ∧
    wordPrefix (columnSum g M) 5=[8,8,4,11,U] ∧
    EightEightUpperSourceOrderedHistory (((t-1)-1)-1) M U g ∧
    (U=7 → V=9 ∧ c=1)


theorem refine_fifteen_eight_upper_source_ordered
    (t L : Nat) (d : Nat → Nat)
    (old : FifteenEightSelectedGrowingHistory t L d) :
    FifteenEightUpperSourceOrderedHistory t L d := by
  have hcopy : FifteenEightSelectedGrowingHistory t L d := old
  obtain ⟨_earlier,hd,hL9,hp,ht,e,K,f,J,g,M,V,c,U,
    he,hage1,ht1,hw1,hcols1,hKL,hmode1,hV,hpe,
    hf,hage2,ht2,hw2,hcols2,hJK,hmode2,hc,hpf,
    hg,hage3,hw3,hcols3,hMJ,hmode3,hU,hpg,hnext,hcorrelation⟩ := hcopy
  have hnew := refine_eight_eight_upper_source_ordered
    (((t-1)-1)-1) M U g hnext
  exact ⟨old,hd,hL9,hp,ht,e,K,f,J,g,M,V,c,U,
    he,hage1,ht1,hw1,hcols1,hKL,hmode1,hV,hpe,
    hf,hage2,ht2,hw2,hcols2,hJK,hmode2,hc,hpf,
    hg,hage3,hw3,hcols3,hMJ,hmode3,hU,hpg,hnew,hcorrelation⟩

theorem actual_six_fourteen_thirteen_upper_source_ordered
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
      OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1 ∧
      FifteenEightUpperSourceOrderedHistory (t-1) K e := by
  obtain ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail,hold⟩ :=
    actual_six_fourteen_thirteen_selected_growing t L d hL hd hp
  have hnew := refine_fifteen_eight_upper_source_ordered (t-1) K e hold
  exact ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail,hnew⟩

end CapActualSeventeenNineThirteenUpperSourceObstruction

#print axioms CapActualSeventeenNineThirteenUpperSourceObstruction.actual_seventeen_nine_thirteen_seven_zero_impossible
#print axioms CapActualSeventeenNineThirteenUpperSourceObstruction.refine_eight_eight_upper_source_ordered
#print axioms CapActualSeventeenNineThirteenUpperSourceObstruction.refine_fifteen_eight_upper_source_ordered
#print axioms CapActualSeventeenNineThirteenUpperSourceObstruction.actual_six_fourteen_thirteen_upper_source_ordered
