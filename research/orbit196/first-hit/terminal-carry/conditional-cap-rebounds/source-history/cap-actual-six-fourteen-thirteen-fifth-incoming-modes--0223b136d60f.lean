import Lean
import P196.Actual196ThreeLargeSecondObstruction
import P196.Actual196SixThirteenNineSevenModeGuards

/-!
SAME actual incoming modes for the retained prefix [6,14,13,9,14].
The source-nine nongrowing branch is kept. The growing source is narrowed
using actual predecessors, including the shared head-three guard.
No whole-branch impossibility or original FirstHit conclusion is claimed.
All existing prefix/column and carry helpers are called without copying proofs.
-/
namespace CapActualSixFourteenThirteenFifthIncomingModes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196ThreeLargeSecondObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capSixFourteenAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

private theorem positive_residue_source
    (m A x y z : Nat)
    (hm : 1≤m) (hm8 : m≤8) (hA : A<19)
    (hx : x<2) (hy : y<2) (hz : z<2)
    (hreverse : SevenColumn.carry A z=y)
    (he : m+x=SevenColumn.lowDigit A x+y) :
    A=m+9*y ∧ SevenColumn.carry A x=y := by
  have hprev : SevenColumn.carry (x+9*x) y=x := by
    unfold SevenColumn.carry
    omega
  have hdigit : SevenColumn.lowDigit (x+9*x) y=y := by
    unfold SevenColumn.lowDigit
    omega
  have hemit : x+m=SevenColumn.lowDigit A x+
      SevenColumn.lowDigit (x+9*x) y := by
    rw [hdigit]
    omega
  exact growing_source_balance x m x A y z hm hm8 hx hA hy hz hprev hemit hreverse

private theorem growing_three_seven_six_fourteen_false
    (s : List Nat) (h : OverflowTail [7,6,14] s 12 1 1) : False := by
  obtain ⟨A,z0,s1,_hs0,hA,hz0,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z1,s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,z2,_s3,_hs2,_hC,hz2,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have h12 : SevenColumn.lowDigit 12 z0=2+z0 := by
    unfold SevenColumn.lowDigit
    omega
  have hAeq : 4+1=SevenColumn.lowDigit A 1+z0 := by omega
  obtain ⟨hAshape,hAlower⟩ := positive_residue_source
    4 A 1 z0 z1 (by decide) (by decide) hA (by decide) hz0 hz1 hy1 hAeq
  have hbalA := (capSixFourteenAccepted% low_carry_sum) A z1
  rw [hy1] at hbalA
  have he1' : 6=SevenColumn.lowDigit B z0+SevenColumn.lowDigit A z1 := by
    simpa only [hAlower] using he1
  have hBeq : 2+z0=SevenColumn.lowDigit B z0+z1 := by omega
  obtain ⟨hBshape,hBlower⟩ := positive_residue_source
    2 B z0 z1 z2 (by decide) (by decide) hB hz0 hz1 hz2 hy2 hBeq
  have he2' : 14=SevenColumn.lowDigit C z1+
      SevenColumn.lowDigit (2+9*z1) z2 := by
    rw [hAlower,hBlower] at he2
    simpa only [hBshape] using he2
  have hy2' : SevenColumn.carry (2+9*z1) z2=z1 := by
    simpa only [hBshape] using hy2
  have hb := growing_output_bounds 2 z1 14 C z2 hz1 hz2 hy2' he2'
  omega

private theorem six_fourteen_growing_source
    (s : List Nat) (h : OverflowTail [14,13,9,14] s 15 1 1) :
    ∃ a b, a<2 ∧ b<2 ∧ s=[8+9*a,5+9*b,4,9] := by
  obtain ⟨A,z0,s1,hs0,hA,hz0,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z3,s4,hs3,hD,hz3,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  have h15 : SevenColumn.lowDigit 15 z0=5+z0 := by
    unfold SevenColumn.lowDigit
    omega
  have hAeq : 8+1=SevenColumn.lowDigit A 1+z0 := by omega
  obtain ⟨hAshape,hAlower⟩ := positive_residue_source
    8 A 1 z0 z1 (by decide) (by decide) hA (by decide) hz0 hz1 hy1 hAeq
  have hbalA := (capSixFourteenAccepted% low_carry_sum) A z1
  rw [hy1] at hbalA
  have he1' : 13=SevenColumn.lowDigit B z0+SevenColumn.lowDigit A z1 := by
    simpa only [hAlower] using he1
  have hBeq : 5+z0=SevenColumn.lowDigit B z0+z1 := by omega
  obtain ⟨hBshape,hBlower⟩ := positive_residue_source
    5 B z0 z1 z2 (by decide) (by decide) hB hz0 hz1 hz2 hy2 hBeq
  have hbalB := (capSixFourteenAccepted% low_carry_sum) B z2
  rw [hy2] at hbalB
  have he2' : 9=SevenColumn.lowDigit C z1+SevenColumn.lowDigit B z2 := by
    simpa only [hAlower,hBlower] using he2
  have hCeq : 4+z1=SevenColumn.lowDigit C z1+z2 := by omega
  obtain ⟨hCshape,hClower⟩ := positive_residue_source
    4 C z1 z2 z3 (by decide) (by decide) hC hz1 hz2 hz3 hy3 hCeq
  have hbalC := (capSixFourteenAccepted% low_carry_sum) C z3
  rw [hy3] at hbalC
  have he3' : 14=SevenColumn.lowDigit D z2+SevenColumn.lowDigit C z3 := by
    simpa only [hAlower,hBlower,hClower] using he3
  have hDmod : SevenColumn.lowDigit D z2<10 := Nat.mod_lt _ (by decide)
  have hz2zero : z2=0 := by omega
  have hz3one : z3=1 := by omega
  have hCfour : C=4 := by omega
  have hDdigit : SevenColumn.lowDigit D 0=9 := by
    rw [hz2zero] at he3'
    have hCfive : SevenColumn.lowDigit C z3=5 := by
      rw [hCfour,hz3one]
      all_goals decide +kernel
    omega
  have hDnine : D=9 := by
    unfold SevenColumn.lowDigit at hDdigit
    omega
  refine ⟨z0,z1,hz0,hz1,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hAshape,hBshape,hCfour,hDnine]

private theorem nongrowing_nine_reverse_one
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 9=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    (A=9 ∧ z=1 ∧ SevenColumn.carry A 0=0) ∨
    (A=14 ∧ z=1 ∧ SevenColumn.carry A 0=1) := by
  have hbal0 := (capSixFourteenAccepted% low_carry_sum) A 0
  have hbalz := (capSixFourteenAccepted% low_carry_sum) A z
  rw [hy] at hbalz
  have hbit := (capSixFourteenAccepted% small_carry_upper_one) A 0 hA (by decide)
  by_cases hzero : SevenColumn.carry A 0=0
  · exact Or.inl ⟨by omega,by omega,hzero⟩
  · have hone : SevenColumn.carry A 0=1 := by omega
    exact Or.inr ⟨by omega,by omega,hone⟩

private theorem six_fourteen_nongrowing_sources
    (s : List Nat) (h : NoOverflow [6,14,13,9,14] s 0 0) :
    s=[3,7,6,9,17] ∨ s=[3,7,6,14,16] := by
  obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=7 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 14 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=6 ∧ z2=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 13 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  rcases nongrowing_nine_reverse_one D z3 hD hz3 hy3 he3 with h3 | h3
  · rw [h3.2.2,h3.2.1] at tail3
    obtain ⟨E,z4,s5,hs4,hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have h4 : E=17 ∧ z4=0 ∧ SevenColumn.carry E 0=1 := by
      simpa using nongrowing_inverse_unique 14 E 0 1 z4
        (by decide) (by decide) (by decide) hE (by decide) hz4 hy4 he4
    have hs5 : s5=[] := by cases tail4 <;> rfl
    apply Or.inl
    rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1,h4.1]
  · rw [h3.2.2,h3.2.1] at tail3
    obtain ⟨E,z4,s5,hs4,hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have h4 : E=16 ∧ z4=1 ∧ SevenColumn.carry E 1=1 := by
      simpa using nongrowing_inverse_unique 14 E 1 1 z4
        (by decide) (by decide) (by decide) hE (by decide) hz4 hy4 he4
    have hs5 : s5=[] := by cases tail4 <;> rfl
    apply Or.inr
    rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1,h4.1]

theorem actual_seven_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[7,18]) : False := by
  exact Actual196SixThirteenNineSevenModeGuards.actual_seven_eighteen_impossible
    t L d (by omega) hd hp

private theorem actual_fifteen_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[15,17]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) hip
  change nextColumns q K 0=15 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := nongrowing_prefix q K 2 [15,17] ha (by omega) ho hip
  obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=7 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 15 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=18 ∧ z1=1 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 17 B 0 1 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  have hs2 : s2=[] := by cases tail1 <;> rfl
  have hpq : wordPrefix q 2=[7,18] := by
    rw [hs0,hs1,hs2,h0.1,h1.1]
  exact actual_seven_eighteen_impossible (t-1) K e (by omega) he hpq

private theorem actual_seven_fourteen_small_third_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5≤L) (hv : v≤5)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[7,14,v]) : False := by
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
  have hK : 4≤K := by omega
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hp2 := congrArg (fun xs : List Nat => xs.take 2) hp
    change wordPrefix (columnSum d L) 2=[7,14] at hp2
    have hip2 := (image_two q K L d (by omega) hcols).trans hp2
    have hno := nongrowing_prefix q K 2 [7,14] ha (by omega) ho hip2
    obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=3 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 7 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=17 ∧ z1=0 ∧ SevenColumn.carry B 0=1 := by
      simpa using nongrowing_inverse_unique 14 B 0 1 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    have hs2 : s2=[] := by cases tail1 <;> rfl
    have hpq : wordPrefix q 2=[3,17] := by
      rw [hs0,hs1,hs2,h0.1,h1.1]
    exact actual_three_large_second_impossible (t-1) K 17 e
      (by omega) (by decide) he hpq
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
    have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
    have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
    change columnSum d L 0=7 at h0
    change columnSum d L 1=14 at h1
    change columnSum d L 2=v at h2
    have hp4 : wordPrefix (columnSum d L) 4=[7,14,v,columnSum d L 3] := by
      rw [prefix_four,h0,h1,h2]
    have hip4 := (image_four q K L d (by omega) hcols).trans hp4
    have hframe := growing_four_frame 7 14 v (columnSum d L 3)
      (by decide) (by decide) q K ha hK ho1 hip4
    obtain ⟨A,z0,s1,_hs0,hA,hz0,_hy0,he0,tail0⟩ := overflow_uncons hframe.2
    obtain ⟨B,z1,_s2,_hs1,_hB,hz1,hy1,he1,_tail1⟩ := overflow_uncons tail0
    have h16 : SevenColumn.lowDigit 16 z0=6+z0 := by
      unfold SevenColumn.lowDigit
      omega
    have hAeq : 7+1=SevenColumn.lowDigit A 1+z0 := by
      change 14=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 16 z0 at he0
      omega
    obtain ⟨hAshape,hAlower⟩ := positive_residue_source
      7 A 1 z0 z1 (by decide) (by decide) hA (by decide) hz0 hz1 hy1 hAeq
    have hy1' : SevenColumn.carry (7+9*z0) z1=z0 := by
      simpa only [hAshape] using hy1
    have he1' : v=SevenColumn.lowDigit B z0+SevenColumn.lowDigit (7+9*z0) z1 := by
      rw [hAlower] at he1
      simpa only [hAshape] using he1
    have hbound := growing_output_bounds 7 z0 v B z1 hz0 hz1 hy1' he1'
    omega

private theorem actual_fifteen_eight_five_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[15,8,5]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) hip
  change nextColumns q K 0=15 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := nongrowing_prefix q K 3 [15,8,5] ha (by omega) ho hip
  obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=7 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 15 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=14 ∧ z1=0 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 8 B 0 1 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=2 ∧ z2=0 ∧ SevenColumn.carry C 1=0 := by
    simpa using nongrowing_inverse_unique 5 C 1 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  have hs3 : s3=[] := by cases tail2 <;> rfl
  have hpq : wordPrefix q 3=[7,14,2] := by
    rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]
  exact actual_seven_fourteen_small_third_impossible (t-1) K 2 e
    (by omega) (by decide) he hpq

theorem actual_three_seven_six_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,7,6,14]) : False := by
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
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 4 [3,7,6,14] ha hK ho hip
    obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=1 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 3 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=13 ∧ z1=1 ∧ SevenColumn.carry B 0=1 := by
      simpa using nongrowing_inverse_unique 7 B 0 1 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    obtain ⟨C,_z2,s3,hs2,_hC,_hz2,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
    have hs4 : s4=[] := by cases tail3 <;> rfl
    have hpq : wordPrefix q 4=[1,13,C,D] := by
      rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1]
    exact (capSixFourteenAccepted% actual_one_large_second_impossible)
      (t-1) K 13 C D e (by omega) (by decide) he hpq
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    exact growing_three_seven_six_fourteen_false _
      (growing_four_frame 3 7 6 14 (by decide) (by decide) q K ha hK ho1 hip).2

theorem actual_six_fourteen_thirteen_fifth_same_modes
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      ((K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
          wordPrefix (columnSum e K) 5=[3,7,6,9,17] ∧
          NoOverflow [6,14,13,9,14] (wordPrefix (columnSum e K) 5) 0 0) ∨
       (K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
          wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
          OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1)) := by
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
  have hK : 5≤K := by omega
  have hip := ((capSixFourteenAccepted% image_five) q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 5 [6,14,13,9,14] ha hK ho hip
    have hsource := six_fourteen_nongrowing_sources _ hno
    have hfixed : wordPrefix q 5=[3,7,6,9,17] := by
      rcases hsource with hfirst | hsecond
      · exact hfirst
      · have hp4 := congrArg (fun xs : List Nat => xs.take 4) hsecond
        change wordPrefix q 4=[3,7,6,14] at hp4
        exact False.elim
          (actual_three_seven_six_fourteen_impossible (t-1) K e hK he hp4)
    exact ⟨ht,e,K,he,by omega,hw,hcols,Or.inl ⟨hKL,ho,hfixed,hno⟩⟩
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_neg ho] at hw
      exact hw
    obtain ⟨hzero,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
      6 14 13 9 14 (by decide) (by decide) q K ha hK ho1 hip
    obtain ⟨a,b,ha2,hb2,hs⟩ := six_fourteen_growing_source _ htail
    have hsource : wordPrefix q 5=[15,8+9*a,5+9*b,4,9] := by
      change q 0::segment q 1 4=[15,8+9*a,5+9*b,4,9]
      rw [hzero,hs]
    have ha0 : a=0 := by
      by_cases hz : a=0
      · exact hz
      · have ha1 : a=1 := by omega
        have hp2 := congrArg (fun xs : List Nat => xs.take 2) hsource
        change wordPrefix q 2=[15,8+9*a] at hp2
        have hp2' : wordPrefix q 2=[15,17] := by
          simpa only [ha1,Nat.reduceMul,Nat.reduceAdd] using hp2
        exact False.elim (actual_fifteen_seventeen_impossible (t-1) K e hK he hp2')
    have hb1 : b=1 := by
      by_cases hz : b=0
      · have hp3 := congrArg (fun xs : List Nat => xs.take 3) hsource
        change wordPrefix q 3=[15,8+9*a,5+9*b] at hp3
        have hp3' : wordPrefix q 3=[15,8,5] := by
          simpa only [ha0,hz,Nat.mul_zero,Nat.add_zero] using hp3
        exact False.elim (actual_fifteen_eight_five_impossible (t-1) K e hK he hp3')
      · omega
    have hfixed : wordPrefix q 5=[15,8,14,4,9] := by
      simpa only [ha0,hb1,Nat.mul_zero,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] using hsource
    exact ⟨ht,e,K,he,by omega,hw,hcols,Or.inr ⟨hKL,ho1,hfixed,htail⟩⟩

end CapActualSixFourteenThirteenFifthIncomingModes

#print axioms CapActualSixFourteenThirteenFifthIncomingModes.actual_seven_eighteen_impossible
#print axioms CapActualSixFourteenThirteenFifthIncomingModes.actual_three_seven_six_fourteen_impossible
#print axioms CapActualSixFourteenThirteenFifthIncomingModes.actual_six_fourteen_thirteen_fifth_same_modes
