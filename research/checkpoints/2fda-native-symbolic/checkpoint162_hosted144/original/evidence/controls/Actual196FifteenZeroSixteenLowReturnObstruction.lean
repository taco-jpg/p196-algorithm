import Lean
import P196.Actual196TwelveTwelveUpperFifthThirdOneAncestry

/-!
Actual low-return obstructions used by the retained k=1 upper-fifth branch.
Existing prefix, predecessor and scalar helpers are referenced by exact imported
identities; their proofs receive no new credit. No earlier first-hit or
nongrowing conclusion is inferred from a detached numerical prefix.
-/
namespace Actual196FifteenZeroSixteenLowReturnObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "kOneReturnAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

macro "kOneReturnPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveUpperFifthThirdOneAncestry
    (`Actual196TwelveTwelveUpperFifthThirdOneAncestry ++ n.getId)))

private theorem low_one_zero_reverse_zero
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : SevenColumn.lowDigit A 1=0) :
    A=9 ∧ z=0 ∧ SevenColumn.carry A 1=1 := by
  have _bounds_preserved := And.intro hA hz
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem low_one_one_reverse_zero
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : SevenColumn.lowDigit A 1=1) :
    A=0 ∧ SevenColumn.carry A 1=0 := by
  have _bounds_preserved := And.intro hA hz
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem low_one_six_reverse_zero
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : SevenColumn.lowDigit A 1=6) :
    A=5 ∧ SevenColumn.carry A 1=0 := by
  have _bounds_preserved := And.intro hA hz
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem low_one_nine_reverse_one
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : SevenColumn.lowDigit A 1=9) :
    A=18 ∧ SevenColumn.carry A 1=1 := by
  have _bounds_preserved := And.intro hA hz
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem low_zero_nine
    (A : Nat) (hA : A<19) (he : SevenColumn.lowDigit A 0=9) :
    A=9 ∧ SevenColumn.carry A 0=0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem low_zero_five_reverse_one
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : SevenColumn.lowDigit A 0=5) :
    A=15 ∧ SevenColumn.carry A 0=1 := by
  have _bounds_preserved := And.intro hA hz
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem low_zero_zero_reverse_zero
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : SevenColumn.lowDigit A 0=0) :
    A=0 ∧ SevenColumn.carry A 0=0 := by
  have _bounds_preserved := And.intro hA hz
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem zero_lower_one_reverse_one
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 0=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=9 ∧ z=1 ∧ SevenColumn.carry A 1=1 := by
  have _bounds_preserved := And.intro hA hz
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem ten_zero_cell
    (A u v : Nat) (hA : A<19) (hu : u<2) (hv : v<2)
    (hy : SevenColumn.carry A v=u)
    (he : 0=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 10 u) :
    A=9 ∧ u=0 ∧ v=0 ∧ SevenColumn.carry A 1=1 := by
  have hm : SevenColumn.lowDigit 10 u=u := by
    simp only [SevenColumn.lowDigit,Nat.add_mod,Nat.reduceMod,
      Nat.zero_add,Nat.mod_eq_of_lt (by omega : u<10)]
  rw [hm] at he
  have hu0 : u=0 := by omega
  have hlo : SevenColumn.lowDigit A 1=0 := by omega
  have hyr : SevenColumn.carry A v=0 := hy.trans hu0
  obtain ⟨hA9,hv0,hl⟩ := low_one_zero_reverse_zero A v hA hv hyr hlo
  exact ⟨hA9,hu0,hv0,hl⟩

private theorem one_zero_fifteen_four_growing_false
    (s : List Nat) (h : OverflowTail [0,15,4] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,_s3,_hs2,_hC,hw,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hA9,_hu0,hv0,hlA⟩ := ten_zero_cell A u v hA hu hv hy1 he0
  have hlB : SevenColumn.lowDigit B 1=6 := by
    rw [hlA,hA9,hv0] at he1
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he1
    change (B+1)%10=6
    omega
  have hyr : SevenColumn.carry B w=0 := hy2.trans hv0
  obtain ⟨hB5,hlowB⟩ := low_one_six_reverse_zero B w hB hw hyr hlB
  have hl_nested : SevenColumn.carry B (SevenColumn.carry A 1)=0 := by
    rw [hlA]
    exact hlowB
  rw [hl_nested,hB5] at he2
  have hm : SevenColumn.lowDigit 5 w=5+w := by
    exact Nat.mod_eq_of_lt (by omega)
  rw [hm] at he2
  omega

private theorem one_six_two_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [6,2,U] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAe,hlA⟩ := growing_source_balance 1 5 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAe] at hy1
  rw [hlA,hAe] at he1
  have hb := growing_output_bounds 5 u 2 B v hu hv hy1 he1
  omega

private theorem actual_one_four_dead
    (a b c : Nat)
    (hdead : ∀ s, OverflowTail [a,b,c] s 10 1 1 → False)
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,a,b,c]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 := congrArg (fun xs : List Nat => xs.headD 0) hp
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hip := ((kOneReturnAccepted% image_four) q K L d (by omega) hmap).trans hp
  exact hdead _ (growing_four_frame 1 a b c (by decide) (by decide)
    q K ha (by omega) ho hip).2

theorem actual_one_zero_fifteen_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,0,15,4]) : False := by
  exact actual_one_four_dead 0 15 4 one_zero_fifteen_four_growing_false
    t L d hL hd hp

private theorem two_twelve_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [12,5,U] s 11 1 1) : False := by
  obtain ⟨A,z,_s,_hs,_hA,hz,_hy,he,_tail⟩ := overflow_uncons h
  have hm : SevenColumn.lowDigit 11 z=1+z := by
    change (11+z)%10=1+z
    omega
  have hb : SevenColumn.lowDigit A 1<10 := Nat.mod_lt _ (by decide)
  rw [hm] at he
  omega

private theorem three_twelve_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [12,5,U] s 12 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hm : SevenColumn.lowDigit 12 u=2+u := by
    change (12+u)%10=2+u
    omega
  have hb : SevenColumn.lowDigit A 1<10 := Nat.mod_lt _ (by decide)
  rw [hm] at he0
  have hu1 : u=1 := by omega
  have hl : SevenColumn.lowDigit A 1=9 := by omega
  have hyr : SevenColumn.carry A v=1 := hy1.trans hu1
  obtain ⟨hA18,hlow⟩ := low_one_nine_reverse_one A v hA hv hyr hl
  rw [hA18] at hyr
  rw [hlow,hA18] at he1
  have hbound := growing_output_bounds 9 1 5 B v (by decide) hv hyr he1
  omega

private theorem two_twelve_five_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [2,12,5,U] s 0 0) :
    ∃ D, s=[1,6,2,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=1 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=6 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 12 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=2 ∧ z2=1 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 5 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,_s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]

private theorem three_twelve_five_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [3,12,5,U] s 0 0) :
    ∃ D, s=[1,16,2,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=1 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 3 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=16 ∧ z1=0 ∧ SevenColumn.carry A1 0=1 := by
    simpa using nongrowing_inverse_unique 12 A1 0 1 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=2 ∧ z2=0 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 5 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,_s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]

private theorem seven_four_eleven_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [7,4,11,U] s 0 0) :
    ∃ D, s=[3,12,5,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=3 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 7 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=12 ∧ z1=0 ∧ SevenColumn.carry A1 0=1 := by
    simpa using nongrowing_inverse_unique 4 A1 0 1 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=5 ∧ z2=0 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 11 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,_s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]

private theorem fourteen_nine_two_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [14,9,2,U] s 0 0) :
    ∃ D, s=[7,4,11,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 14 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,_hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=4 ∧ z1=1 ∧ SevenColumn.carry A1 0=0 := by
    exact (kOneReturnPrior% nongrowing_nine_zero_zero_source) A1 z1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=11 ∧ z2=0 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 2 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,_s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]

private theorem five_four_twelve_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [5,4,12,U] s 0 0) :
    ∃ D, s=[2,12,5,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=2 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=12 ∧ z1=0 ∧ SevenColumn.carry A1 0=1 := by
    simpa using nongrowing_inverse_unique 4 A1 0 1 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=5 ∧ z2=1 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 12 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,_s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]


private theorem low_one_three_reverse_zero
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : SevenColumn.lowDigit A 1=3) :
    A=2 ∧ SevenColumn.carry A 1=0 := by
  have _bounds_preserved := And.intro hA hz
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

private theorem actual_two_twelve_five_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,12,5,U]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 2 12 5 U d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 2 [12,5,U] (by decide) (by decide)
          (two_twelve_growing_false U) q K ha hK hip)
  obtain ⟨D,hs⟩ := two_twelve_five_nongrowing_source U _ hno
  exact actual_one_four_dead 6 2 D (one_six_two_growing_false D)
    (t-1) K e (by omega) he hs

private theorem actual_three_twelve_five_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,12,5,U]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 3 12 5 U d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 3 [12,5,U] (by decide) (by decide)
          (three_twelve_growing_false U) q K ha hK hip)
  obtain ⟨D,hs⟩ := three_twelve_five_nongrowing_source U _ hno
  exact (kOneReturnAccepted% actual_one_large_second_impossible)
    (t-1) K 16 2 D e (by omega) (by decide) he hs

private theorem actual_seven_four_eleven_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,4,11,U]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 7 4 11 U d hL hd hp (by
        intro q K ha hK hip
        exact (kOneReturnAccepted% forward_small_second_nongrowing)
          7 4 [11,U] (by decide) (by decide) (by decide) q K ha hK hip)
  obtain ⟨D,hs⟩ := seven_four_eleven_nongrowing_source U _ hno
  exact actual_three_twelve_five_impossible (t-1) K D e (by omega) he hs

private theorem actual_fourteen_nine_two_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[14,9,2,U]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 14 9 2 U d hL hd hp (by
        intro q K ha _hK hip
        have hh : nextColumns q K 0=14 :=
          congrArg (fun xs : List Nat => xs.headD 0) hip
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨D,hs⟩ := fourteen_nine_two_nongrowing_source U _ hno
  exact actual_seven_four_eleven_impossible (t-1) K D e (by omega) he hs

private theorem actual_five_four_twelve_nine_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,4,12,9]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip := ((kOneReturnAccepted% image_four) q K L d (by omega) hmap).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [5,4,12,9] ha (by omega) ho hip
    obtain ⟨D,hs⟩ := five_four_twelve_nongrowing_source 9 _ hno
    exact actual_two_twelve_five_impossible (t-1) K D e (by omega) he hs
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hf := growing_four_frame 5 4 12 9 (by decide) (by decide)
      q K ha (by omega) ho1 hip
    obtain ⟨A,u,s1,hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons hf.2
    obtain ⟨B,v,s2,hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
    obtain ⟨_C,w,_s3,_hs2,_hC,hwbit,hy2,_he2,_tail2⟩ := overflow_uncons tail1
    have hm : SevenColumn.lowDigit 14 u=4+u := by
      change (14+u)%10=4+u
      omega
    rw [hm] at he0
    have hu0 : u=0 := by omega
    have hlo : SevenColumn.lowDigit A 1=0 := by omega
    have hyr : SevenColumn.carry A v=0 := hy1.trans hu0
    obtain ⟨hA9,hv0,hlA⟩ := low_one_zero_reverse_zero A v hA hv hyr hlo
    have hlB : SevenColumn.lowDigit B 1=3 := by
      rw [hlA,hA9,hv0] at he1
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he1
      change (B+1)%10=3
      omega
    have hyB : SevenColumn.carry B w=0 := hy2.trans hv0
    obtain ⟨hB2,_hlB⟩ := low_one_three_reverse_zero B w hB hwbit hyB hlB
    have hsAB : segment q 1 3=A::B::s2 := hs0.trans (congrArg (List.cons A) hs1)
    have hq1 : q 1=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsAB
    have hq2 : q 2=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsAB
    have hpq : wordPrefix q 4=[14,9,2,q 3] := by
      rw [prefix_four,hf.1,hq1,hq2,hA9,hB2]
    exact actual_fourteen_nine_two_impossible (t-1) K (q 3) e hK he hpq

private theorem ten_nine_five_zero_growing_false
    (s : List Nat) (h : OverflowTail [9,5,0] s 9 0 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,_s3,_hs2,_hC,hw,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have hu1 : u=1 := by
    simp only [SevenColumn.carry] at hy0
    omega
  have hlA : SevenColumn.lowDigit A 0=9 := by
    rw [hu1] at he0
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he0
    change A%10=9
    omega
  obtain ⟨hA9,hAlow⟩ := low_zero_nine A hA hlA
  have hv1 : v=1 := by
    rw [hA9,hu1] at hy1
    simp only [SevenColumn.carry] at hy1
    omega
  have hlB : SevenColumn.lowDigit B 0=5 := by
    rw [hAlow,hA9,hv1] at he1
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he1
    change B%10=5
    omega
  have hyr : SevenColumn.carry B w=1 := hy2.trans hv1
  obtain ⟨hB15,hBlow⟩ := low_zero_five_reverse_one B w hB hw hyr hlB
  have hBlow_nested : SevenColumn.carry B (SevenColumn.carry A 0)=1 := by
    rw [hAlow]
    exact hBlow
  rw [hBlow_nested,hB15] at he2
  have hm : SevenColumn.lowDigit 15 w=5+w := by
    change (15+w)%10=5+w
    omega
  rw [hm] at he2
  omega

private theorem forward_ten_nine_five_zero_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4≤K)
    (hp : wordPrefix (nextColumns q K) 4=[10,9,5,0]) :
    DecimalDigits.carry q K=0 := by
  by_cases ho : DecimalDigits.carry q K=0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hhead : nextColumns q K 0=10 :=
      congrArg (fun xs : List Nat => xs.headD 0) hp
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have hout : nextColumns q K 0=1+SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq : q 0<19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    have hq9 : q 0=9 := by
      simp only [SevenColumn.lowDigit] at hout
      omega
    have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho1
    have hidx : K-1+1=K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3=[9,5,0] at hrest
    rw [hrest,hq9] at htail
    have hl : SevenColumn.carry 9 0=0 := by decide
    rw [hl] at htail
    exact False.elim (ten_nine_five_zero_growing_false _ htail)

private theorem ten_nine_five_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,9,5,0] s 0 0) :
    s=[5,4,12,9] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=5 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,_hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (kOneReturnPrior% nongrowing_nine_zero_zero_source) A1 z1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=12 ∧ z2=1 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 5 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,_s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 := zero_lower_one_reverse_one A3 z3 hA3 hz3 hy3 he3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1,h3.1]

private theorem actual_ten_nine_five_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,9,5,0]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 10 9 5 0 d (by omega) hd hp forward_ten_nine_five_zero_nongrowing
  have hs := ten_nine_five_zero_nongrowing_source _ hno
  exact actual_five_four_twelve_nine_impossible (t-1) K e (by omega) he hs

private theorem one_zero_fifteen_five_seven_growing_source
    (s : List Nat)
    (h : OverflowTail [0,15,5,7] s 10 1 1) :
    ∃ n, n<2 ∧ s=[9,5,0,7+9*n] := by
  obtain ⟨A,u,s1,hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r,hr,hy4⟩ := tail3.outer_carry
  obtain ⟨hA9,_hu0,hv0,hlA⟩ := ten_zero_cell A u v hA hu hv hy1 he0
  have hlB : SevenColumn.lowDigit B 1=6 := by
    rw [hlA,hA9,hv0] at he1
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he1
    change (B+1)%10=6
    omega
  have hyrB : SevenColumn.carry B w=0 := hy2.trans hv0
  obtain ⟨hB5,hlB0⟩ := low_one_six_reverse_zero B w hB hw hyrB hlB
  have hlB_nested : SevenColumn.carry B (SevenColumn.carry A 1)=0 := by
    rw [hlA]
    exact hlB0
  rw [hlB_nested,hB5] at he2
  have hm : SevenColumn.lowDigit 5 w=5+w := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he2
  have hw0 : w=0 := by omega
  have hlC : SevenColumn.lowDigit C 0=0 := by omega
  have hyrC : SevenColumn.carry C n=0 := hy3.trans hw0
  obtain ⟨hC0,hlC0⟩ := low_zero_zero_reverse_zero C n hC hn hyrC hlC
  have hlC_nested :
      SevenColumn.carry C (SevenColumn.carry B (SevenColumn.carry A 1))=0 := by
    rw [hlB_nested]
    exact hlC0
  rw [hlC_nested,hC0] at he3
  have hDform := (kOneReturnAccepted% small_after_zero_nine_source)
    7 D 0 n r (by decide) (by decide) hD (by decide) hn hr (Nat.zero_le n) hy4 he3
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨n,hn,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hA9,hB5,hC0,hDform.1]

theorem actual_one_zero_fifteen_five_seven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,0,15,5,7]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 := congrArg (fun xs : List Nat => xs.headD 0) hp
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hK5 : 5≤K := by omega
  have hip := ((kOneReturnAccepted% image_five) q K L d (by omega) hmap).trans hp
  have hf := (kOneReturnAccepted% growing_five_frame)
    1 0 15 5 7 (by decide) (by decide) q K ha hK5 ho hip
  obtain ⟨n,_hn,hs⟩ := one_zero_fifteen_five_seven_growing_source _ hf.2
  have hq1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hq2 : q 2=5 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have hq3 : q 3=0 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have hq4 : q 4=7+9*n := congrArg (fun xs : List Nat => xs.getD 3 0) hs
  have hK6 : 6≤K := by
    by_cases hh : 6≤K
    · exact hh
    · have hidx : K-1-0=4 := by omega
      have href := ha.2.2.2.1 0 (by omega)
      rw [hidx,hf.1,hq4] at href
      omega
  have hpq : wordPrefix q 4=[10,9,5,0] := by
    rw [prefix_four,hf.1,hq1,hq2,hq3]
  exact actual_ten_nine_five_zero_impossible (t-1) K e hK6 he hpq

#print axioms Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_four_impossible
#print axioms Actual196FifteenZeroSixteenLowReturnObstruction.actual_one_zero_fifteen_five_seven_impossible

end Actual196FifteenZeroSixteenLowReturnObstruction
