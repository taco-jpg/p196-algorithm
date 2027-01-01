import Lean
import P196.Actual196ThreeLargeSecondObstruction
import P196.Actual196SevenNineTenCorrelatedFifthObstruction

/-! Selected actual guards for the retained upper-head zero-sixth family.
Every predecessor is the SAME canonical actual word with its full map.
Existing scalar identities and the exact emitted-nine split are reused.
No whole first-family or actual196 conclusion is asserted. -/
namespace Actual196FifteenNineTwelveIncoming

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

macro "fifteenNineSplit%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SevenNineTenCorrelatedFifthObstruction
    (`Actual196TwoFourteenOuterOneZero ++ n.getId)))

private theorem three_nine_eighteen_nongrowing_source
    (D : Nat) (s : List Nat)
    (h : NoOverflow [3,9,18,D] s 0 0) :
    ∃ rest, s=1::14::rest := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (fifteenNineSplit% nine_zero_one_complete_sources) B w hB hw hy1 he1
  rcases h1 with ⟨_hB9,hw1,hlow⟩ | ⟨hB14,_hw1,_hlow⟩
  · rw [hlow,hw1] at tail1
    obtain ⟨C,v,_s3,_hs2,hC,hv,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
    have hupper := (threeLargeSecondAccepted% nongrowing_reverse_one_upper)
      C v hC hv hy2
    omega
  · refine ⟨s2,?_⟩
    rw [hs0,hs1,h0.1,hB14]

theorem actual_three_nine_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[3,9,18]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change columnSum d L 0=3 at h0
  change columnSum d L 1=9 at h1
  change columnSum d L 2=18 at h2
  have hp4 : wordPrefix (columnSum d L) 4=[3,9,18,columnSum d L 3] := by
    rw [(threeLargeSecondAccepted% prefix_four),h0,h1,h2]
  have hip := ((threeLargeSecondAccepted% image_four) q K L d
    (by omega) hcols).trans hp4
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [3,9,18,columnSum d L 3] ha hK ho hip
    obtain ⟨rest,hs⟩ := three_nine_eighteen_nongrowing_source
      (columnSum d L 3) (wordPrefix q 4) hno
    have hq0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have hq1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
    change q 0=1 at hq0
    change q 1=14 at hq1
    have hbad : wordPrefix q 4=[1,14,q 2,q 3] := by
      rw [(threeLargeSecondAccepted% prefix_four),hq0,hq1]
    exact (threeLargeSecondAccepted% actual_one_large_second_impossible)
      (t-1) K 14 (q 2) (q 3) e (by omega) (by decide) he hbad
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hframe := growing_four_frame 3 9 18 (columnSum d L 3)
      (by decide) (by decide) q K ha hK ho1 hip
    obtain ⟨A,u,_s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons hframe.2
    obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
    have hAform := growing_source_balance 3 6 1 A u v
      (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
    rw [hAform.2,hAform.1] at he1
    rw [hAform.1] at hy1
    have hbound := growing_output_bounds 6 u 18 B v hu hv hy1 he1
    omega

private theorem seven_nine_sixteen_nongrowing_source
    (D : Nat) (s : List Nat)
    (h : NoOverflow [7,9,16,D] s 0 0) :
    (∃ rest, s=3::14::rest) ∨ (∃ rest, s=3::9::18::rest) := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 7 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (fifteenNineSplit% nine_zero_one_complete_sources) B w hB hw hy1 he1
  rcases h1 with ⟨hB9,hw1,hlow⟩ | ⟨hB14,_hw1,_hlow⟩
  · rw [hlow,hw1] at tail1
    obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
    have h2 : C=18 ∧ v=0 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 16 C 0 1 v
        (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2
    right
    refine ⟨s3,?_⟩
    rw [hs0,hs1,hs2,h0.1,hB9,h2.1]
  · left
    refine ⟨s2,?_⟩
    rw [hs0,hs1,h0.1,hB14]

theorem actual_seven_nine_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[7,9,16]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change columnSum d L 0=7 at h0
  change columnSum d L 1=9 at h1
  change columnSum d L 2=16 at h2
  have hp4 : wordPrefix (columnSum d L) 4=[7,9,16,columnSum d L 3] := by
    rw [(threeLargeSecondAccepted% prefix_four),h0,h1,h2]
  have hip := ((threeLargeSecondAccepted% image_four) q K L d
    (by omega) hcols).trans hp4
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [7,9,16,columnSum d L 3] ha hK ho hip
    rcases seven_nine_sixteen_nongrowing_source
      (columnSum d L 3) (wordPrefix q 4) hno with ⟨rest,hs⟩ | ⟨rest,hs⟩
    · have hbad := congrArg (fun xs : List Nat => xs.take 2) hs
      change wordPrefix q 2=[3,14] at hbad
      exact actual_three_large_second_impossible (t-1) K 14 e
        (by omega) (by decide) he hbad
    · have hbad := congrArg (fun xs : List Nat => xs.take 3) hs
      change wordPrefix q 3=[3,9,18] at hbad
      exact actual_three_nine_eighteen_impossible (t-1) K e
        (by omega) he hbad
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hframe := growing_four_frame 7 9 16 (columnSum d L 3)
      (by decide) (by decide) q K ha hK ho1 hip
    obtain ⟨A,u,_s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons hframe.2
    obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
    have hAform := growing_source_balance 7 2 1 A u v
      (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
    rw [hAform.2,hAform.1] at he1
    rw [hAform.1] at hy1
    have hbound := growing_output_bounds 2 u 16 B v hu hv hy1 he1
    omega

private theorem fifteen_nine_twelve_nongrowing_source
    (D : Nat) (s : List Nat)
    (h : NoOverflow [15,9,12,D] s 0 0) :
    (∃ rest, s=7::9::16::rest) ∨
    (∃ rest, s=7::14::15::rest) := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=7 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 15 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (fifteenNineSplit% nine_zero_one_complete_sources) B w hB hw hy1 he1
  rcases h1 with ⟨hB9,hw1,hlow⟩ | ⟨hB14,hw1,hlow⟩
  · rw [hlow,hw1] at tail1
    obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
    have h2 : C=16 ∧ v=0 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 12 C 0 1 v
        (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2
    left
    refine ⟨s3,?_⟩
    rw [hs0,hs1,hs2,h0.1,hB9,h2.1]
  · rw [hlow,hw1] at tail1
    obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
    have h2 : C=15 ∧ v=1 ∧ SevenColumn.carry C 1=1 := by
      simpa using nongrowing_inverse_unique 12 C 1 1 v
        (by decide) (by decide) (by decide) hC (by decide) hv hy2 he2
    right
    refine ⟨s3,?_⟩
    rw [hs0,hs1,hs2,h0.1,hB14,h2.1]

theorem actual_fifteen_nine_twelve_nongrowing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[15,9,12]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 3=[7,14,15] ∧ t-1<t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change columnSum d L 0=15 at h0
  change columnSum d L 1=9 at h1
  change columnSum d L 2=12 at h2
  have hp4 : wordPrefix (columnSum d L) 4=[15,9,12,columnSum d L 3] := by
    rw [(threeLargeSecondAccepted% prefix_four),h0,h1,h2]
  have hip := ((threeLargeSecondAccepted% image_four) q K L d
    (by omega) hcols).trans hp4
  have hhead : nextColumns q K 0=15 := (hcols 0 (by omega)).trans h0
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 4 [15,9,12,columnSum d L 3] ha hK ho hip
  rcases fifteen_nine_twelve_nongrowing_source
    (columnSum d L 3) (wordPrefix q 4) hno with ⟨rest,hs⟩ | ⟨rest,hs⟩
  · have hbad := congrArg (fun xs : List Nat => xs.take 3) hs
    change wordPrefix q 3=[7,9,16] at hbad
    exact False.elim (actual_seven_nine_sixteen_impossible
      (t-1) K e (by omega) he hbad)
  · have hgood := congrArg (fun xs : List Nat => xs.take 3) hs
    change wordPrefix q 3=[7,14,15] at hgood
    exact ⟨e,K,he,hKL,hw,hcols,ho,hgood,by omega⟩

theorem actual_seven_fourteen_fifteen_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[7,14,15]) :
    ∃ e K a b, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 4≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ a<2 ∧ b<2 ∧
      wordPrefix (columnSum e K) 3=[16,7+9*a,8+9*b] ∧ t-1<t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change columnSum d L 0=7 at h0
  change columnSum d L 1=14 at h1
  change columnSum d L 2=15 at h2
  have hp4 : wordPrefix (columnSum d L) 4=[7,14,15,columnSum d L 3] := by
    rw [(threeLargeSecondAccepted% prefix_four),h0,h1,h2]
  have hip := ((threeLargeSecondAccepted% image_four) q K L d
    (by omega) hcols).trans hp4
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [7,14,15,columnSum d L 3] ha hK ho hip
    obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have hAform : A=3 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 7 A 0 0 z
        (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
    rw [hAform.2.2,hAform.2.1] at tail0
    obtain ⟨B,w,s2,hs1,hB,hw1,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
    have hBform : B=17 ∧ w=0 ∧ SevenColumn.carry B 0=1 := by
      simpa using nongrowing_inverse_unique 14 B 0 1 w
        (by decide) (by decide) (by decide) hB (by decide) hw1 hy1 he1
    have hs : wordPrefix q 4=3::17::s2 := by
      rw [hs0,hs1,hAform.1,hBform.1]
    have hbad := congrArg (fun xs : List Nat => xs.take 2) hs
    change wordPrefix q 2=[3,17] at hbad
    exact False.elim (actual_three_large_second_impossible (t-1) K 17 e
      (by omega) (by decide) he hbad)
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,ho1] using hw
    have hframe := growing_four_frame 7 14 15 (columnSum d L 3)
      (by decide) (by decide) q K ha hK ho1 hip
    obtain ⟨A,a,s1,hs0,hA,ha1,hy0,he0,tail0⟩ := overflow_uncons hframe.2
    obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
    obtain ⟨_C,c,_s3,_hs2,_hC,hc1,hy2,_he2,_tail2⟩ := overflow_uncons tail1
    have hAform := growing_source_balance 7 7 1 A a b
      (by decide) (by decide) (by decide) hA ha1 hb hy0 he0 hy1
    rw [hAform.2,hAform.1] at he1
    rw [hAform.1] at hy1
    have hBform := growing_source_balance 7 8 a B b c
      (by decide) (by decide) ha1 hB hb hc1 hy1 he1 hy2
    have hs : segment q 1 3=(7+9*a)::(8+9*b)::s2 := by
      rw [hs0,hs1,hAform.1,hBform.1]
    have hq1 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have hq2 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
    change q 1=7+9*a at hq1
    change q 2=8+9*b at hq2
    have hgood : wordPrefix q 3=[16,7+9*a,8+9*b] := by
      change [q 0,q 1,q 2]=_
      rw [hframe.1,hq1,hq2]
    exact ⟨e,K,a,b,he,hKL,hK,hw,hcols,ho1,ha1,hb,hgood,by omega⟩

def FifteenNineTwelveActualHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 5≤L ∧
  wordPrefix (columnSum d L) 3=[15,9,12] ∧
  ∃ e K f J a b,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 5≤K ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 4≤J ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 3=[7,14,15] ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum f J) 3=[16,7+9*a,8+9*b] ∧
    t-1<t ∧ (t-1)-1<t-1

theorem actual_fifteen_nine_twelve_two_step_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[15,9,12]) :
    FifteenNineTwelveActualHistory t L d := by
  obtain ⟨e,K,he,hKL,heWidth,heMap,heMode,hePrefix,heAge⟩ :=
    actual_fifteen_nine_twelve_nongrowing_predecessor t L d hL hd hp
  obtain ⟨f,J,a,b,hf,hJK,hJ,hfWidth,hfMap,hfMode,ha,hb,hfPrefix,hfAge⟩ :=
    actual_seven_fourteen_fifteen_growing_predecessor
      (t-1) K e (by omega) he hePrefix
  exact ⟨hd,hL,hp,e,K,f,J,a,b,he,hKL,by omega,hf,hJK,hJ,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge⟩

end Actual196FifteenNineTwelveIncoming

#print axioms Actual196FifteenNineTwelveIncoming.actual_three_nine_eighteen_impossible
#print axioms Actual196FifteenNineTwelveIncoming.actual_seven_nine_sixteen_impossible
#print axioms Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_nongrowing_predecessor
#print axioms Actual196FifteenNineTwelveIncoming.actual_seven_fourteen_fifteen_growing_predecessor
#print axioms Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_two_step_history
