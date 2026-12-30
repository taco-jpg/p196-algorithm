import P196.Direct196Nongrowth.ThreeTwelveNineOneGrowingIncoming

/-!
SOURCE_ONLY_NOT_NATIVE_ACCEPTED.
The two third-zero incoming alternatives are excluded on the SAME actual
rows. Their first predecessor is [6,9,0,0] or [6,9,0,5]. Growing input to
that row is ruled out by the accepted growing_output_bounds API.
Nongrowth either contradicts fourth zero immediately or gives [3,4,10,2].
The latter actual row has no nongrowing predecessor by the accepted
actual_one_large_impossible API, and its growing fourth cannot be two.
No finite lookup, numerical inverse search or extra caller clock is used.
-/

namespace TwelveEighteenZeroSmallFourthExclusion

open DecimalDigits FoldedDecimal NormalizationBridge Lychrel196
  SevenColumnProjection Actual196FourteenSourceNineReturnSlice
  Actual196BSecondNongrowingRootOneNongrowingUniqueness
  Actual196BSecondNongrowingRootOneGrowingRestriction
  ThreeTwelveNineOneGrowingIncoming
  P196.Prefix10171.Branch1279Transport
open SevenColumn (NoOverflow OverflowTail)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

private theorem three_four_ten_delayed
    (X A B C : Nat) (bitA : A < 2) (bitB : B < 2) (bitC : C < 2)
    (high : (X+C)/10 = B)
    (emit : 10 = (X+A)%10 + (1+9*A+B)%10) :
    8 ≤ (X+C)%10 := by
  have casesA : A = 0 ∨ A = 1 := by omega
  have casesB : B = 0 ∨ B = 1 := by omega
  have residue0 := Nat.mod_lt X (by decide : 0 < 10)
  have residue1 := Nat.mod_lt (X+1) (by decide : 0 < 10)
  rcases casesA with rfl | rfl <;> rcases casesB with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.add_zero] at emit
  all_goals omega

private theorem three_four_ten_two_growing_impossible
    (s : List Nat) (h : OverflowTail [4,10,2] s 12 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ :=
    Actual196FourteenSourceNineReturnSlice.overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceNineReturnSlice.overflow_uncons tail
  obtain ⟨c,u,_s3,_hs3,_hc,hu,hy3,hv3,_tail3⟩ :=
    Actual196FourteenSourceNineReturnSlice.overflow_uncons tail2
  obtain ⟨aeq,alow⟩ := growing_source_balance 3 1 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  have emission : 10 = (b+z)%10 + (1+9*z+w)%10 := by
    simpa only [alow,aeq,SevenColumn.lowDigit] using hv2
  have high : (b+u)/10 = w := hy3
  have delayed := three_four_ten_delayed b z w u hz hw hu high emission
  simp only [SevenColumn.lowDigit] at hv3
  omega

private theorem three_four_nongrowing_pair
    (s : List Nat) (h : NoOverflow [3,4] s 0 0) : s = [1,12] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons h
  obtain ⟨a0eq,z0eq,low0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  change a0 = 1 at a0eq
  change z0 = 1 at z0eq
  rw [low0,z0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail0
  obtain ⟨a1eq,_z1eq,_low1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  change a1 = 12 at a1eq
  cases tail1
  rw [hs0,hs1,a0eq,a1eq]

/-- The small fourth is incompatible with either mode of the SAME actual
predecessor; width supplies every positive-time requirement. -/
theorem actual_three_four_ten_two_impossible
    (t L : Nat) (d : Nat → Nat) (width : 5 ≤ L)
    (can : Canonical (orbit 196 t) d L)
    (front : wordPrefix (columnSum d L) 4 = [3,4,10,2]) : False := by
  have age : 0 < t := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,canE,widthE,colsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d age can
  let q := columnSum e K
  have adm : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K = L at widthE
  have maxWidth : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have fit : 4 ≤ K := by omega
  have image4 : wordPrefix (nextColumns q K) 4 = [3,4,10,2] :=
    (image_four q K L d (by omega) colsE).trans front
  by_cases ng : carry q K = 0
  · have sameWidth : K = L := by simpa only [nextWidth,ng,if_pos rfl] using widthE
    have head : columnSum d L 0 = 3 := by
      have h := congrArg (fun w : List Nat => w.getD 0 0) front
      exact h
    have second : columnSum d L 1 = 4 := by
      have h := congrArg (fun w : List Nat => w.getD 1 0) front
      exact h
    have target2 : wordPrefix (columnSum d L) 2 = [3,4] := by
      rw [prefix_two,head,second]
    have image2 : wordPrefix (nextColumns q K) 2 = [3,4] :=
      (image_two q K L d (by omega) colsE).trans target2
    have no := nongrowing_prefix q K 2 [3,4] adm (by omega) ng image2
    have shape := three_four_nongrowing_pair _ no
    have digits : q 0 = 1 ∧ q 1 = 12 := by
      simpa only [prefix_two,List.cons.injEq,and_true] using shape
    have olderAge := actual_width_four_positive (t-1) K e (by omega) canE
    exact actual_one_large_impossible (t-1) K e olderAge (by omega)
      canE digits.1 (by omega)
  · have bit := carry_bounded q K adm.2.2.1 K (Nat.le_refl K)
    have growing : carry q K = 1 := by omega
    have frame := growing_four_frame 3 4 10 2 (by decide) (by decide)
      q K adm fit growing image4
    exact three_four_ten_two_growing_impossible _ frame.2


private theorem twelve_eighteen_zero_nongrowing_source
    (F : Nat) (s : List Nat) (fourth : F = 1 ∨ F = 10)
    (h : NoOverflow [12,18,0,F] s 0 0) :
    ∃ V, (V = 0 ∨ V = 5) ∧ s = [6,9,0,V] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons h
  obtain ⟨a0eq,z0eq,low0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  change a0 = 6 at a0eq
  change z0 = 0 at z0eq
  rw [low0,z0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,_ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail0
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
  have a1eq : a1 = 9 := by omega
  have z1eq : z1 = 0 := by omega
  rw [a1eq,z1eq] at tail1
  change NoOverflow [0,F] _ 0 0 at tail1
  obtain ⟨a2,z2,_s3,hs2,_ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
  have a2eq : a2 = 0 := by omega
  have z2eq : z2 = 0 := by omega
  rw [a2eq,z2eq] at tail2
  change NoOverflow [F] _ 0 0 at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail2
  obtain ⟨a3eq,_z3eq,_low3⟩ := nongrowing_inverse_unique F a3 0 0 z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have small : a3 = 0 ∨ a3 = 5 := by
    rcases fourth with one | ten
    · rw [one] at a3eq
      change a3 = 0 at a3eq
      exact Or.inl a3eq
    · rw [ten] at a3eq
      change a3 = 5 at a3eq
      exact Or.inr a3eq
  cases tail3
  exact ⟨a3,small,by rw [hs0,hs1,hs2,hs3,a0eq,a1eq,a2eq]⟩

private theorem six_nine_zero_growing_impossible
    (V : Nat) (s : List Nat)
    (h : OverflowTail [9,0,V] s 15 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ :=
    Actual196FourteenSourceNineReturnSlice.overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ :=
    Actual196FourteenSourceNineReturnSlice.overflow_uncons tail
  obtain ⟨aeq,alow⟩ := growing_source_balance 6 3 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  have high : SevenColumn.carry (3+9*z) w = z := by
    simpa only [aeq] using hy2
  have emission :
      0 = SevenColumn.lowDigit b z + SevenColumn.lowDigit (3+9*z) w := by
    simpa only [alow,aeq] using hv2
  have bound := growing_output_bounds 3 z 0 b w hz hw high emission
  omega

private theorem six_nine_zero_nongrowing_source
    (V : Nat) (s : List Nat) (fourth : V = 0 ∨ V = 5)
    (h : NoOverflow [6,9,0,V] s 0 0) :
    V = 5 ∧ s = [3,4,10,2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons h
  obtain ⟨a0eq,z0eq,low0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  change a0 = 3 at a0eq
  change z0 = 0 at z0eq
  rw [low0,z0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail0
  obtain ⟨a1eq,z1eq,low1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [low1,z1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
  have a2eq : a2 = 10 := by omega
  have z2eq : z2 = 0 := by omega
  rw [a2eq,z2eq] at tail2
  change NoOverflow [V] _ 1 0 at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail2
  have five : V = 5 := by
    rcases fourth with zero | five
    · rw [zero] at hv3
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    · exact five
  rw [five] at hv3
  obtain ⟨a3eq,_z3eq,_low3⟩ := nongrowing_inverse_unique 5 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  change a3 = 2 at a3eq
  cases tail3
  exact ⟨five,by rw [hs0,hs1,hs2,hs3,a0eq,a1eq,a2eq,a3eq]⟩

/-- Both third-zero/fourth-small alternatives are excluded by SAME actual
predecessors. Every time requirement is derived from the carried widths. -/
theorem actual_twelve_eighteen_zero_small_fourth_impossible
    (t L F : Nat) (d : Nat → Nat) (width : 5 ≤ L)
    (fourth : F = 1 ∨ F = 10)
    (can : Canonical (orbit 196 t) d L)
    (front : wordPrefix (columnSum d L) 4 = [12,18,0,F]) : False := by
  have age : 0 < t := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,canE,widthE,colsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d age can
  let q := columnSum e K
  have adm : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K = L at widthE
  have image4 : wordPrefix (nextColumns q K) 4 = [12,18,0,F] :=
    (image_four q K L d (by omega) colsE).trans front
  have head : nextColumns q K 0 = 12 := by
    have h := congrArg (fun w : List Nat => w.getD 0 0) image4
    exact h
  have ng := forward_head_gt_ten_nongrowing q K adm (by omega)
  have sameWidth : K = L := by
    simpa only [nextWidth,ng,if_pos rfl] using widthE
  have no := nongrowing_prefix q K 4 [12,18,0,F] adm (by omega) ng image4
  obtain ⟨V,small,shape⟩ := twelve_eighteen_zero_nongrowing_source F _ fourth no
  have ageE := actual_width_four_positive (t-1) K e (by omega) canE
  obtain ⟨f,J,canF,widthF,colsF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) K e ageE canE
  let r := columnSum f J
  have admF : Admissible J r := canonical_admissible _ _ _ canF
  change nextWidth r J = K at widthF
  have maxWidth : nextWidth r J ≤ J+1 := by
    unfold nextWidth
    split <;> omega
  have fit : 4 ≤ J := by omega
  have imageF : wordPrefix (nextColumns r J) 4 = [6,9,0,V] :=
    (image_four r J K e (by omega) colsF).trans shape
  have ngF := short_forward_nongrowing 6 [9,0,V]
    (by decide) (by decide) (six_nine_zero_growing_impossible V)
    r J admF (by change 4 ≤ J; exact fit) imageF
  have sameWidthF : J = K := by
    simpa only [nextWidth,ngF,if_pos rfl] using widthF
  have noF := nongrowing_prefix r J 4 [6,9,0,V] admF fit ngF imageF
  have selected := six_nine_zero_nongrowing_source V _ small noF
  exact actual_three_four_ten_two_impossible ((t-1)-1) J f
    (by omega) canF selected.2

/-- The original actual carrier with its SAME stored predecessor narrowed to
the surviving nonzero-third row. -/
def ActualThreeTwelveNineOneNonzeroData
    (t L : Nat) (d : Nat → Nat) : Prop :=
  5 ≤ L ∧
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 4 = [3,12,9,1] ∧
  0 < t ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    Admissible K (columnSum e K) ∧
    PhysicalStep (columnSum e K) (columnSum d L) K L ∧
    ThreeTwelveNineOneGrowingData (columnSum d L) (columnSum e K) L K ∧
    wordPrefix (columnSum e K) 4 = [12,18,9,10]

/-- Retain the whole supplied history and the SAME predecessor. Only its
already-carried third-zero alternatives are removed. -/
theorem supplied_three_twelve_nine_one_nonzero
    (t L : Nat) (d : Nat → Nat)
    (data : ActualThreeTwelveNineOneGrowingData t L d) :
    ActualThreeTwelveNineOneGrowingData t L d ∧
      ActualThreeTwelveNineOneNonzeroData t L d := by
  have whole := data
  rcases data with ⟨width,can,front,age,e,K,canE,admE,edge,incoming⟩
  have wholeIncoming := incoming
  rcases incoming with
    ⟨_adm,_edge,_width,_front,_growing,_next,fit,
      B,D,E,bitB,bitD,_bitE,order,_center,sourceFront,
      _low1,_low2,_low3,_low4,_high1,_high2,_high3,_high4⟩
  have oneB : B = 1 := by
    by_contra notOne
    have zeroB : B = 0 := by omega
    have badFront :
        wordPrefix (columnSum e K) 4 = [12,18,0,1+9*D] := by
      simpa only [zeroB,Nat.mul_zero] using sourceFront
    have fourth : 1+9*D = 1 ∨ 1+9*D = 10 := by omega
    exact actual_twelve_eighteen_zero_small_fourth_impossible
      (t-1) K (1+9*D) e (by omega) fourth canE badFront
  have oneD : D = 1 := by omega
  have selected : wordPrefix (columnSum e K) 4 = [12,18,9,10] := by
    simpa only [oneB,oneD,Nat.reduceMul,Nat.reduceAdd] using sourceFront
  exact ⟨whole,width,can,front,age,e,K,canE,admE,edge,wholeIncoming,selected⟩

end TwelveEighteenZeroSmallFourthExclusion
