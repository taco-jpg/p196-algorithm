import Lean
import P196.Actual196TwoFourteenPZeroAOneSixteenNine

/-! SOURCE_ONLY_UNCOMPILED. Global actual7811 exclusion, W>=5.
All9-valued inverse alternatives retained; accepted head-one exclusions reused. -/
namespace P196.Actual196NongrowthAdjacency.SevenEightElevenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

macro "sevenEightCP154[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneNextBit
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "sevenEightCP159[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneSixteenNine
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_00_inverse_two_zero_two"
  (← IO.getStderr).flush

private theorem inverse_two_zero_two (s : List Nat)
    (h : SevenColumn.NoOverflow [2,0,2] s 0 0) : s=[1,0,1] := by
  have computed : SevenColumn.noOverflowPred [2,0,2] 0 0=[[1,0,1]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_01_inverse_two_zero_three"
  (← IO.getStderr).flush

private theorem inverse_two_zero_three (s : List Nat)
    (h : SevenColumn.NoOverflow [2,0,3] s 0 0) : s=[1,0,1] := by
  have computed : SevenColumn.noOverflowPred [2,0,3] 0 0=[[1,0,1]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_02_inverse_four_zero_four"
  (← IO.getStderr).flush

private theorem inverse_four_zero_four (s : List Nat)
    (h : SevenColumn.NoOverflow [4,0,4] s 0 0) : s=[2,0,2] := by
  have computed : SevenColumn.noOverflowPred [4,0,4] 0 0=[[2,0,2]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_03_inverse_four_zero_seven"
  (← IO.getStderr).flush

private theorem inverse_four_zero_seven (s : List Nat)
    (h : SevenColumn.NoOverflow [4,0,7] s 0 0) : s=[2,0,3] := by
  have computed : SevenColumn.noOverflowPred [4,0,7] 0 0=[[2,0,3]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_04_inverse_eight_zero_nine"
  (← IO.getStderr).flush

private theorem inverse_eight_zero_nine (s : List Nat)
    (h : SevenColumn.NoOverflow [8,0,9] s 0 0) : s=[4,0,4] := by
  have computed : SevenColumn.noOverflowPred [8,0,9] 0 0=[[4,0,4]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_05_inverse_eight_zero_fourteen"
  (← IO.getStderr).flush

private theorem inverse_eight_zero_fourteen (s : List Nat)
    (h : SevenColumn.NoOverflow [8,0,14] s 0 0) : s=[4,0,7] := by
  have computed : SevenColumn.noOverflowPred [8,0,14] 0 0=[[4,0,7]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_06_inverse_three_fourteen_five"
  (← IO.getStderr).flush

private theorem inverse_three_fourteen_five (s : List Nat)
    (h : SevenColumn.NoOverflow [3,14,5] s 0 0) : s=[1,17,2] := by
  have computed : SevenColumn.noOverflowPred [3,14,5] 0 0=[[1,17,2]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_07_inverse_seven_eight_eleven"
  (← IO.getStderr).flush

private theorem inverse_seven_eight_eleven (s : List Nat)
    (h : SevenColumn.NoOverflow [7,8,11] s 0 0) : s=[3,14,5] := by
  have computed : SevenColumn.noOverflowPred [7,8,11] 0 0=[[3,14,5]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  exact List.mem_singleton.mp mem

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_08_inverse_sixteen_one_nine"
  (← IO.getStderr).flush

private theorem inverse_sixteen_one_nine (s : List Nat)
    (h : SevenColumn.NoOverflow [16,1,9] s 0 0) :
    s=[8,0,9] ∨ s=[8,0,14] := by
  have computed : SevenColumn.noOverflowPred [16,1,9] 0 0=
      [[8,0,9],[8,0,14]] := by decide
  have mem := h.mem_noOverflowPred
  rw [computed] at mem
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_09_actual_one_zero_one_impossible"
  (← IO.getStderr).flush

private theorem actual_one_zero_one_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[1,0,1]) : False := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change columnSum d W 0=1 at h0
  change columnSum d W 1=0 at h1
  change columnSum d W 2=1 at h2
  have four : wordPrefix (columnSum d W) 4=[1,0,1,columnSum d W 3] := by
    rw [prefix_four,h0,h1,h2]
  exact Actual196FourteenSourceEighteenOneGrowingContinuation.actual_one_zero_small_impossible
    k W 1 (columnSum d W 3) d hW (by decide) hcanon four

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_10_actual_two_zero_two_impossible"
  (← IO.getStderr).flush

private theorem actual_two_zero_two_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[2,0,2]) : False := by
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[2,0,2] →
      DecimalDigits.carry q K=0 := by
    intro q K ad room image
    exact short_forward_nongrowing 2 [0,2] (by decide) (by decide)
      (fun s h => sevenEightCP159[growing_second_below_head_impossible]
        2 0 [2] s (by decide) (by decide) (by decide) h)
      q K ad (by change 3≤K; exact room) image
  obtain ⟨e,K,can,width,_next,_join,_zero,word⟩ :=
    sevenEightCP154[actual_nongrowing_three]
      k W 2 0 2 1 0 1 d (by omega) hcanon hprefix mode inverse_two_zero_two
  exact actual_one_zero_one_impossible (k-1) K e (by omega) can word

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_11_actual_two_zero_three_impossible"
  (← IO.getStderr).flush

private theorem actual_two_zero_three_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[2,0,3]) : False := by
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[2,0,3] →
      DecimalDigits.carry q K=0 := by
    intro q K ad room image
    exact short_forward_nongrowing 2 [0,3] (by decide) (by decide)
      (fun s h => sevenEightCP159[growing_second_below_head_impossible]
        2 0 [3] s (by decide) (by decide) (by decide) h)
      q K ad (by change 3≤K; exact room) image
  obtain ⟨e,K,can,width,_next,_join,_zero,word⟩ :=
    sevenEightCP154[actual_nongrowing_three]
      k W 2 0 3 1 0 1 d (by omega) hcanon hprefix mode inverse_two_zero_three
  exact actual_one_zero_one_impossible (k-1) K e (by omega) can word

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_12_actual_four_zero_four_impossible"
  (← IO.getStderr).flush

private theorem actual_four_zero_four_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[4,0,4]) : False := by
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[4,0,4] →
      DecimalDigits.carry q K=0 := by
    intro q K ad room image
    exact short_forward_nongrowing 4 [0,4] (by decide) (by decide)
      (fun s h => sevenEightCP159[growing_second_below_head_impossible]
        4 0 [4] s (by decide) (by decide) (by decide) h)
      q K ad (by change 3≤K; exact room) image
  obtain ⟨e,K,can,width,_next,_join,_zero,word⟩ :=
    sevenEightCP154[actual_nongrowing_three]
      k W 4 0 4 2 0 2 d (by omega) hcanon hprefix mode inverse_four_zero_four
  exact actual_two_zero_two_impossible (k-1) K e (by omega) can word

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_13_actual_four_zero_seven_impossible"
  (← IO.getStderr).flush

private theorem actual_four_zero_seven_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[4,0,7]) : False := by
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[4,0,7] →
      DecimalDigits.carry q K=0 := by
    intro q K ad room image
    exact short_forward_nongrowing 4 [0,7] (by decide) (by decide)
      (fun s h => sevenEightCP159[growing_second_below_head_impossible]
        4 0 [7] s (by decide) (by decide) (by decide) h)
      q K ad (by change 3≤K; exact room) image
  obtain ⟨e,K,can,width,_next,_join,_zero,word⟩ :=
    sevenEightCP154[actual_nongrowing_three]
      k W 4 0 7 2 0 3 d (by omega) hcanon hprefix mode inverse_four_zero_seven
  exact actual_two_zero_three_impossible (k-1) K e (by omega) can word

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_14_actual_eight_zero_nine_impossible"
  (← IO.getStderr).flush

private theorem actual_eight_zero_nine_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[8,0,9]) : False := by
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[8,0,9] →
      DecimalDigits.carry q K=0 := by
    intro q K ad room image
    exact short_forward_nongrowing 8 [0,9] (by decide) (by decide)
      (fun s h => sevenEightCP159[growing_second_below_head_impossible]
        8 0 [9] s (by decide) (by decide) (by decide) h)
      q K ad (by change 3≤K; exact room) image
  obtain ⟨e,K,can,width,_next,_join,_zero,word⟩ :=
    sevenEightCP154[actual_nongrowing_three]
      k W 8 0 9 4 0 4 d (by omega) hcanon hprefix mode inverse_eight_zero_nine
  exact actual_four_zero_four_impossible (k-1) K e (by omega) can word

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_15_actual_eight_zero_fourteen_impossible"
  (← IO.getStderr).flush

private theorem actual_eight_zero_fourteen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[8,0,14]) : False := by
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[8,0,14] →
      DecimalDigits.carry q K=0 := by
    intro q K ad room image
    exact short_forward_nongrowing 8 [0,14] (by decide) (by decide)
      (fun s h => sevenEightCP159[growing_second_below_head_impossible]
        8 0 [14] s (by decide) (by decide) (by decide) h)
      q K ad (by change 3≤K; exact room) image
  obtain ⟨e,K,can,width,_next,_join,_zero,word⟩ :=
    sevenEightCP154[actual_nongrowing_three]
      k W 8 0 14 4 0 7 d (by omega) hcanon hprefix mode inverse_eight_zero_fourteen
  exact actual_four_zero_seven_impossible (k-1) K e (by omega) can word

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_16_actual_sixteen_one_nine_impossible"
  (← IO.getStderr).flush

private theorem actual_sixteen_one_nine_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[16,1,9]) : False := by
  have positive := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,width,join⟩ :=
    ZeroGapASecondActual.previous_columns k W d positive hcanon
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ can
  have maximum : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 4≤K := by omega
  have image := (image_three (columnSum e K) K W d (by omega) join).trans hprefix
  have head := congrArg (fun s : List Nat => s.getD 0 0) image
  change nextColumns (columnSum e K) K 0=16 at head
  have zero := forward_head_gt_ten_nongrowing (columnSum e K) K ad (by omega)
  have same : K=W := by simpa [nextWidth,zero] using width
  have relation := nongrowing_prefix (columnSum e K) K 3 [16,1,9]
    ad (by omega) zero image
  rcases inverse_sixteen_one_nine _ relation with word | word
  · exact actual_eight_zero_nine_impossible (k-1) K e (by omega) can word
  · exact actual_eight_zero_fourteen_impossible (k-1) K e (by omega) can word

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_17_actual_three_fourteen_five_impossible"
  (← IO.getStderr).flush

private theorem actual_three_fourteen_five_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[3,14,5]) : False := by
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[3,14,5] →
      DecimalDigits.carry q K=0 := by
    intro q K ad room image
    have dead : ∀ s, SevenColumn.OverflowTail [14,5] s 12 1 1 → False := by
      intro s h
      obtain ⟨A,p,_s,_hs,_hA,hp,_hy,hv,_tail⟩ := overflow_uncons h
      simp only [SevenColumn.lowDigit] at hv
      omega
    exact short_forward_nongrowing 3 [14,5] (by decide) (by decide)
      dead q K ad (by change 3≤K; exact room) image
  obtain ⟨e,K,can,width,_next,_join,_zero,word⟩ :=
    sevenEightCP154[actual_nongrowing_three]
      k W 3 14 5 1 17 2 d (by omega) hcanon hprefix mode inverse_three_fourteen_five
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  change columnSum e K 0=1 at h0
  change columnSum e K 1=17 at h1
  have positive := actual_width_four_positive (k-1) K e (by omega) can
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (k-1) K e positive (by omega) can h0 (by omega)

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_18_growing_scalar"
  (← IO.getStderr).flush

private theorem growing_scalar
    (A B p q : Nat) (hA : A<19) (hB : B<19) (hp : p<2) (hq : q<2)
    (first : 8=(A+1)%10+(16+p)%10)
    (port : (A+q)/10=p)
    (second : 11=(B+(A+1)/10)%10+(A+q)%10) : A=1 ∧ B=9 := by
  have bound := Nat.mod_lt (B+(A+1)/10) (by decide : 0<10)
  omega

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_19_seven_eight_eleven_growing_source"
  (← IO.getStderr).flush

private theorem seven_eight_eleven_growing_source
    (w : Nat) (s : List Nat)
    (h : SevenColumn.OverflowTail [8,11,w] s 16 1 1) :
    s.getD 0 0=1 ∧ s.getD 1 0=9 := by
  obtain ⟨A,p,_s1,hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  have first : 8=(A+1)%10+(16+p)%10 := by
    simpa only [SevenColumn.lowDigit] using hv0
  have port : (A+q)/10=p := by
    simpa only [SevenColumn.carry] using hy1
  have second : 11=(B+(A+1)/10)%10+(A+q)%10 := by
    simpa only [SevenColumn.lowDigit,SevenColumn.carry] using hv1
  obtain ⟨a,b⟩ := growing_scalar A B p q hA hB hp hq first port second
  rw [hs0,hs1]
  exact ⟨a,b⟩

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_20_actual196_seven_eight_eleven_impossible"
  (← IO.getStderr).flush

theorem actual196_seven_eight_eleven_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[7,8,11]) : False := by
  have positive := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,width,join⟩ :=
    ZeroGapASecondActual.previous_columns k W d positive hcanon
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ can
  have maximum : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 4≤K := by omega
  have image3 := (image_three (columnSum e K) K W d (by omega) join).trans hprefix
  by_cases zero : DecimalDigits.carry (columnSum e K) K=0
  · have same : K=W := by simpa [nextWidth,zero] using width
    have relation := nongrowing_prefix (columnSum e K) K 3 [7,8,11]
      ad (by omega) zero image3
    have word := inverse_seven_eight_eleven _ relation
    exact actual_three_fourteen_five_impossible (k-1) K e (by omega) can word
  · have bound := DecimalDigits.carry_bounded
      (columnSum e K) K ad.2.2.1 K (Nat.le_refl K)
    have one : DecimalDigits.carry (columnSum e K) K=1 := by omega
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
    change columnSum d W 0=7 at h0
    change columnSum d W 1=8 at h1
    change columnSum d W 2=11 at h2
    have four : wordPrefix (columnSum d W) 4=[7,8,11,columnSum d W 3] := by
      rw [prefix_four,h0,h1,h2]
    have image4 := (image_four (columnSum e K) K W d (by omega) join).trans four
    obtain ⟨headRaw,tailRaw⟩ := growing_four_frame
      7 8 11 (columnSum d W 3) (by decide) (by decide)
      (columnSum e K) K ad room one image4
    have head : columnSum e K 0=16 := by
      simpa only [Nat.reduceAdd] using headRaw
    have tail : SevenColumn.OverflowTail [8,11,columnSum d W 3]
        (segment (columnSum e K) 1 3) 16 1 1 := by
      simpa only [Nat.reduceAdd] using tailRaw
    obtain ⟨second,third⟩ := seven_eight_eleven_growing_source
      (columnSum d W 3) (segment (columnSum e K) 1 3) tail
    change columnSum e K 1=1 at second
    change columnSum e K 2=9 at third
    have word : wordPrefix (columnSum e K) 3=[16,1,9] := by
      rw [prefix_three,head,second,third]
    have five : 5≤K := by
      by_cases large : 5≤K
      · exact large
      · exfalso
        have K4 : K=4 := by omega
        have sym := ad.2.2.2.1 1 (by omega)
        have same : columnSum e K 1=columnSum e K 2 := by
          simpa only [K4,Nat.reduceSub] using sym
        omega
    exact actual_sixteen_one_nine_impossible (k-1) K e five can word

#eval do
  IO.eprintln "GLOBAL7811_DECL_MARKER_21_after_public"
  (← IO.getStderr).flush

end P196.Actual196NongrowthAdjacency.SevenEightElevenExclusion

#print axioms P196.Actual196NongrowthAdjacency.SevenEightElevenExclusion.actual196_seven_eight_eleven_impossible
