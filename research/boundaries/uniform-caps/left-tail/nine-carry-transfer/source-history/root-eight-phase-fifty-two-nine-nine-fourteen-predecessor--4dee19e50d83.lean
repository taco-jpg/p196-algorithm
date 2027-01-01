import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete phase52 predecessor of the SAME C9 first-row prefix.
All whole-word maps, reflected carries and terminal suffixes are literal.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyTwoNineNineFourteenPredecessor

private theorem bit_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem tail_bound (x : Nat) (X : List Nat)
    (h : bounded (x::X)) : bounded X :=
  fun v hv => h v (List.mem_cons_of_mem x hv)

private theorem reverse_bit (X : List Nat) (i : Nat)
    (h : bounded X) (hi : i≤1) : exitCarry X.reverse i≤1 :=
  exit_bound X.reverse i hi (fun v hv => h v (List.mem_reverse.mp hv))

private theorem reverse_cons (x : Nat) (X : List Nat) (i : Nat) :
    exitCarry (x::X).reverse i=(x+exitCarry X.reverse i)/10 := by
  simp only [List.reverse_cons,exit_append,exitCarry]

private theorem image_tail_bound (x : Nat) (X : List Nat) (a b : Nat)
    (h : bounded (aligned (x::X) a b)) :
    bounded (aligned X ((x+a)/10) b) := by
  intro v hv
  apply h v
  rw [aligned_cons]
  exact List.mem_cons_of_mem _ hv

private theorem image_reverse_cons (x : Nat) (X : List Nat) (a b j : Nat) :
    exitCarry (aligned (x::X) a b).reverse j=
      ((x+a)%10+(x+exitCarry X.reverse b)%10+
        exitCarry (aligned X ((x+a)/10) b).reverse j)/10 := by
  simp only [aligned_cons,reverse_cons]

private theorem scan_head (x : Nat) (X V : List Nat) (a b i j p t v : Nat)
    (h : paddedScan (aligned (x::X) a b) i j p t=v::V) :
    ((x+a)%10+(x+exitCarry X.reverse b)%10+i)%10+p=v := by
  have hh := congrArg (fun L : List Nat => L.headD 0) h
  simpa only [aligned_cons,padded_scan_cons,List.headD_cons] using hh

private theorem scan_tail (x : Nat) (X V : List Nat) (a b i j p t v : Nat)
    (h : paddedScan (aligned (x::X) a b) i j p t=v::V) :
    paddedScan (aligned X ((x+a)/10) b)
      (((x+a)%10+(x+exitCarry X.reverse b)%10+i)/10) j
      (((x+a)%10+(x+exitCarry X.reverse b)%10+
        exitCarry (aligned X ((x+a)/10) b).reverse j)%10) t=V := by
  have hh := congrArg List.tail h
  simpa only [aligned_cons,padded_scan_cons,List.tail_cons] using hh

private theorem pad_bound (X : List Nat) (hX : bounded X) :
    bounded (X++[16,16]) := by
  intro v hv
  rcases List.mem_append.mp hv with hv|hv
  · exact hX v hv
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> decide

private theorem pad_reverse (X : List Nat) :
    exitCarry (X++[16,16]).reverse 1=exitCarry X.reverse 1 := by
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,exit_append,exitCarry,
    Nat.reduceAdd,Nat.reduceDiv]

private theorem eleven_mod (s : Nat) (hs : s≤1) :
    (11+s)%10=1+s := by
  rcases bit_cases s hs with rfl|rfl <;> decide

private theorem seven_mod (s : Nat) (hs : s≤1) :
    (7+s)%10=7+s := by
  rcases bit_cases s hs with rfl|rfl <;> decide

private theorem sixteen_mod (s : Nat) (hs : s≤1) :
    (16+s)%10=6+s := by
  rcases bit_cases s hs with rfl|rfl <;> decide

private theorem first_five (x r s : Nat)
    (hlo : 4≤x) (hhi : x≤9) (hr : r≤1) (hs : s≤1)
    (hReverse : (x+r)/10=0)
    (hHead : ((x+1)%10+(x+r)%10)%10+7+
      (((x+1)%10+(x+r)%10+s)/10)=9) : x=5 ∧ r=0 := by
  have hx : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_cases r hr with rfl|rfl <;>
    rcases bit_cases s hs with rfl|rfl <;>
    constructor <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> omega

private theorem second_three_or_eight (x r s : Nat)
    (hhi : x≤9) (hr : r≤1) (hs : s≤1)
    (hReverse : (x+r)/10=0)
    (hHead : (x%10+(x+r)%10+1)%10+1+
      ((x%10+(x+r)%10+s)/10)=9) :
    (x=3 ∧ r=1) ∨ (x=8 ∧ r=0) := by
  by_cases hThree : x=3
  · subst x
    apply Or.inl
    refine ⟨rfl,?_⟩
    rcases bit_cases r hr with rfl|rfl <;>
      rcases bit_cases s hs with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> omega
  · apply Or.inr
    have hx : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 :=
      by omega
    constructor <;>
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases bit_cases r hr with rfl|rfl <;>
      rcases bit_cases s hs with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> (first | decide | omega)

private theorem after_three_thirteen (x r s : Nat)
    (hlo : 9≤x) (hhi : x≤13) (hr : r≤1) (hs : s≤1)
    (hReverse : (x+r)/10=1)
    (hHead : (x%10+(x+r)%10)%10+7+
      ((x%10+(x+r)%10+s)/10)=14) : x=13 ∧ r=1 := by
  have hx : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_cases r hr with rfl|rfl <;>
    rcases bit_cases s hs with rfl|rfl <;>
    constructor <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> omega

private theorem after_eight_eight (x r s : Nat)
    (hlo : 7≤x) (hhi : x≤9) (hr : r≤1) (hs : s≤1)
    (hReverse : (x+r)/10=0)
    (hHead : (x%10+(x+r)%10+1)%10+6+
      ((x%10+(x+r)%10+s)/10)=14) : x=8 ∧ r=0 := by
  have hx : x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hx with rfl|rfl|rfl <;>
    rcases bit_cases r hr with rfl|rfl <;>
    rcases bit_cases s hs with rfl|rfl <;>
    constructor <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;> omega

theorem phase52_nine_nine_fourteen_predecessor (X W : List Nat)
    (hXBound : bounded X) (hImageBound : bounded (aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hState : Terminal16State (X++[16,16]) 5)
    (hMap : paddedScan (aligned X 1 1) 0 1
      (7+exitCarry (aligned X 1 1).reverse 1) 4=
      9::9::14::(W++[10])) :
    ∃ Y : List Nat,
      X=5::8::8::Y ∧ bounded Y ∧ bounded (aligned Y 0 1) ∧
      exitCarry Y.reverse 1=0 ∧ Terminal16State (Y++[16,16]) 0 ∧
      paddedScan (aligned Y 0 1) 1 1
        (6+exitCarry (aligned Y 0 1).reverse 1) 4=W++[10] := by
  have hLength : X.length=W.length+3 := by
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,List.length_cons,
      List.length_append,List.length_nil] at hh
    omega
  have hXne : X≠[] := by
    intro hn
    simp only [hn,List.length_nil] at hLength
    omega
  obtain ⟨x,X1,hXWord⟩ := List.exists_cons_of_ne_nil hXne
  have hX1Length : X1.length=W.length+2 := by
    simp only [hXWord,List.length_cons] at hLength
    omega
  have hX1ne : X1≠[] := by
    intro hn
    simp only [hn,List.length_nil] at hX1Length
    omega
  obtain ⟨y,X2,hX1Word⟩ := List.exists_cons_of_ne_nil hX1ne
  have hX2Length : X2.length=W.length+1 := by
    simp only [hX1Word,List.length_cons] at hX1Length
    omega
  have hX2ne : X2≠[] := by
    intro hn
    simp only [hn,List.length_nil] at hX2Length
    omega
  obtain ⟨z,Y,hX2Word⟩ := List.exists_cons_of_ne_nil hX2ne
  have hX1Bound : bounded X1 :=
    tail_bound x X1 (by simpa only [hXWord] using hXBound)
  have hX2Bound : bounded X2 :=
    tail_bound y X2 (by simpa only [hX1Word] using hX1Bound)
  have hYBound : bounded Y :=
    tail_bound z Y (by simpa only [hX2Word] using hX2Bound)
  have hr1 := reverse_bit X1 1 hX1Bound (by decide)
  have hI1Raw : bounded (aligned X1 ((x+1)/10) 1) :=
    image_tail_bound x X1 1 1 (by simpa only [hXWord] using hImageBound)
  have hs1 := reverse_bit (aligned X1 ((x+1)/10) 1) 1 hI1Raw (by decide)
  have hxReverse : (x+exitCarry X1.reverse 1)/10=0 := by
    simpa only [hXWord,reverse_cons] using hReverse
  have hxBounds := terminal16_head_bounds (X++[16,16]) 5 hState
  have hxLower : 4≤x := by
    have hh := hxBounds.1
    simp only [hXWord,List.cons_append,List.headD_cons] at hh
    omega
  have hxUpper : x≤9 := by omega
  have hFirst := scan_head x X1 (9::14::(W++[10])) 1 1 0 1
    (7+exitCarry (aligned (x::X1) 1 1).reverse 1) 4 9
    (by simpa only [hXWord] using hMap)
  have hFirstScalar :
      ((x+1)%10+(x+exitCarry X1.reverse 1)%10)%10+7+
        (((x+1)%10+(x+exitCarry X1.reverse 1)%10+
          exitCarry (aligned X1 ((x+1)/10) 1).reverse 1)/10)=9 := by
    simpa only [image_reverse_cons,Nat.add_zero,Nat.add_assoc] using hFirst
  obtain ⟨hxFive,hX1Reverse⟩ :=
    first_five x (exitCarry X1.reverse 1)
      (exitCarry (aligned X1 ((x+1)/10) 1).reverse 1)
      hxLower hxUpper hr1 hs1 hxReverse hFirstScalar
  subst x
  have hI1 : bounded (aligned X1 0 1) := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hI1Raw
  have hI1Bit := reverse_bit (aligned X1 0 1) 1 hI1 (by decide)
  have hTail1 := scan_tail 5 X1 (9::14::(W++[10])) 1 1 0 1
    (7+exitCarry (aligned (5::X1) 1 1).reverse 1) 4 9
    (by simpa only [hXWord] using hMap)
  have hMap1 : paddedScan (aligned X1 0 1) 1 1
      (1+exitCarry (aligned X1 0 1).reverse 1) 4=9::14::(W++[10]) := by
    simpa only [hX1Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,eleven_mod _ hI1Bit] using hTail1
  have hState1 : Terminal16State (X1++[16,16]) 0 :=
    terminal16_normal_step (X1++[16,16]) 5 5
      (by simpa only [hXWord,List.cons_append] using hState)
      (by decide) (by decide)
  have hr2 := reverse_bit X2 1 hX2Bound (by decide)
  have hI2Raw : bounded (aligned X2 ((y+0)/10) 1) :=
    image_tail_bound y X2 0 1 (by simpa only [hX1Word] using hI1)
  have hs2 := reverse_bit (aligned X2 ((y+0)/10) 1) 1 hI2Raw (by decide)
  have hyReverse : (y+exitCarry X2.reverse 1)/10=0 := by
    simpa only [hX1Word,reverse_cons] using hX1Reverse
  have hyUpper : y≤9 := by omega
  have hSecond := scan_head y X2 (14::(W++[10])) 0 1 1 1
    (1+exitCarry (aligned (y::X2) 0 1).reverse 1) 4 9
    (by simpa only [hX1Word] using hMap1)
  have hSecondScalar :
      (y%10+(y+exitCarry X2.reverse 1)%10+1)%10+1+
        ((y%10+(y+exitCarry X2.reverse 1)%10+
          exitCarry (aligned X2 ((y+0)/10) 1).reverse 1)/10)=9 := by
    simpa only [image_reverse_cons,Nat.add_zero,Nat.add_assoc] using hSecond
  have hRows := second_three_or_eight y (exitCarry X2.reverse 1)
    (exitCarry (aligned X2 ((y+0)/10) 1).reverse 1)
    hyUpper hr2 hs2 hyReverse hSecondScalar
  have hState2 : Terminal16State (X2++[16,16]) y := by
    have hh := terminal16_normal_step (X2++[16,16]) 0 y
      (by simpa only [hX1Word,List.cons_append] using hState1)
      (Nat.zero_le y) (by omega)
    simpa only [Nat.sub_zero] using hh
  have hrY := reverse_bit Y 1 hYBound (by decide)
  rcases hRows with hLow|hHigh
  · rcases hLow with ⟨rfl,hX2Reverse⟩
    have hI2 : bounded (aligned X2 0 1) := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hI2Raw
    have hI2Bit := reverse_bit (aligned X2 0 1) 1 hI2 (by decide)
    have hTail2 := scan_tail 3 X2 (14::(W++[10])) 0 1 1 1
      (1+exitCarry (aligned (3::X2) 0 1).reverse 1) 4 9
      (by simpa only [hX1Word] using hMap1)
    have hMap2 : paddedScan (aligned X2 0 1) 0 1
        (7+exitCarry (aligned X2 0 1).reverse 1) 4=14::(W++[10]) := by
      simpa only [hX2Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        Nat.add_zero,seven_mod _ hI2Bit] using hTail2
    have hIYRaw : bounded (aligned Y ((z+0)/10) 1) :=
      image_tail_bound z Y 0 1 (by simpa only [hX2Word] using hI2)
    have hsY := reverse_bit (aligned Y ((z+0)/10) 1) 1 hIYRaw (by decide)
    have hzReverse : (z+exitCarry Y.reverse 1)/10=1 := by
      simpa only [hX2Word,reverse_cons] using hX2Reverse
    have hzLower : 9≤z := by omega
    have hzBounds := terminal16_head_bounds (X2++[16,16]) 3 hState2
    have hzUpper : z≤13 := by
      have hh := hzBounds.2
      simp only [hX2Word,List.cons_append,List.headD_cons] at hh
      exact hh
    have hThird := scan_head z Y (W++[10]) 0 1 0 1
      (7+exitCarry (aligned (z::Y) 0 1).reverse 1) 4 14
      (by simpa only [hX2Word] using hMap2)
    have hThirdScalar :
        (z%10+(z+exitCarry Y.reverse 1)%10)%10+7+
          ((z%10+(z+exitCarry Y.reverse 1)%10+
            exitCarry (aligned Y ((z+0)/10) 1).reverse 1)/10)=14 := by
      simpa only [image_reverse_cons,Nat.add_zero,Nat.add_assoc] using hThird
    obtain ⟨hzThirteen,hYReverse⟩ :=
      after_three_thirteen z (exitCarry Y.reverse 1)
        (exitCarry (aligned Y ((z+0)/10) 1).reverse 1)
        hzLower hzUpper hrY hsY hzReverse hThirdScalar
    subst z
    have hBadState : Terminal16State ((3+10)::(Y++[16,16])) 3 := by
      simpa only [hX2Word,List.cons_append] using hState2
    exact False.elim (terminal16_excess_reverse_impossible (Y++[16,16]) 3
      hBadState (pad_bound Y hYBound) (by rw [pad_reverse]; exact hYReverse))
  · rcases hHigh with ⟨rfl,hX2Reverse⟩
    have hI2 : bounded (aligned X2 0 1) := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hI2Raw
    have hI2Bit := reverse_bit (aligned X2 0 1) 1 hI2 (by decide)
    have hTail2 := scan_tail 8 X2 (14::(W++[10])) 0 1 1 1
      (1+exitCarry (aligned (8::X2) 0 1).reverse 1) 4 9
      (by simpa only [hX1Word] using hMap1)
    have hMap2 : paddedScan (aligned X2 0 1) 1 1
        (6+exitCarry (aligned X2 0 1).reverse 1) 4=14::(W++[10]) := by
      simpa only [hX2Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        Nat.add_zero,sixteen_mod _ hI2Bit] using hTail2
    have hIYRaw : bounded (aligned Y ((z+0)/10) 1) :=
      image_tail_bound z Y 0 1 (by simpa only [hX2Word] using hI2)
    have hsY := reverse_bit (aligned Y ((z+0)/10) 1) 1 hIYRaw (by decide)
    have hzReverse : (z+exitCarry Y.reverse 1)/10=0 := by
      simpa only [hX2Word,reverse_cons] using hX2Reverse
    have hzUpper : z≤9 := by omega
    have hzBounds := terminal16_head_bounds (X2++[16,16]) 8 hState2
    have hzLower : 7≤z := by
      have hh := hzBounds.1
      simp only [hX2Word,List.cons_append,List.headD_cons] at hh
      omega
    have hThird := scan_head z Y (W++[10]) 0 1 1 1
      (6+exitCarry (aligned (z::Y) 0 1).reverse 1) 4 14
      (by simpa only [hX2Word] using hMap2)
    have hThirdScalar :
        (z%10+(z+exitCarry Y.reverse 1)%10+1)%10+6+
          ((z%10+(z+exitCarry Y.reverse 1)%10+
            exitCarry (aligned Y ((z+0)/10) 1).reverse 1)/10)=14 := by
      simpa only [image_reverse_cons,Nat.add_zero,Nat.add_assoc] using hThird
    obtain ⟨hzEight,hYReverse⟩ :=
      after_eight_eight z (exitCarry Y.reverse 1)
        (exitCarry (aligned Y ((z+0)/10) 1).reverse 1)
        hzLower hzUpper hrY hsY hzReverse hThirdScalar
    subst z
    have hIY : bounded (aligned Y 0 1) := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hIYRaw
    have hIYBit := reverse_bit (aligned Y 0 1) 1 hIY (by decide)
    have hTail3 := scan_tail 8 Y (W++[10]) 0 1 1 1
      (6+exitCarry (aligned (8::Y) 0 1).reverse 1) 4 14
      (by simpa only [hX2Word] using hMap2)
    refine ⟨Y,?_,hYBound,hIY,hYReverse,?_,?_⟩
    · simp only [hXWord,hX1Word,hX2Word]
    · exact terminal16_normal_step (Y++[16,16]) 8 8
        (by simpa only [hX2Word,List.cons_append] using hState2)
        (by decide) (by decide)
    · simpa only [hYReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
        Nat.add_zero,sixteen_mod _ hIYBit] using hTail3

/-- A complete phase52 output beginning with 9 and a coefficient at least6
forces a source beginning with 5 and a coefficient at least2. -/
theorem phase52_nine_large_second_predecessor
    (X W : List Nat) (c : Nat)
    (hXBound : bounded X) (hImageBound : bounded (aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hState : Terminal16State (X++[16,16]) 5)
    (hMap : paddedScan (aligned X 1 1) 0 1
      (7+exitCarry (aligned X 1 1).reverse 1) 4=9::c::W)
    (hc : 6≤c) :
    ∃ x Y, X=5::x::Y ∧ 2≤x := by
  have hXne : X≠[] := by
    intro hn
    have hz : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨x,U,hXWord⟩ := List.exists_cons_of_ne_nil hXne
  have hU : bounded U :=
    tail_bound x U (by simpa only [hXWord] using hXBound)
  have hUr := reverse_bit U 1 hU (by decide)
  have hIURaw : bounded (aligned U ((x+1)/10) 1) :=
    image_tail_bound x U 1 1 (by simpa only [hXWord] using hImageBound)
  have hIUr := reverse_bit (aligned U ((x+1)/10) 1) 1 hIURaw (by decide)
  have hxReverse : (x+exitCarry U.reverse 1)/10=0 := by
    simpa only [hXWord,reverse_cons] using hReverse
  have hxBounds := terminal16_head_bounds (X++[16,16]) 5 hState
  have hxLower : 4≤x := by
    have hh := hxBounds.1
    simp only [hXWord,List.cons_append,List.headD_cons] at hh
    omega
  have hxUpper : x≤9 := by omega
  have hFirst := scan_head x U (c::W) 1 1 0 1
    (7+exitCarry (aligned (x::U) 1 1).reverse 1) 4 9
    (by simpa only [hXWord] using hMap)
  have hFirstScalar :
      ((x+1)%10+(x+exitCarry U.reverse 1)%10)%10+7+
        (((x+1)%10+(x+exitCarry U.reverse 1)%10+
          exitCarry (aligned U ((x+1)/10) 1).reverse 1)/10)=9 := by
    simpa only [image_reverse_cons,Nat.add_zero,Nat.add_assoc] using hFirst
  obtain ⟨hxFive,hUReverse⟩ := first_five x (exitCarry U.reverse 1)
    (exitCarry (aligned U ((x+1)/10) 1).reverse 1)
    hxLower hxUpper hUr hIUr hxReverse hFirstScalar
  subst x
  have hIU : bounded (aligned U 0 1) := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hIURaw
  have hIUBit := reverse_bit (aligned U 0 1) 1 hIU (by decide)
  have hTail := scan_tail 5 U (c::W) 1 1 0 1
    (7+exitCarry (aligned (5::U) 1 1).reverse 1) 4 9
    (by simpa only [hXWord] using hMap)
  have hMapU : paddedScan (aligned U 0 1) 1 1
      (1+exitCarry (aligned U 0 1).reverse 1) 4=c::W := by
    simpa only [hUReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero,eleven_mod _ hIUBit] using hTail
  have hUne : U≠[] := by
    intro hn
    have hz : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hUReverse
    omega
  obtain ⟨y,Y,hUWord⟩ := List.exists_cons_of_ne_nil hUne
  have hY : bounded Y :=
    tail_bound y Y (by simpa only [hUWord] using hU)
  have hYr := reverse_bit Y 1 hY (by decide)
  have hIY : bounded (aligned Y (y/10) 1) := by
    simpa only [Nat.add_zero] using
      (image_tail_bound y Y 0 1 (by simpa only [hUWord] using hIU))
  have hIYr := reverse_bit (aligned Y (y/10) 1) 1 hIY (by decide)
  have hyLarge : 2≤y := by
    by_cases hySmall : y≤1
    · have hyMod : y%10=y := Nat.mod_eq_of_lt (by omega)
      have hyrMod : (y+exitCarry Y.reverse 1)%10=
          y+exitCarry Y.reverse 1 := Nat.mod_eq_of_lt (by omega)
      have hg : y%10+(y+exitCarry Y.reverse 1)%10≤3 := by
        simp only [hyMod,hyrMod]
        omega
      have hRearScalar :
          (y%10+(y+exitCarry Y.reverse 1)%10+
            exitCarry (aligned Y (y/10) 1).reverse 1)/10=0 := by omega
      have hImageZero : exitCarry (aligned U 0 1).reverse 1=0 := by
        simpa only [hUWord,image_reverse_cons,Nat.add_zero] using hRearScalar
      have hSecond := scan_head y Y W 0 1 1 1
        (1+exitCarry (aligned U 0 1).reverse 1) 4 c
        (by simpa only [hUWord] using hMapU)
      have hSecondScalar :
          (y%10+(y+exitCarry Y.reverse 1)%10+1)%10+1=c := by
        simpa only [Nat.add_zero,hImageZero,Nat.reduceAdd] using hSecond
      have hDigit : (y%10+(y+exitCarry Y.reverse 1)%10+1)%10=
          y%10+(y+exitCarry Y.reverse 1)%10+1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hDigit] at hSecondScalar
      omega
    · omega
  refine ⟨y,Y,?_,hyLarge⟩
  simp only [hXWord,hUWord]

#print axioms phase52_nine_nine_fourteen_predecessor
#print axioms phase52_nine_large_second_predecessor
end PhaseFiftyTwoNineNineFourteenPredecessor
end UniformCapLeftTailDynamics
