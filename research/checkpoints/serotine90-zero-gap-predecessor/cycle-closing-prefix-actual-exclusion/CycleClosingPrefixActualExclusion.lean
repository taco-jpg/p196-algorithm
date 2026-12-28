import P196.Foundations.LychrelDigitSums
import P196.Agent104P620Witness.ActualPrefix
import P196.Direct196Nongrowth.TwoEarlierPrefixesForcedGrowing

/-! SOURCE_ONLY_UNCOMPILED.
The exact unique predecessor row is copied from the saved17-cycle input.
No inverse or rank evaluator was executed during source construction.
Actual positive-seed age and canonical maps exclude this one closing
prefix; unresolved side exits of the saved cycle are not ranked here. -/
namespace P196.Direct196Nongrowth.CycleClosingPrefixActualExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem saved_closing_predecessors :
    prefixPredecessors [10,15,5,0,0] = [[5,7,12,9,9]] := by
  decide

private theorem actual_clocks (t : Nat) (ht : 4 ≤ t) :
    3 ≤ t - 1 ∧ t - 1 + 1 = t ∧ t - 2 + 1 = t - 1 ∧
      (t - 1) - 1 = t - 2 := by
  omega

private theorem previous_width_lower (q : Nat → Nat) (W V r : Nat)
    (hV : r + 1 ≤ V) (hw : nextWidth q W = V) : r ≤ W := by
  unfold nextWidth at hw
  split at hw <;> omega

private theorem short_width_cases (L : Nat) (hL : 5 ≤ L) (hNot : ¬ 8 ≤ L) :
    L = 5 ∨ L = 6 ∨ L = 7 := by
  omega

private theorem closing_prefix_fields (q : Nat → Nat)
    (h : wordPrefix q 5 = [10,15,5,0,0]) :
    q 0 = 10 ∧ q 1 = 15 ∧ q 2 = 5 ∧ q 3 = 0 ∧ q 4 = 0 := by
  change [q 0,q 1,q 2,q 3,q 4] = [10,15,5,0,0] at h
  obtain ⟨h0,h⟩ := List.cons.inj h
  obtain ⟨h1,h⟩ := List.cons.inj h
  obtain ⟨h2,h⟩ := List.cons.inj h
  obtain ⟨h3,h⟩ := List.cons.inj h
  exact ⟨h0,h1,h2,h3,(List.cons.inj h).1⟩

private theorem closing_width_eight (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L)
    (h0 : q 0 = 10) (h1 : q 1 = 15) (h2 : q 2 = 5) (h4 : q 4 = 0) :
    8 ≤ L := by
  by_contra hNot
  rcases short_width_cases L hL hNot with hFive | hSix | hSeven
  · subst L
    have hs := hq.2.2.2.1 0 (by decide)
    change q 0 = q 4 at hs
    rw [h0,h4] at hs
    exact (by decide : (10 : Nat) ≠ 0) hs
  · subst L
    have hs := hq.2.2.2.1 1 (by decide)
    change q 1 = q 4 at hs
    rw [h1,h4] at hs
    exact (by decide : (15 : Nat) ≠ 0) hs
  · subst L
    have hs := hq.2.2.2.1 2 (by decide)
    change q 2 = q 4 at hs
    rw [h2,h4] at hs
    exact (by decide : (5 : Nat) ≠ 0) hs

private theorem canonical_next_map
    (n s : Nat) (b d : Nat → Nat) (K L : Nat)
    (hb : Canonical (orbit n s) b K)
    (hd : Canonical (orbit n (s + 1)) d L) :
    nextWidth (columnSum b K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i := by
  let q : Nat → Nat := columnSum b K
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n s) b q K hb
    (fun _ _ => rfl)
  have hdStep : Canonical (step (orbit n s)) d L := hd
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n s)) f d (nextWidth q K) L hf hdStep
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by rw [hw]; exact hi)).symm.trans
    (hcols i (by rw [hw]; exact hi))

theorem numeric_no_ten_fifteen_five_zero_zero
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L)
    (hWord : wordPrefix (columnSum d L) 5 = [10,15,5,0,0]) : False := by
  let z : Nat → Nat := columnSum d L
  have hz : Admissible L z :=
    NormalizationBridge.canonical_admissible (orbit n t) d L hd
  obtain ⟨hz0,hz1,hz2,hz3,hz4⟩ := closing_prefix_fields z hWord
  have hL8 : 8 ≤ L := closing_width_eight z L hz hL hz0 hz1 hz2 hz4
  obtain ⟨hAge,hBStep,hCStep,hTwo⟩ := actual_clocks t ht
  obtain ⟨b,K,hb⟩ := canonical_exists (orbit n (t - 1))
    (orbit_positive n hn (t - 1))
  have hdNext : Canonical (orbit n ((t - 1) + 1)) d L := by
    rw [hBStep]
    exact hd
  obtain ⟨hWidthB,hMapB⟩ := canonical_next_map n (t - 1) b d K L hb hdNext
  have hK7 : 7 ≤ K :=
    previous_width_lower (columnSum b K) K L 7 hL8 hWidthB
  have hK5 : 5 ≤ K := Nat.le_trans (by decide : 5 ≤ 7) hK7
  have hbA : Admissible K (columnSum b K) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) b K hb
  have h0L : 0 < L := Nat.lt_of_lt_of_le (by decide : 0 < 8) hL8
  have h1L : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 8) hL8
  have h2L : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 8) hL8
  have h3L : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 8) hL8
  have h4L : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 8) hL8
  have hOutWord : wordPrefix (nextColumns (columnSum b K) K) 5 =
      [10,15,5,0,0] := by
    change [nextColumns (columnSum b K) K 0,nextColumns (columnSum b K) K 1,
      nextColumns (columnSum b K) K 2,nextColumns (columnSum b K) K 3,
      nextColumns (columnSum b K) K 4] = [10,15,5,0,0]
    rw [hMapB 0 h0L,hMapB 1 h1L,hMapB 2 h2L,hMapB 3 h3L,hMapB 4 h4L]
    exact hWord
  have hMem := actual_mem_prefixPredecessors (columnSum b K) K 5
    hbA (by decide) hK5
  rw [hOutWord,saved_closing_predecessors] at hMem
  have hBWord : wordPrefix (columnSum b K) 5 = [5,7,12,9,9] := by
    simpa only [List.mem_singleton] using hMem
  obtain ⟨c,M,hc⟩ := canonical_exists (orbit n (t - 2))
    (orbit_positive n hn (t - 2))
  have hbNext : Canonical (orbit n ((t - 2) + 1)) b K := by
    rw [hCStep]
    exact hb
  have hWidthC := (canonical_next_map n (t - 2) c b M K hc hbNext).1
  have hM6 : 6 ≤ M :=
    previous_width_lower (columnSum c M) M K 6 hK7 hWidthC
  have hcPrevious : Canonical (orbit n ((t - 1) - 1)) c M := by
    rw [hTwo]
    exact hc
  have hCore := TwoEarlierPrefixesForcedGrowing.two_earlier_prefixes_forced_growing
    n (t - 1) hn hAge c b M K hcPrevious hb hM6 (Or.inr hBWord)
  obtain ⟨_hGrow,_hWidth,_hMap,_hc0,_hc1,_hc2,_hc3,_hLast,
    _hLow,_hBackC,_hBackB,hNoClosing⟩ := hCore
  exact hNoClosing ((hMapB 3 h3L).trans hz3)

#print axioms numeric_no_ten_fifteen_five_zero_zero
end P196.Direct196Nongrowth.CycleClosingPrefixActualExclusion
