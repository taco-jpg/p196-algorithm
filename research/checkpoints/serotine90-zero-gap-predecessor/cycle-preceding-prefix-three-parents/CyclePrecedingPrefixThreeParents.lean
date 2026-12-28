import P196.Foundations.LychrelDigitSums
import P196.Agent104P620Witness.ActualPrefix
import P196.Direct196Nongrowth.CycleClosingPrefixActualExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The saved six-parent row is reduced using two saved empty rows and the
actual closing-prefix exclusion. All row equalities are uncompiled
ordinary-decide source copied from existing saved data, with no inverse
or rank evaluation during construction. Three unresolved actual parent
prefixes remain; this theorem does not close the original cycle root. -/
namespace P196.Direct196Nongrowth.CyclePrecedingPrefixThreeParents
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem saved_preceding_parents :
    prefixPredecessors [1,7,11,5,0] =
      [[10,6,5,0,0],[10,6,14,0,0],[10,6,14,9,9],
       [10,15,5,0,0],[10,15,14,0,0],[10,15,14,9,9]] := by
  decide

private theorem saved_empty_first :
    prefixPredecessors [10,6,5,0,0] = [] := by
  decide

private theorem saved_empty_second :
    prefixPredecessors [10,15,14,0,0] = [] := by
  decide

private theorem actual_clocks (t : Nat) (ht : 5 ≤ t) :
    4 ≤ t - 1 ∧ t - 1 + 1 = t ∧ t - 2 + 1 = t - 1 := by
  omega

private theorem previous_width_lower (q : Nat → Nat) (W V r : Nat)
    (hV : r + 1 ≤ V) (hw : nextWidth q W = V) : r ≤ W := by
  unfold nextWidth at hw
  split at hw <;> omega

private theorem short_width_cases (L : Nat) (hL : 5 ≤ L) (hNot : ¬ 9 ≤ L) :
    L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by
  omega

private theorem prefix_five_fields (q : Nat → Nat) (a b c d e : Nat)
    (h : wordPrefix q 5 = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  change [q 0,q 1,q 2,q 3,q 4] = [a,b,c,d,e] at h
  obtain ⟨h0,h⟩ := List.cons.inj h
  obtain ⟨h1,h⟩ := List.cons.inj h
  obtain ⟨h2,h⟩ := List.cons.inj h
  obtain ⟨h3,h⟩ := List.cons.inj h
  exact ⟨h0,h1,h2,h3,(List.cons.inj h).1⟩

private theorem preceding_width_nine (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L)
    (h0 : q 0 = 1) (h1 : q 1 = 7) (h2 : q 2 = 11)
    (h3 : q 3 = 5) (h4 : q 4 = 0) : 9 ≤ L := by
  by_contra hNot
  rcases short_width_cases L hL hNot with hFive | hSix | hSeven | hEight
  · subst L
    have hs := hq.2.2.2.1 0 (by decide)
    change q 0 = q 4 at hs
    rw [h0,h4] at hs
    exact (by decide : (1 : Nat) ≠ 0) hs
  · subst L
    have hs := hq.2.2.2.1 1 (by decide)
    change q 1 = q 4 at hs
    rw [h1,h4] at hs
    exact (by decide : (7 : Nat) ≠ 0) hs
  · subst L
    have hs := hq.2.2.2.1 2 (by decide)
    change q 2 = q 4 at hs
    rw [h2,h4] at hs
    exact (by decide : (11 : Nat) ≠ 0) hs
  · subst L
    have hs := hq.2.2.2.1 3 (by decide)
    change q 3 = q 4 at hs
    rw [h3,h4] at hs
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

private theorem prefix_map (q r : Nat → Nat)
    (hMap : ∀ i, i < 5 → q i = r i) :
    wordPrefix q 5 = wordPrefix r 5 := by
  change [q 0,q 1,q 2,q 3,q 4] = [r 0,r 1,r 2,r 3,r 4]
  rw [hMap 0 (by decide),hMap 1 (by decide),hMap 2 (by decide),
    hMap 3 (by decide),hMap 4 (by decide)]

theorem numeric_one_seven_eleven_five_zero_three_parents
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L)
    (hWord : wordPrefix (columnSum d L) 5 = [1,7,11,5,0]) :
    ∃ b K, Canonical (orbit n (t - 1)) b K ∧ 8 ≤ K ∧
      carry (columnSum b K) K = 1 ∧ L = K + 1 ∧
      (∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i) ∧
      (wordPrefix (columnSum b K) 5 = [10,6,14,0,0] ∨
       wordPrefix (columnSum b K) 5 = [10,6,14,9,9] ∨
       wordPrefix (columnSum b K) 5 = [10,15,14,9,9]) := by
  let w : Nat → Nat := columnSum d L
  have hw : Admissible L w :=
    NormalizationBridge.canonical_admissible (orbit n t) d L hd
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := prefix_five_fields w 1 7 11 5 0 hWord
  have hL9 := preceding_width_nine w L hw hL hw0 hw1 hw2 hw3 hw4
  obtain ⟨hAge,hBStep,hCStep⟩ := actual_clocks t ht
  obtain ⟨b,K,hb⟩ := canonical_exists (orbit n (t - 1))
    (orbit_positive n hn (t - 1))
  have hdNext : Canonical (orbit n ((t - 1) + 1)) d L := by
    rw [hBStep]
    exact hd
  obtain ⟨hWidthB,hMapB⟩ := canonical_next_map n (t - 1) b d K L hb hdNext
  have hK8 : 8 ≤ K :=
    previous_width_lower (columnSum b K) K L 8 hL9 hWidthB
  have hK5 : 5 ≤ K := Nat.le_trans (by decide : 5 ≤ 8) hK8
  have hbA : Admissible K (columnSum b K) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) b K hb
  have hPrefixB := prefix_map (nextColumns (columnSum b K) K) (columnSum d L)
    (fun i hi => hMapB i (Nat.lt_of_lt_of_le hi hL))
  have hMemB := actual_mem_prefixPredecessors (columnSum b K) K 5
    hbA (by decide) hK5
  rw [hPrefixB,hWord,saved_preceding_parents] at hMemB
  have hCases :
      wordPrefix (columnSum b K) 5 = [10,6,5,0,0] ∨
      wordPrefix (columnSum b K) 5 = [10,6,14,0,0] ∨
      wordPrefix (columnSum b K) 5 = [10,6,14,9,9] ∨
      wordPrefix (columnSum b K) 5 = [10,15,5,0,0] ∨
      wordPrefix (columnSum b K) 5 = [10,15,14,0,0] ∨
      wordPrefix (columnSum b K) 5 = [10,15,14,9,9] := by
    simpa only [List.mem_cons,List.mem_singleton] using hMemB
  obtain ⟨c,M,hc⟩ := canonical_exists (orbit n (t - 2))
    (orbit_positive n hn (t - 2))
  have hbNext : Canonical (orbit n ((t - 2) + 1)) b K := by
    rw [hCStep]
    exact hb
  obtain ⟨hWidthC,hMapC⟩ := canonical_next_map n (t - 2) c b M K hc hbNext
  have hM7 : 7 ≤ M :=
    previous_width_lower (columnSum c M) M K 7 hK8 hWidthC
  have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 7) hM7
  have hcA : Admissible M (columnSum c M) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 2)) c M hc
  have hPrefixC := prefix_map (nextColumns (columnSum c M) M) (columnSum b K)
    (fun i hi => hMapC i (Nat.lt_of_lt_of_le hi hK5))
  have hMemC := actual_mem_prefixPredecessors (columnSum c M) M 5
    hcA (by decide) hM5
  rw [hPrefixC] at hMemC
  have hRemaining :
      wordPrefix (columnSum b K) 5 = [10,6,14,0,0] ∨
      wordPrefix (columnSum b K) 5 = [10,6,14,9,9] ∨
      wordPrefix (columnSum b K) 5 = [10,15,14,9,9] := by
    rcases hCases with hEmpty0 | hKeep0 | hKeep1 | hClosing | hEmpty1 | hKeep2
    · have hBad := hMemC
      rw [hEmpty0,saved_empty_first] at hBad
      cases hBad
    · exact Or.inl hKeep0
    · exact Or.inr (Or.inl hKeep1)
    · exact False.elim
        (CycleClosingPrefixActualExclusion.numeric_no_ten_fifteen_five_zero_zero
          n (t - 1) hn hAge b K hb hK5 hClosing)
    · have hBad := hMemC
      rw [hEmpty1,saved_empty_second] at hBad
      cases hBad
    · exact Or.inr (Or.inr hKeep2)
  have hB0 : columnSum b K 0 = 10 := by
    rcases hRemaining with h0 | h1 | h2
    · exact (prefix_five_fields (columnSum b K) 10 6 14 0 0 h0).1
    · exact (prefix_five_fields (columnSum b K) 10 6 14 9 9 h1).1
    · exact (prefix_five_fields (columnSum b K) 10 15 14 9 9 h2).1
  have hGrow : carry (columnSum b K) K = 1 :=
    OverflowNormalizationNine.outer_large_overflow (columnSum b K) K hbA
      (by simpa only [hB0] using (Nat.le_refl 10))
  have hWidth : L = K + 1 := hWidthB.symm.trans (by
    simp only [nextWidth,hGrow,Nat.one_ne_zero,if_false])
  exact ⟨b,K,hb,hK8,hGrow,hWidth,hMapB,hRemaining⟩

#print axioms numeric_one_seven_eleven_five_zero_three_parents
end P196.Direct196Nongrowth.CyclePrecedingPrefixThreeParents
