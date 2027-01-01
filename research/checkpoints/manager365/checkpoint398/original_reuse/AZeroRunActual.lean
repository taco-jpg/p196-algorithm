import P196.Direct196Overflow.AZeroRunCarry
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ForwardPrefix

/-!
Two predecessors of an actual late [14,14,0^n] row are selected on the
same ordinary196 trajectory. Both full next-column identities are kept.
The existing source guard removes only the alternate [16,0,0] entrance;
the surviving long nine-prefix is a necessary condition, not an exclusion.
-/
namespace Direct196Overflow.AZeroRunActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem prefix_from_values (q : Nat → Nat) (k : Nat) (w : List Nat)
    (hw : w.length = k) (h : ∀ i, i < k → q i = w.getD i 0) :
    wordPrefix q k = w := by
  have hlen : (wordPrefix q k).length = k := by
    rw [wordPrefix_eq_range_map,List.length_map,List.length_range]
  apply List.ext_getElem
  · rw [hlen,hw]
  · intro i hi hj
    have hi' : i < k := by simpa only [hlen] using hi
    have hp := ZeroGapBWhole.prefix_value q k (wordPrefix q k) rfl i hi'
    have he : (wordPrefix q k).getD i 0 = w.getD i 0 :=
      hp.symm.trans (h i hi')
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      Option.getD_some] using he

private theorem sevens_zero_prefix (q : Nat → Nat) (n : Nat)
    (h0 : q 0 = 7) (h1 : q 1 = 7)
    (hz : ∀ j, j < n → q (j + 2) = 0) :
    wordPrefix q (n + 2) = [7,7] ++ List.replicate n 0 := by
  apply prefix_from_values q (n + 2) ([7,7] ++ List.replicate n 0)
    (by simp <;> omega)
  intro i hi
  cases i with
  | zero => simpa using h0
  | succ i =>
      cases i with
      | zero => simpa using h1
      | succ j =>
          change q (j + 2) = (List.replicate n 0).getD j 0
          have hj : j < n := by omega
          simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hz j hj

private theorem sixteen_nines_prefix (q : Nat → Nat) (n : Nat)
    (h0 : q 0 = 16) (hn : ∀ j, j < n + 1 → q (j + 1) = 9) :
    wordPrefix q (n + 2) = [16] ++ List.replicate (n + 1) 9 := by
  apply prefix_from_values q (n + 2) ([16] ++ List.replicate (n + 1) 9)
    (by simp <;> omega)
  intro i hi
  cases i with
  | zero => simpa using h0
  | succ j =>
      change q (j + 1) = (List.replicate (n + 1) 9).getD j 0
      have hj : j < n + 1 := by omega
      simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hn j hj

/-- The original canonical row determines the two earlier actual rows.
The late guard is applied only at the same selected time t-2 source. -/
theorem actual_fourteens_zero_predecessors (t L n : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hn : 1 ≤ n) (hfit : n + 3 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (n + 2) =
      [14,14] ++ List.replicate n 0) :
    ∃ e f : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) (n + 2) =
        [7,7] ++ List.replicate n 0 ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum f (L - 1)) (n + 2) =
        [16] ++ List.replicate (n + 1) 9 ∧
      (∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i) := by
  have hd0 : columnSum d L 0 = 14 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) (n + 2)
      ([14,14] ++ List.replicate n 0) hp 0 (by omega)
  have hd1 : columnSum d L 1 = 14 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) (n + 2)
      ([14,14] ++ List.replicate n 0) hp 1 (by omega)
  have hdz : ∀ j, j < n → columnSum d L (j + 2) = 0 := by
    intro j hj
    have h := ZeroGapBWhole.prefix_value (columnSum d L) (n + 2)
      ([14,14] ++ List.replicate n 0) hp (j + 2) (by omega)
    change columnSum d L (j + 2) = (List.replicate n 0).getD j 0 at h
    simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using h
  obtain ⟨e,K,he,hWe,hcolsE⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let qe := columnSum e K
  change nextWidth qe K = L at hWe
  change ∀ i, i < L → nextColumns qe K i = columnSum d L i at hcolsE
  have hae : Admissible K qe := canonical_admissible _ _ _ he
  have hmaxE := Agent124.PrefixK.nextWidth_le_succ qe K
  have hfitE : n + 2 ≤ K := by omega
  have he0 : nextColumns qe K 0 = 14 := (hcolsE 0 (by omega)).trans hd0
  have he1 : nextColumns qe K 1 = 14 := (hcolsE 1 (by omega)).trans hd1
  have hez : ∀ j, j < n → nextColumns qe K (j + 2) = 0 := by
    intro j hj
    exact (hcolsE (j + 2) (by omega)).trans (hdz j hj)
  obtain ⟨hce,hqe0,hqe1,hqez⟩ :=
    AZeroRunCarry.fourteens_zero_source qe K n hae hfitE he0 he1 hez
  have hK : K = L := by simpa [nextWidth,hce] using hWe
  subst K
  change DecimalDigits.carry (columnSum e L) L = 0 at hce
  change columnSum e L 0 = 7 at hqe0
  change columnSum e L 1 = 7 at hqe1
  change ∀ j, j < n → columnSum e L (j + 2) = 0 at hqez
  change ∀ i, i < L →
    nextColumns (columnSum e L) L i = columnSum d L i at hcolsE
  have hpe := sevens_zero_prefix (columnSum e L) n hqe0 hqe1 hqez
  obtain ⟨f,K,hf,hWf,hcolsF⟩ :=
    ZeroGapASecondActual.previous_columns (t - 1) L e (by omega) he
  rw [show (t - 1) - 1 = t - 2 by omega] at hf
  let qf := columnSum f K
  change nextWidth qf K = L at hWf
  change ∀ i, i < L → nextColumns qf K i = columnSum e L i at hcolsF
  have haf : Admissible K qf := canonical_admissible _ _ _ hf
  have hmaxF := Agent124.PrefixK.nextWidth_le_succ qf K
  have hfitF : n + 2 ≤ K := by omega
  have hf0 : nextColumns qf K 0 = 7 := (hcolsF 0 (by omega)).trans hqe0
  have hf1 : nextColumns qf K 1 = 7 := (hcolsF 1 (by omega)).trans hqe1
  have hfz : ∀ j, j < n → nextColumns qf K (j + 2) = 0 := by
    intro j hj
    exact (hcolsF (j + 2) (by omega)).trans (hqez j hj)
  have hcf : DecimalDigits.carry qf K = 1 :=
    ANongrowthEntry.actual_sevens_successor_overflow (t - 2) K f
      (by omega) (by omega) hf hf0 hf1
  have hK : K = L - 1 := by
    have hw : K + 1 = L := by simpa [nextWidth,hcf] using hWf
    omega
  subst K
  change Admissible (L - 1) (columnSum f (L - 1)) at haf
  change DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 at hcf
  change nextColumns (columnSum f (L - 1)) (L - 1) 0 = 7 at hf0
  change nextColumns (columnSum f (L - 1)) (L - 1) 1 = 7 at hf1
  change ∀ j, j < n →
    nextColumns (columnSum f (L - 1)) (L - 1) (j + 2) = 0 at hfz
  change ∀ i, i < L →
    nextColumns (columnSum f (L - 1)) (L - 1) i =
      columnSum e L i at hcolsF
  obtain ⟨dW,W,hWcan,hWlow,_⟩ := numeric196_width_bounds (t - 2)
  have hWeq : W = L - 1 :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique hWcan hf).1
  have hwide : 6 ≤ L - 1 := by omega
  have hchoices := AZeroRunCarry.sevens_zero_initial_choices
    (columnSum f (L - 1)) (L - 1) haf hwide hcf hf0 hf1 (hfz 0 (by omega))
  have hpf3 : wordPrefix (columnSum f (L - 1)) 3 = [16,9,9] := by
    rcases hchoices with hbad | hgood
    · have hm := (ForwardPrefix.late_prefix_mem (t - 2) (L - 1) f hf
        (by omega)).2
      unfold Agent124.Forward.Mem at hm
      rw [hbad,AZeroRunCarry.excluded_1600] at hm
      exact False.elim (Bool.false_ne_true hm)
    · exact hgood
  have hqf0 : columnSum f (L - 1) 0 = 16 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum f (L - 1)) 3
      [16,9,9] hpf3 0 (by omega)
  have hqf1 : columnSum f (L - 1) 1 = 9 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum f (L - 1)) 3
      [16,9,9] hpf3 1 (by omega)
  have hnines := AZeroRunCarry.nine_zero_run (columnSum f (L - 1))
    (L - 1) n haf hfitF hcf hqf0 hqf1 hf1 hfz
  have hpf := sixteen_nines_prefix (columnSum f (L - 1)) n hqf0 hnines
  exact ⟨e,f,he,hce,hpe,hf,hcf,hpf,hcolsE,hcolsF⟩

#print axioms actual_fourteens_zero_predecessors

end Direct196Overflow.AZeroRunActual
