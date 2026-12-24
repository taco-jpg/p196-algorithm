import P196.Direct196Overflow.AZeroFollowerZero
import P196.Direct196Overflow.AZeroFollowerEleven
import P196.Direct196Overflow.AZeroSurvivingMiddle

/-!
A common actual selector for both surviving A follower branches. The
prefix/carry-run adapter is extracted from the pending FollowerZero source
6b0a4210, and the accepted RunActual selector supplies the original two
canonical predecessors and both complete transition maps.

The branch consumers use the existing local tail classifications and exact
H continuation on those SAME selected rows.
-/
namespace Direct196Overflow.AZeroTailHistory
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge
set_option autoImplicit false
set_option Elab.async false

private theorem zero_prefix_value (q : Nat → Nat) (m a j : Nat)
    (hp : wordPrefix q (m + 3) = [a,a] ++ List.replicate (m + 1) 0)
    (hj : j < m + 1) : q (j + 2) = 0 := by
  have hv := ZeroGapBWhole.prefix_value q (m + 3)
    ([a,a] ++ List.replicate (m + 1) 0) hp (j + 2) (by omega)
  change q (j + 2) = (List.replicate (m + 1) 0).getD j 0 at hv
  simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hv

private theorem tail_zero_prefix (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    wordPrefix q (m + 3) = [14,14] ++ List.replicate (m + 1) 0 := by
  have ht := congrArg (fun w : List Nat => w.take (m + 3)) hp
  have he : (wordPrefix q (m + 5)).take (m + 3) = wordPrefix q (m + 3) := by
    simp only [wordPrefix_eq_range_map,← List.map_take,List.take_range,
      Nat.min_eq_left (show m + 3 ≤ m + 5 by omega)]
  rw [he] at ht
  simpa [ZeroGapASecond.join,List.take_append,List.replicate_succ] using ht

private theorem tail_values (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    q (m + 3) = a ∧ q (m + 4) = b := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 3) 0 = a := by
      change (List.replicate m 0 ++ [a,b]).getD m 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 4) 0 = b := by
      change (List.replicate m 0 ++ [a,b]).getD (m + 1) 0 = b
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

/-- Select the same two actual predecessors for arbitrary tail a,b.
No follower-specific scalar restriction is used here. -/
theorem actual_tail_history (t L m a b : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hfit : m + 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    ∃ g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) g L ∧
      DecimalDigits.carry (columnSum g L) L = 0 ∧
      wordPrefix (columnSum g L) (m + 3) =
        [7,7] ++ List.replicate (m + 1) 0 ∧
      Canonical (orbit 196 (t - 2)) h (L - 1) ∧
      DecimalDigits.carry (columnSum h (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum h (L - 1)) (m + 3) =
        [16] ++ List.replicate (m + 2) 9 ∧
      (∀ j, j < L →
        nextColumns (columnSum g L) L j = columnSum d L j) ∧
      (∀ j, j < L →
        nextColumns (columnSum h (L - 1)) (L - 1) j = columnSum g L j) ∧
      columnSum g L (m + 2) = 0 ∧ columnSum d L (m + 2) = 0 ∧
      columnSum h (L - 1) (m + 2) = 9 ∧
      DecimalDigits.carry (columnSum h (L - 1)) (m + 3) = 1 ∧
      columnSum d L (m + 3) = a ∧ columnSum d L (m + 4) = b := by
  let qF := columnSum d L
  have hpF : wordPrefix qF (m + 3) =
      [14,14] ++ List.replicate (m + 1) 0 := tail_zero_prefix qF m a b hp
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg⟩ :=
    AZeroRunActual.actual_fourteens_zero_predecessors
      t L (m + 1) d ht (by omega) (by omega) hcan hpF
  let qG := columnSum g L
  let qH := columnSum h (L - 1)
  change DecimalDigits.carry qG L = 0 at hcg
  change DecimalDigits.carry qH (L - 1) = 1 at hch
  change wordPrefix qG (m + 3) = [7,7] ++ List.replicate (m + 1) 0 at hpg
  change wordPrefix qH (m + 3) = [16] ++ List.replicate (m + 2) 9 at hph
  change ∀ j, j < L → nextColumns qG L j = qF j at hgf
  change ∀ j, j < L → nextColumns qH (L - 1) j = qG j at hhg
  have hh0 : qH 0 = 16 := by
    simpa using ZeroGapBWhole.prefix_value qH (m + 3)
      ([16] ++ List.replicate (m + 2) 9) hph 0 (by omega)
  have hnines : ∀ j, j < m + 2 → qH (j + 1) = 9 := by
    intro j hj
    have hv := ZeroGapBWhole.prefix_value qH (m + 3)
      ([16] ++ List.replicate (m + 2) 9) hph (j + 1) (by omega)
    change qH (j + 1) = (List.replicate (m + 2) 9).getD j 0 at hv
    simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hv
  have hcarryrun : ∀ j, j ≤ m + 2 → DecimalDigits.carry qH (j + 1) = 1 := by
    intro j
    induction j with
    | zero =>
        intro _
        simp only [Nat.zero_add,DecimalDigits.carry,hh0,Nat.add_zero,Nat.reduceDiv]
    | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hv := hnines j (by omega)
        have hn : DecimalDigits.carry qH ((j + 1) + 1) = 1 := by
          change (qH (j + 1) + DecimalDigits.carry qH (j + 1)) / 10 = 1
          rw [hv,hprev]
        simpa only [Nat.succ_eq_add_one] using hn
  have hhprev : qH ((m + 3) - 1) = 9 := by
    simpa only [show m + 3 - 1 = m + 1 + 1 by omega]
      using hnines (m + 1) (by omega)
  have hhlo : DecimalDigits.carry qH (m + 3) = 1 := by
    simpa only [show m + 2 + 1 = m + 3 by omega]
      using hcarryrun (m + 2) (Nat.le_refl _)
  have hgzero : qG ((m + 3) - 1) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega]
      using zero_prefix_value qG m 7 m hpg (by omega)
  have hfzero : qF ((m + 3) - 1) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega]
      using zero_prefix_value qF m 14 m hpF (by omega)
  obtain ⟨hfa,hfb⟩ := tail_values qF m a b hp
  have hgzero' : qG (m + 2) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hgzero
  have hfzero' : qF (m + 2) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hfzero
  have hhprev' : qH (m + 2) = 9 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hhprev
  exact ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,hgzero',hfzero',hhprev',hhlo,hfa,hfb⟩
/-- The follower-zero row keeps its SAME two actual predecessors, now
with the exact surviving H continuation16,0 or16,9 and actual ports. -/
theorem actual_zero_tail_history (t L m a b : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hfit : m + 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b])
    (ha : a = 5 ∨ a = 14) (hb : b = 5 ∨ b = 14) :
    ∃ g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) g L ∧
      DecimalDigits.carry (columnSum g L) L = 0 ∧
      wordPrefix (columnSum g L) (m + 3) =
        [7,7] ++ List.replicate (m + 1) 0 ∧
      Canonical (orbit 196 (t - 2)) h (L - 1) ∧
      DecimalDigits.carry (columnSum h (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum h (L - 1)) (m + 3) =
        [16] ++ List.replicate (m + 2) 9 ∧
      (∀ j, j < L →
        nextColumns (columnSum g L) L j = columnSum d L j) ∧
      (∀ j, j < L →
        nextColumns (columnSum h (L - 1)) (L - 1) j = columnSum g L j) ∧
      a = 14 ∧ b = 14 ∧
      columnSum g L (m + 3) = 7 ∧ columnSum g L (m + 4) = 7 ∧
      DecimalDigits.carry (columnSum g L) (m + 3) = 0 ∧
      DecimalDigits.carry (columnSum g L) (m + 4) = 0 ∧
      DecimalDigits.carry (columnSum g L) (m + 5) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - (m + 3)) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - 1 - (m + 3)) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - 1 - (m + 4)) = 0 ∧
      columnSum h (L - 1) (m + 2) = 9 ∧
      DecimalDigits.carry (columnSum h (L - 1)) (m + 3) = 1 ∧
      columnSum h (L - 1) (m + 3) = 16 ∧
      ((columnSum h (L - 1) (m + 4) = 0 ∧
          DecimalDigits.carry (columnSum h (L - 1)) ((L - 1) - (m + 4)) = 0) ∨
       (columnSum h (L - 1) (m + 4) = 9 ∧
          DecimalDigits.carry (columnSum h (L - 1)) ((L - 1) - (m + 4)) = 1 ∧
          DecimalDigits.carry (columnSum h (L - 1))
            ((L - 1) - 1 - (m + 4)) = 1)) := by
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,hgz,hfz,hhprev,hhlo,hfa,hfb⟩ :=
    actual_tail_history t L m a b d ht hfit hcan hp
  have hag := canonical_admissible _ _ _ hg
  have hah := canonical_admissible _ _ _ hh
  have hprev : columnSum h (L - 1) ((m + 3) - 1) = 9 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hhprev
  have hgzero : columnSum g L ((m + 3) - 1) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hgz
  have hfzero : columnSum d L ((m + 3) - 1) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hfz
  have hA : columnSum d L (m + 3) = 5 ∨ columnSum d L (m + 3) = 14 := by
    rw [hfa]
    exact ha
  have hB : columnSum d L ((m + 3) + 1) = 5 ∨
      columnSum d L ((m + 3) + 1) = 14 := by
    rw [show m + 3 + 1 = m + 4 by omega,hfb]
    exact hb
  obtain ⟨hf14,hfnext14,hg7,hgnext7,hglow,hglownext,hglownext',
      hghigh,hghighnext,hghighnext'⟩ :=
    AZeroFollowerZero.same_zero_tail_fourteens
      (columnSum h (L - 1)) (columnSum g L) (columnSum d L)
      (L - 1) L (m + 3) hah hag (by omega) (by omega) (by omega)
      hch hcg hhg hgf hprev hhlo hgzero hfzero hA hB
  have ha14 : a = 14 := hfa.symm.trans hf14
  have hb14 : b = 14 := by
    rw [show m + 3 + 1 = m + 4 by omega,hfb] at hfnext14
    exact hfnext14
  have hgnext : columnSum g L (m + 4) = 7 := by
    simpa only [show m + 3 + 1 = m + 4 by omega] using hgnext7
  have hlownext : DecimalDigits.carry (columnSum g L) (m + 4) = 0 := by
    simpa only [show m + 3 + 1 = m + 4 by omega] using hglownext
  have hlownext' : DecimalDigits.carry (columnSum g L) (m + 5) = 0 := by
    simpa only [show m + 3 + 2 = m + 5 by omega] using hglownext'
  have hinner : DecimalDigits.carry (columnSum g L) (L - 1 - (m + 4)) = 0 := by
    simpa only [show m + 3 + 1 = m + 4 by omega] using hghighnext'
  have hout1 : nextColumns (columnSum h (L - 1)) (L - 1) (m + 3) = 7 :=
    (hhg (m + 3) (by omega)).trans hg7
  have hout2 : nextColumns (columnSum h (L - 1)) (L - 1) ((m + 3) + 1) = 7 := by
    simpa only [show m + 3 + 1 = m + 4 by omega]
      using (hhg (m + 4) (by omega)).trans hgnext
  have hH := AZeroSurvivingMiddle.overflow_seven_seven_source_cases
    (columnSum h (L - 1)) (L - 1) (m + 3) hah (by omega) (by omega)
    hch hprev hhlo hout1 hout2
  have hH' : columnSum h (L - 1) (m + 3) = 16 ∧
      ((columnSum h (L - 1) (m + 4) = 0 ∧
          DecimalDigits.carry (columnSum h (L - 1)) ((L - 1) - (m + 4)) = 0) ∨
       (columnSum h (L - 1) (m + 4) = 9 ∧
          DecimalDigits.carry (columnSum h (L - 1)) ((L - 1) - (m + 4)) = 1 ∧
          DecimalDigits.carry (columnSum h (L - 1))
            ((L - 1) - 1 - (m + 4)) = 1)) := by
    simpa only [show m + 3 + 1 = m + 4 by omega] using hH
  exact ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,ha14,hb14,hg7,hgnext,
    hglow,hlownext,hlownext',hghigh,hghighnext,hinner,hhprev,hhlo,hH'⟩

/-- The follower-eleven row uses the SAME selector, full maps, and actual
ports. Its surviving H continuation is11,7 or11,16. -/
theorem actual_eleven_tail_history (t L m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hfit : m + 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9]) :
    ∃ g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) g L ∧
      DecimalDigits.carry (columnSum g L) L = 0 ∧
      wordPrefix (columnSum g L) (m + 3) =
        [7,7] ++ List.replicate (m + 1) 0 ∧
      Canonical (orbit 196 (t - 2)) h (L - 1) ∧
      DecimalDigits.carry (columnSum h (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum h (L - 1)) (m + 3) =
        [16] ++ List.replicate (m + 2) 9 ∧
      (∀ j, j < L →
        nextColumns (columnSum g L) L j = columnSum d L j) ∧
      (∀ j, j < L →
        nextColumns (columnSum h (L - 1)) (L - 1) j = columnSum g L j) ∧
      columnSum h (L - 1) (m + 2) = 9 ∧
      DecimalDigits.carry (columnSum h (L - 1)) (m + 3) = 1 ∧
      columnSum g L (m + 3) = 2 ∧ columnSum g L (m + 4) = 9 ∧
      DecimalDigits.carry (columnSum g L) (m + 3) = 0 ∧
      DecimalDigits.carry (columnSum g L) (m + 4) = 0 ∧
      DecimalDigits.carry (columnSum g L) (m + 5) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - (m + 3)) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - 1 - (m + 3)) = 1 ∧
      DecimalDigits.carry (columnSum g L) (L - 1 - (m + 4)) = 1 ∧
      columnSum h (L - 1) (m + 3) = 11 ∧
      ((columnSum h (L - 1) (m + 4) = 7 ∧
          DecimalDigits.carry (columnSum h (L - 1)) ((L - 1) - (m + 4)) = 0) ∨
       (columnSum h (L - 1) (m + 4) = 16 ∧
          DecimalDigits.carry (columnSum h (L - 1)) ((L - 1) - (m + 4)) = 1)) := by
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,hgz,hfz,hhprev,hhlo,hfa,hfb⟩ :=
    actual_tail_history t L m 5 9 d ht hfit hcan hp
  have hag := canonical_admissible _ _ _ hg
  have hah := canonical_admissible _ _ _ hh
  have hprev : columnSum h (L - 1) ((m + 3) - 1) = 9 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hhprev
  have hgzero : columnSum g L ((m + 3) - 1) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hgz
  have hfzero : columnSum d L ((m + 3) - 1) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hfz
  have hB : columnSum d L ((m + 3) + 1) = 9 := by
    simpa only [show m + 3 + 1 = m + 4 by omega] using hfb
  have hcases := AZeroFollowerEleven.same_eleven_tail_source_cases
    (columnSum h (L - 1)) (columnSum g L) (columnSum d L)
    (L - 1) L (m + 3) hah hag (by omega) (by omega) (by omega)
    hch hcg hhg hgf hprev hhlo hgzero hfzero hfa hB
  refine ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,hhprev,hhlo,?_⟩
  simpa only [show m + 3 + 1 = m + 4 by omega,
    show m + 3 + 2 = m + 5 by omega] using hcases

#print axioms actual_tail_history
#print axioms actual_zero_tail_history
#print axioms actual_eleven_tail_history
end Direct196Overflow.AZeroTailHistory
