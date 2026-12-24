import P196.Direct196Overflow.ALatePrefixExclusion
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
Remove the two nine families from the already classified late A second
predecessor. Survivors are literal filters of the existing rowsZero and
rowsEleven lists. No inverse enumeration or width-bound improvement is
introduced. The final wrapper keeps the same canonical time t-2 source,
the original follower correspondence, and the original width alternatives.
-/
namespace Direct196Overflow.ASecondZeroSurvivors

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

def keepZeroRow (p : List Nat) : Bool :=
  decide (p.getD 0 0 = 14 ∧ p.take 3 ≠ [14,14,9])

def rowsZeroSurvivors (m : Nat) : List (List Nat) :=
  (ZeroGapASecond.rowsZero m).filter keepZeroRow

def rowsElevenSurvivors (m : Nat) : List (List Nat) :=
  (ZeroGapASecond.rowsEleven m).filter keepZeroRow

/-- The filters retain exactly the original zero-run fronts and tails. -/
theorem zero_survivors_explicit (m : Nat) :
    rowsZeroSurvivors m =
      ([[5,5],[5,14],[14,5],[14,14]].map
        (ZeroGapASecond.join [14,5,0] m 0)) ++
      ([[5,5],[5,14],[14,5],[14,14]].map
        (ZeroGapASecond.join [14,14,0] m 0)) ∧
    rowsElevenSurvivors m =
      [ZeroGapASecond.join [14,5,0] m 0 [5,9],
       ZeroGapASecond.join [14,14,0] m 0 [5,9]] := by
  constructor <;>
    simp [rowsZeroSurvivors,rowsElevenSurvivors,keepZeroRow,
      ZeroGapASecond.rowsZero,ZeroGapASecond.rowsEleven,ZeroGapASecond.join]

/-- The same prefix projection used by the accepted predecessor adapter. -/
private theorem take_prefix (q : Nat → Nat) (k j : Nat) (hj : j ≤ k) :
    (wordPrefix q k).take j = wordPrefix q j := by
  simp only [wordPrefix_eq_range_map, ← List.map_take, List.take_range,
    Nat.min_eq_left hj]

private theorem retain_actual_rows
    (t L m a : Nat) (d : Nat → Nat) (ht : 102 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hhead : columnSum d L 0 = 14)
    (hrows :
      (a = 10 ∧ wordPrefix (columnSum d L) (m + 5) ∈ ZeroGapASecond.rowsZero m) ∨
      (a = 15 ∧ wordPrefix (columnSum d L) (m + 5) ∈ ZeroGapASecond.rowsEleven m)) :
    (a = 10 ∧ wordPrefix (columnSum d L) (m + 5) ∈ rowsZeroSurvivors m) ∨
    (a = 15 ∧ wordPrefix (columnSum d L) (m + 5) ∈ rowsElevenSurvivors m) := by
  have hh : (wordPrefix (columnSum d L) (m + 5)).getD 0 0 = 14 :=
    (ZeroGapBWhole.prefix_value (columnSum d L) (m + 5)
      (wordPrefix (columnSum d L) (m + 5)) rfl 0 (by omega)).symm.trans hhead
  have hn : (wordPrefix (columnSum d L) (m + 5)).take 3 ≠ [14,14,9] := by
    intro hbad
    have hp : wordPrefix (columnSum d L) 3 = [14,14,9] :=
      (take_prefix (columnSum d L) (m + 5) 3 (by omega)).symm.trans hbad
    exact ALatePrefixExclusion.actual_14149_impossible t L d ht hcan hp
  have hkeep : keepZeroRow (wordPrefix (columnSum d L) (m + 5)) = true := by
    simp only [keepZeroRow,decide_eq_true_eq]
    exact ⟨hh,hn⟩
  rcases hrows with ⟨ha,hm⟩ | ⟨ha,hm⟩
  · exact Or.inl ⟨ha,List.mem_filter.mpr ⟨hm,hkeep⟩⟩
  · exact Or.inr ⟨ha,List.mem_filter.mpr ⟨hm,hkeep⟩⟩

/-- Refine the existing one-predecessor A-source adapter without changing
its source, width, carry, or follower. The guard is applied at time t-1. -/
theorem previous_source_zero_rows
    (t L m a : Nat) (d : Nat → Nat)
    (ht : 103 ≤ t) (hm : 1 ≤ m) (hL : m + 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (ha : a = 10 ∨ a = 15)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.source m a) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      columnSum e (L - 1) 0 = 14 ∧
      ((a = 10 ∧ wordPrefix (columnSum e (L - 1)) (m + 5) ∈ rowsZeroSurvivors m) ∨
       (a = 15 ∧ wordPrefix (columnSum e (L - 1)) (m + 5) ∈ rowsElevenSurvivors m)) := by
  obtain ⟨e,he,hcarry,hhead,hrows⟩ :=
    ZeroGapASecondActual.previous_source_prefix t L m a d
      (by omega) hm hL hcan ha hp
  exact ⟨e,he,hcarry,hhead,
    retain_actual_rows (t - 1) (L - 1) m a e (by omega) he hhead hrows⟩

/-- A late actual A target retains its SAME canonical second predecessor
and the original follower/tail correspondence, but only the two zero-run
fronts survive. The accepted width alternatives are copied unchanged. -/
theorem actual_second_zero_survivors
    (t L m b : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hfit : m + 5 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b) :
    ∃ e f : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      columnSum f (L - 1) 0 = 14 ∧
      ((b = 0 ∧
          wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
          wordPrefix (columnSum f (L - 1)) (m + 5) ∈ rowsZeroSurvivors m) ∨
       (b = 11 ∧
          wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
          wordPrefix (columnSum f (L - 1)) (m + 5) ∈ rowsElevenSurvivors m)) ∧
      ((L = m + 6 ∧ b = 0) ∨
       (b = 0 ∧ 2 * m + 9 ≤ L) ∨
       (b = 11 ∧ 2 * m + 10 ≤ L)) := by
  obtain ⟨e,he,hcarry,hfirst,hwidth⟩ :=
    ZeroGap196Strong.previous_A_prefix t L m b d
      (by omega) hcan hb hfit hp
  have hbound : m + 6 ≤ L := by
    rcases hwidth with ⟨hw,_⟩ | ⟨_,hw⟩ | ⟨_,hw⟩ <;> omega
  have htime : (t - 1) - 1 = t - 2 := by omega
  rcases hfirst with ⟨hb0,hsource⟩ | ⟨hb11,hsource⟩
  · obtain ⟨f,hf,hcf,hhf,hfamilies⟩ :=
      previous_source_zero_rows (t - 1) L m 10 e
        (by omega) hm hbound he (Or.inl rfl) hsource
    have hf' : Canonical (orbit 196 (t - 2)) f (L - 1) := by
      simpa only [htime] using hf
    have hmem : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
        rowsZeroSurvivors m := by
      rcases hfamilies with ⟨_,h⟩ | ⟨hbad,_⟩
      · exact h
      · omega
    exact ⟨e,f,he,hcarry,hf',hcf,hhf,Or.inl ⟨hb0,hsource,hmem⟩,hwidth⟩
  · obtain ⟨f,hf,hcf,hhf,hfamilies⟩ :=
      previous_source_zero_rows (t - 1) L m 15 e
        (by omega) hm hbound he (Or.inr rfl) hsource
    have hf' : Canonical (orbit 196 (t - 2)) f (L - 1) := by
      simpa only [htime] using hf
    have hmem : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
        rowsElevenSurvivors m := by
      rcases hfamilies with ⟨hbad,_⟩ | ⟨_,h⟩
      · omega
      · exact h
    exact ⟨e,f,he,hcarry,hf',hcf,hhf,Or.inr ⟨hb11,hsource,hmem⟩,hwidth⟩

#print axioms zero_survivors_explicit
#print axioms previous_source_zero_rows
#print axioms actual_second_zero_survivors

end Direct196Overflow.ASecondZeroSurvivors
