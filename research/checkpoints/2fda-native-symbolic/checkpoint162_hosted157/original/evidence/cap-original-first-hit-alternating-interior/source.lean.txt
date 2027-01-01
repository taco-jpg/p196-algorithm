import P196.CapActualFirstHitInteriorBlockBudget

/-!
Long-block consequence for the SAME original first-hit future. The exact
adjacent reduced emissions telescope over arbitrarily many alternating
pairs. Their two sums differ by at most nine. Consequently ten consecutive
strictly ordered alternating pairs in either direction are impossible.

This is an interior condition at arbitrary actual width. All source-nine
ports, the original segment and the SAME zero-sixth witness are retained.
No particular selected Nine arm or whole original branch is excluded.
-/
namespace CapActualFirstHitAlternatingInteriorObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization DecimalMass
open Actual196OneGrowthFirstHitNine
open Actual196SixThirteenFirstFamilyZeroSixth
open CapActualFirstHitInteriorBlockBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem alternating_block_balance
    (q : Nat → Nat) (L a n : Nat)
    (hbudget : InteriorBlockBudget q L) (hbound : a+2*n<L) :
    wordSum (fun j => nextColumns q L (a+2*j+1)) n +
        carryReduced q (a+2*n) =
      wordSum (fun j => nextColumns q L (a+2*j+2)) n +
        carryReduced q a := by
  revert hbound
  induction n with
  | zero =>
      intro _hbound
      simp only [wordSum,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  | succ n ih =>
      intro hbound
      have hprev := ih (by omega)
      have he := (hbudget.2.2.1 (a+2*n) (by omega)).1
      have ho := (hbudget.2.2.1 (a+2*n+1) (by omega)).1
      have hindex : a+2*n+1+1=a+2*n+2 := by omega
      rw [hindex] at ho
      have hend : a+2*(n+1)=a+2*n+2 := by omega
      change
        wordSum (fun j => nextColumns q L (a+2*j+1)) (n+1) +
            carryReduced q (a+2*(n+1)) =
          wordSum (fun j => nextColumns q L (a+2*j+2)) (n+1) +
            carryReduced q a
      rw [wordSum,wordSum,hend]
      omega

private theorem wordSum_strict_gap
    (high low : Nat → Nat) (n : Nat)
    (hgap : ∀ j, j<n → low j<high j) :
    wordSum low n+n≤wordSum high n := by
  revert hgap
  induction n with
  | zero =>
      intro _hgap
      simp only [wordSum,Nat.zero_add]
  | succ n ih =>
      intro hgap
      have hprev := ih (fun j hj => hgap j (by omega))
      have hlast := hgap n (by omega)
      rw [wordSum,wordSum]
      omega

private theorem alternating_strict_length
    (q : Nat → Nat) (L a n : Nat)
    (hbudget : InteriorBlockBudget q L) (hbound : a+2*n<L)
    (hstrict :
      (∀ j, j<n →
        nextColumns q L (a+2*j+2)<nextColumns q L (a+2*j+1)) ∨
      (∀ j, j<n →
        nextColumns q L (a+2*j+1)<nextColumns q L (a+2*j+2))) :
    n≤9 := by
  have hb := alternating_block_balance q L a n hbudget hbound
  have hfirst := (hbudget.2.1 a (by omega)).1
  have hlast := (hbudget.2.1 (a+2*n) hbound).1
  rcases hstrict with hleft | hright
  · have hsum := wordSum_strict_gap
      (fun j => nextColumns q L (a+2*j+1))
      (fun j => nextColumns q L (a+2*j+2)) n hleft
    omega
  · have hsum := wordSum_strict_gap
      (fun j => nextColumns q L (a+2*j+2))
      (fun j => nextColumns q L (a+2*j+1)) n hright
    omega

/-- Alternating interior sums in the actual ORIGINAL final source have
the exact SAME incoming reduced endpoints, and discrepancy at most nine. -/
theorem original_final_alternating_block
    (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    FirstHitSegment tau W F g final ∧
    ∀ a n, a+2*n<W →
      wordSum (fun j => columnSum final F (a+2*j+1)) n +
          carryReduced (columnSum g W) (a+2*n) =
        wordSum (fun j => columnSum final F (a+2*j+2)) n +
          carryReduced (columnSum g W) a ∧
      wordSum (fun j => columnSum final F (a+2*j+1)) n ≤
        wordSum (fun j => columnSum final F (a+2*j+2)) n+9 ∧
      wordSum (fun j => columnSum final F (a+2*j+2)) n ≤
        wordSum (fun j => columnSum final F (a+2*j+1)) n+9 := by
  have entry := first_hit_k1_entry_restrictions tau W F g final segment0
  have hbudget := growing_low_interior_block_budget
    (columnSum g W) W (canonical_admissible _ _ _ segment0.incoming)
    entry.low_output
  refine ⟨segment0,?_⟩
  intro a n hbound
  have hb := alternating_block_balance (columnSum g W) W a n hbudget hbound
  have hfirst := (hbudget.2.1 a (by omega)).1
  have hlast := (hbudget.2.1 (a+2*n) hbound).1
  have hwidth := entry.width
  have heven :
      wordSum (fun j => nextColumns (columnSum g W) W (a+2*j+1)) n =
        wordSum (fun j => columnSum final F (a+2*j+1)) n := by
    apply wordSum_congr
    intro j hj
    exact entry.columns (a+2*j+1) (by omega)
  have hodd :
      wordSum (fun j => nextColumns (columnSum g W) W (a+2*j+2)) n =
        wordSum (fun j => columnSum final F (a+2*j+2)) n := by
    apply wordSum_congr
    intro j hj
    exact entry.columns (a+2*j+2) (by omega)
  rw [heven,hodd] at hb
  exact ⟨hb,by omega,by omega⟩

/-- The old zero-sixth history and original first-hit segment remain.
The condition is on the complete SAME 35-step image: every interior block
of alternating strict column inequalities has at most nine pairs. -/
theorem original_zero_sixth_alternating_length
    (tau W F t L T : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : ZeroSixthGrowingHistory t L T d) (time0 : t+35=tau) :
    ZeroSixthGrowingHistory t L T d ∧
    FirstHitSegment tau W F g final ∧
    (iterPairs (columnSum d L) L 34).1=W ∧
    ∀ a n, a+2*n<W →
      ((∀ j, j<n →
        (iterPairs (columnSum d L) L 35).2 (a+2*j+2) <
          (iterPairs (columnSum d L) L 35).2 (a+2*j+1)) ∨
       (∀ j, j<n →
        (iterPairs (columnSum d L) L 35).2 (a+2*j+1) <
          (iterPairs (columnSum d L) L 35).2 (a+2*j+2))) →
      n≤9 := by
  have joined := original_zero_sixth_interior_block_budget
    tau W F t L T g final d segment0 old time0
  have hwidth := joined.2.2.2.1
  have hbudget := joined.2.2.2.2.2
  refine ⟨old,segment0,hwidth,?_⟩
  intro a n hbound hstrict
  apply alternating_strict_length
    (iterPairs (columnSum d L) L 34).2
    (iterPairs (columnSum d L) L 34).1 a n hbudget
  · rw [hwidth]
    exact hbound
  · change
      (∀ j, j<n →
        nextColumns (iterPairs (columnSum d L) L 34).2
            (iterPairs (columnSum d L) L 34).1 (a+2*j+2) <
          nextColumns (iterPairs (columnSum d L) L 34).2
            (iterPairs (columnSum d L) L 34).1 (a+2*j+1)) ∨
      (∀ j, j<n →
        nextColumns (iterPairs (columnSum d L) L 34).2
            (iterPairs (columnSum d L) L 34).1 (a+2*j+1) <
          nextColumns (iterPairs (columnSum d L) L 34).2
            (iterPairs (columnSum d L) L 34).1 (a+2*j+2)) at hstrict
    exact hstrict

end CapActualFirstHitAlternatingInteriorObstruction

#print axioms CapActualFirstHitAlternatingInteriorObstruction.original_final_alternating_block
#print axioms CapActualFirstHitAlternatingInteriorObstruction.original_zero_sixth_alternating_length
