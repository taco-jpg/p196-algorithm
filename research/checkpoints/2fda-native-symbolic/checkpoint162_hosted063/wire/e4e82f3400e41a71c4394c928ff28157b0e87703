import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
Complete five-column inverse closure for selected C2 source shapes.
The input family is [10,4+9*a,5+9*b,7+9*c,2+j+9*n].
Exactly 22 bit assignments enter the 64-row closed set; ten remain.
Every earlier actual word comes from previous_columns. Each listed row
fails width-five reflection, so actual-time induction excludes the set.

The accepted SevenColumn recurrence and projection completeness are reused.
The induction/width pattern is attributed to the source-only D2 consumer
65c6b01f, with zero new framework credit. The finite data and exact actual
five-bit restriction remain unexecuted until Root's native gate.
-/
namespace Actual196C2NongrowingFiveColumnObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def excludedSourceRows : List (List Nat) :=
  [[10,4,5,7,2],
   [5,2,2,13,10],
   [2,11,0,16,14],
   [1,5,10,7,17],
   [10,4,5,7,3],
   [5,2,2,13,11],
   [2,11,0,16,15],
   [10,4,5,16,2],
   [5,2,2,18,0],
   [10,4,5,16,11],
   [5,2,2,18,5],
   [10,4,5,16,3],
   [5,2,2,18,1],
   [10,4,5,16,12],
   [10,13,5,7,2],
   [5,6,12,13,0],
   [2,13,5,16,9],
   [1,6,12,17,14],
   [10,13,5,7,11],
   [5,6,12,13,5],
   [2,13,5,16,12],
   [1,6,12,17,15],
   [10,13,5,7,3],
   [5,6,12,13,1],
   [2,13,5,16,10],
   [10,13,5,7,12],
   [10,13,5,16,2],
   [5,6,12,17,10],
   [2,13,5,18,14],
   [1,6,12,18,16],
   [10,13,5,16,11],
   [5,6,12,17,15],
   [2,13,5,18,17],
   [1,6,12,18,18],
   [10,13,5,16,3],
   [5,6,12,17,11],
   [2,13,5,18,15],
   [1,6,12,18,17],
   [10,13,5,16,12],
   [10,13,14,7,2],
   [5,6,17,3,1],
   [2,13,8,1,10],
   [1,6,14,0,5],
   [10,13,14,7,11],
   [5,6,17,3,5],
   [2,13,8,1,12],
   [1,6,14,0,6],
   [10,13,14,7,3],
   [10,13,14,7,12],
   [5,6,17,3,6],
   [2,13,8,1,13],
   [10,13,14,16,2],
   [5,6,17,7,11],
   [2,13,8,3,15],
   [1,6,14,1,7],
   [10,13,14,16,11],
   [5,6,17,7,15],
   [2,13,8,3,17],
   [1,6,14,1,8],
   [10,13,14,16,3],
   [10,13,14,16,12],
   [5,6,17,7,16],
   [2,13,8,3,18],
   [1,6,14,1,9]]

def excludedRowCheck (p : List Nat) : Bool :=
  decide (p.length = 5 ∧
    (p.getD 0 0 ≠ p.getD 4 0 ∨ p.getD 1 0 ≠ p.getD 3 0)) &&
  (prefixPredecessors p).all (fun s => decide (s ∈ excludedSourceRows))

private theorem row00_checked :
    excludedRowCheck [10,4,5,7,2] = true := by
  decide +kernel

private theorem row01_checked :
    excludedRowCheck [5,2,2,13,10] = true := by
  decide +kernel

private theorem row02_checked :
    excludedRowCheck [2,11,0,16,14] = true := by
  decide +kernel

private theorem row03_checked :
    excludedRowCheck [1,5,10,7,17] = true := by
  decide +kernel

private theorem row04_checked :
    excludedRowCheck [10,4,5,7,3] = true := by
  decide +kernel

private theorem row05_checked :
    excludedRowCheck [5,2,2,13,11] = true := by
  decide +kernel

private theorem row06_checked :
    excludedRowCheck [2,11,0,16,15] = true := by
  decide +kernel

private theorem row07_checked :
    excludedRowCheck [10,4,5,16,2] = true := by
  decide +kernel

private theorem row08_checked :
    excludedRowCheck [5,2,2,18,0] = true := by
  decide +kernel

private theorem row09_checked :
    excludedRowCheck [10,4,5,16,11] = true := by
  decide +kernel

private theorem row10_checked :
    excludedRowCheck [5,2,2,18,5] = true := by
  decide +kernel

private theorem row11_checked :
    excludedRowCheck [10,4,5,16,3] = true := by
  decide +kernel

private theorem row12_checked :
    excludedRowCheck [5,2,2,18,1] = true := by
  decide +kernel

private theorem row13_checked :
    excludedRowCheck [10,4,5,16,12] = true := by
  decide +kernel

private theorem row14_checked :
    excludedRowCheck [10,13,5,7,2] = true := by
  decide +kernel

private theorem row15_checked :
    excludedRowCheck [5,6,12,13,0] = true := by
  decide +kernel

private theorem row16_checked :
    excludedRowCheck [2,13,5,16,9] = true := by
  decide +kernel

private theorem row17_checked :
    excludedRowCheck [1,6,12,17,14] = true := by
  decide +kernel

private theorem row18_checked :
    excludedRowCheck [10,13,5,7,11] = true := by
  decide +kernel

private theorem row19_checked :
    excludedRowCheck [5,6,12,13,5] = true := by
  decide +kernel

private theorem row20_checked :
    excludedRowCheck [2,13,5,16,12] = true := by
  decide +kernel

private theorem row21_checked :
    excludedRowCheck [1,6,12,17,15] = true := by
  decide +kernel

private theorem row22_checked :
    excludedRowCheck [10,13,5,7,3] = true := by
  decide +kernel

private theorem row23_checked :
    excludedRowCheck [5,6,12,13,1] = true := by
  decide +kernel

private theorem row24_checked :
    excludedRowCheck [2,13,5,16,10] = true := by
  decide +kernel

private theorem row25_checked :
    excludedRowCheck [10,13,5,7,12] = true := by
  decide +kernel

private theorem row26_checked :
    excludedRowCheck [10,13,5,16,2] = true := by
  decide +kernel

private theorem row27_checked :
    excludedRowCheck [5,6,12,17,10] = true := by
  decide +kernel

private theorem row28_checked :
    excludedRowCheck [2,13,5,18,14] = true := by
  decide +kernel

private theorem row29_checked :
    excludedRowCheck [1,6,12,18,16] = true := by
  decide +kernel

private theorem row30_checked :
    excludedRowCheck [10,13,5,16,11] = true := by
  decide +kernel

private theorem row31_checked :
    excludedRowCheck [5,6,12,17,15] = true := by
  decide +kernel

private theorem row32_checked :
    excludedRowCheck [2,13,5,18,17] = true := by
  decide +kernel

private theorem row33_checked :
    excludedRowCheck [1,6,12,18,18] = true := by
  decide +kernel

private theorem row34_checked :
    excludedRowCheck [10,13,5,16,3] = true := by
  decide +kernel

private theorem row35_checked :
    excludedRowCheck [5,6,12,17,11] = true := by
  decide +kernel

private theorem row36_checked :
    excludedRowCheck [2,13,5,18,15] = true := by
  decide +kernel

private theorem row37_checked :
    excludedRowCheck [1,6,12,18,17] = true := by
  decide +kernel

private theorem row38_checked :
    excludedRowCheck [10,13,5,16,12] = true := by
  decide +kernel

private theorem row39_checked :
    excludedRowCheck [10,13,14,7,2] = true := by
  decide +kernel

private theorem row40_checked :
    excludedRowCheck [5,6,17,3,1] = true := by
  decide +kernel

private theorem row41_checked :
    excludedRowCheck [2,13,8,1,10] = true := by
  decide +kernel

private theorem row42_checked :
    excludedRowCheck [1,6,14,0,5] = true := by
  decide +kernel

private theorem row43_checked :
    excludedRowCheck [10,13,14,7,11] = true := by
  decide +kernel

private theorem row44_checked :
    excludedRowCheck [5,6,17,3,5] = true := by
  decide +kernel

private theorem row45_checked :
    excludedRowCheck [2,13,8,1,12] = true := by
  decide +kernel

private theorem row46_checked :
    excludedRowCheck [1,6,14,0,6] = true := by
  decide +kernel

private theorem row47_checked :
    excludedRowCheck [10,13,14,7,3] = true := by
  decide +kernel

private theorem row48_checked :
    excludedRowCheck [10,13,14,7,12] = true := by
  decide +kernel

private theorem row49_checked :
    excludedRowCheck [5,6,17,3,6] = true := by
  decide +kernel

private theorem row50_checked :
    excludedRowCheck [2,13,8,1,13] = true := by
  decide +kernel

private theorem row51_checked :
    excludedRowCheck [10,13,14,16,2] = true := by
  decide +kernel

private theorem row52_checked :
    excludedRowCheck [5,6,17,7,11] = true := by
  decide +kernel

private theorem row53_checked :
    excludedRowCheck [2,13,8,3,15] = true := by
  decide +kernel

private theorem row54_checked :
    excludedRowCheck [1,6,14,1,7] = true := by
  decide +kernel

private theorem row55_checked :
    excludedRowCheck [10,13,14,16,11] = true := by
  decide +kernel

private theorem row56_checked :
    excludedRowCheck [5,6,17,7,15] = true := by
  decide +kernel

private theorem row57_checked :
    excludedRowCheck [2,13,8,3,17] = true := by
  decide +kernel

private theorem row58_checked :
    excludedRowCheck [1,6,14,1,8] = true := by
  decide +kernel

private theorem row59_checked :
    excludedRowCheck [10,13,14,16,3] = true := by
  decide +kernel

private theorem row60_checked :
    excludedRowCheck [10,13,14,16,12] = true := by
  decide +kernel

private theorem row61_checked :
    excludedRowCheck [5,6,17,7,16] = true := by
  decide +kernel

private theorem row62_checked :
    excludedRowCheck [2,13,8,3,18] = true := by
  decide +kernel

private theorem row63_checked :
    excludedRowCheck [1,6,14,1,9] = true := by
  decide +kernel

theorem excluded_source_rows_checked :
    excludedSourceRows.all excludedRowCheck = true := by
  simp only [excludedSourceRows, List.all_cons, List.all_nil,
    row00_checked,
    row01_checked,
    row02_checked,
    row03_checked,
    row04_checked,
    row05_checked,
    row06_checked,
    row07_checked,
    row08_checked,
    row09_checked,
    row10_checked,
    row11_checked,
    row12_checked,
    row13_checked,
    row14_checked,
    row15_checked,
    row16_checked,
    row17_checked,
    row18_checked,
    row19_checked,
    row20_checked,
    row21_checked,
    row22_checked,
    row23_checked,
    row24_checked,
    row25_checked,
    row26_checked,
    row27_checked,
    row28_checked,
    row29_checked,
    row30_checked,
    row31_checked,
    row32_checked,
    row33_checked,
    row34_checked,
    row35_checked,
    row36_checked,
    row37_checked,
    row38_checked,
    row39_checked,
    row40_checked,
    row41_checked,
    row42_checked,
    row43_checked,
    row44_checked,
    row45_checked,
    row46_checked,
    row47_checked,
    row48_checked,
    row49_checked,
    row50_checked,
    row51_checked,
    row52_checked,
    row53_checked,
    row54_checked,
    row55_checked,
    row56_checked,
    row57_checked,
    row58_checked,
    row59_checked,
    row60_checked,
    row61_checked,
    row62_checked,
    row63_checked, Bool.and_true]

private theorem excluded_row_width_six
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 5 ≤ L)
    (hchecked : decide ((wordPrefix q 5).length = 5 ∧
      ((wordPrefix q 5).getD 0 0 ≠ (wordPrefix q 5).getD 4 0 ∨
       (wordPrefix q 5).getD 1 0 ≠ (wordPrefix q 5).getD 3 0)) = true) :
    6 ≤ L := by
  have hshape := of_decide_eq_true hchecked
  have hne : L ≠ 5 := by
    intro hL5
    subst L
    have h0 := ha.2.2.2.1 0 (by decide)
    have h1 := ha.2.2.2.1 1 (by decide)
    change q 0 = q 4 at h0
    change q 1 = q 3 at h1
    change 5 = 5 ∧ (q 0 ≠ q 4 ∨ q 1 ≠ q 3) at hshape
    rcases hshape.2 with h | h
    · exact h h0
    · exact h h1
  omega

theorem actual_excluded_c2_source_impossible (t : Nat) :
    ∀ (L : Nat) (digits : Nat → Nat), 5 ≤ L →
      Canonical (orbit 196 t) digits L →
      wordPrefix (columnSum digits L) 5 ∈ excludedSourceRows →
      False := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
      intro L digits hL hd hmem
      have hchecked := (List.all_eq_true.mp excluded_source_rows_checked)
        (wordPrefix (columnSum digits L) 5) hmem
      have hparts := Bool.and_eq_true_iff.mp hchecked
      have ha : Admissible L (columnSum digits L) :=
        canonical_admissible _ _ _ hd
      have hL6 := excluded_row_width_six (columnSum digits L) L ha hL hparts.1
      have ht := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
        t L digits (by omega) hd
      obtain ⟨earlier,K,he,hwidth,hcols⟩ :=
        Direct196Overflow.ZeroGapASecondActual.previous_columns t L digits ht hd
      let q := columnSum earlier K
      have hq : Admissible K q := canonical_admissible _ _ _ he
      change nextWidth q K = L at hwidth
      change ∀ i, i < L → nextColumns q K i = columnSum digits L i at hcols
      have hmax : nextWidth q K ≤ K+1 := by
        unfold nextWidth
        split <;> omega
      have hK5 : 5 ≤ K := by omega
      have hforward : wordPrefix (nextColumns q K) 5 =
          wordPrefix (columnSum digits L) 5 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4] =
          [columnSum digits L 0,columnSum digits L 1,columnSum digits L 2,
            columnSum digits L 3,columnSum digits L 4]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega)]
      have hactual := SevenColumnProjection.actual_mem_prefixPredecessors
        q K 5 hq (by decide) hK5
      rw [hforward] at hactual
      have hchoice :=
        (List.all_eq_true.mp hparts.2) (wordPrefix q 5) hactual
      exact ih (t-1) (by omega) K earlier hK5 he (of_decide_eq_true hchoice)

theorem actual_c2_source_bits
    (t L a b c j n : Nat) (digits : Nat → Nat)
    (hL : 5 ≤ L) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hj : j < 2) (hn : n < 2)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 =
      [10,4+9*a,5+9*b,7+9*c,2+j+9*n]) :
    a = 0 ∧ (b = 0 → c = 0 ∧ n = 1) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases ha' with rfl | rfl <;>
    rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;>
    rcases hj' with rfl | rfl <;>
    rcases hn' with rfl | rfl
  all_goals
    first
    | exact ⟨by decide, by decide⟩
    | exact False.elim (actual_excluded_c2_source_impossible t L digits hL hd
        (by rw [hp]; decide +kernel))

#print axioms excluded_source_rows_checked
#print axioms actual_excluded_c2_source_impossible
#print axioms actual_c2_source_bits

end Actual196C2NongrowingFiveColumnObstruction
