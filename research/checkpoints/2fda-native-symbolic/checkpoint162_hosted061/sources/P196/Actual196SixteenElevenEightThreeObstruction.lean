import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
Exact finite predecessor closure for the two actual r=0 rows
[16,11,8,3,2] and [16,11,8,3,11].
The complete prefix inverse checks both incoming modes. Every row has
unequal first and fifth coefficients, so reflection excludes width five
and actual-time induction preserves the five-column predecessor width.

The proof framework is attributed to the existing current finite-descent
sources e4e82f3400e41a71c4394c928ff28157b0e87703 and ba1a44a5f209022ffc635810edec92f9b6623095,
with zero framework novelty. The nine-row certificate is new and
unexecuted. It removes neither the r=1 pair nor the original D9 b=9 arm.
No generic seed is asserted to occur on orbit196.
-/
namespace Actual196SixteenElevenEightThreeObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def closedRows : List (List Nat) :=
  [[16,11,8,3,2],
   [8,5,14,1,1],
   [4,2,17,0,0],
   [16,11,8,3,11],
   [8,5,14,1,5],
   [4,2,17,0,2],
   [2,1,8,10,0],
   [1,0,14,4,10],
   [10,9,4,0,9]]

def rowCheck (p : List Nat) : Bool :=
  decide (p.length = 5 ∧ p.getD 0 0 ≠ p.getD 4 0) &&
    (prefixPredecessors p).all (fun s => decide (s ∈ closedRows))

private theorem row00_checked :
    rowCheck [16,11,8,3,2] = true := by
  decide +kernel

private theorem row01_checked :
    rowCheck [8,5,14,1,1] = true := by
  decide +kernel

private theorem row02_checked :
    rowCheck [4,2,17,0,0] = true := by
  decide +kernel

private theorem row03_checked :
    rowCheck [16,11,8,3,11] = true := by
  decide +kernel

private theorem row04_checked :
    rowCheck [8,5,14,1,5] = true := by
  decide +kernel

private theorem row05_checked :
    rowCheck [4,2,17,0,2] = true := by
  decide +kernel

private theorem row06_checked :
    rowCheck [2,1,8,10,0] = true := by
  decide +kernel

private theorem row07_checked :
    rowCheck [1,0,14,4,10] = true := by
  decide +kernel

private theorem row08_checked :
    rowCheck [10,9,4,0,9] = true := by
  decide +kernel

private theorem all_rows_checked : closedRows.all rowCheck = true := by
  simp only [closedRows,List.all_cons,List.all_nil,
    row00_checked,
    row01_checked,
    row02_checked,
    row03_checked,
    row04_checked,
    row05_checked,
    row06_checked,
    row07_checked,
    row08_checked,Bool.and_true]

private theorem actual_width_six
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 5 ≤ L)
    (hchecked : decide ((wordPrefix q 5).length = 5 ∧
      (wordPrefix q 5).getD 0 0 ≠ (wordPrefix q 5).getD 4 0) = true) :
    6 ≤ L := by
  have hshape := of_decide_eq_true hchecked
  have hne : L ≠ 5 := by
    intro hfive
    subst L
    have hreflect := ha.2.2.2.1 0 (by decide)
    change q 0 = q 4 at hreflect
    change 5 = 5 ∧ q 0 ≠ q 4 at hshape
    exact hshape.2 hreflect
  omega

private theorem actual_closed_impossible (t : Nat) :
    ∀ (L : Nat) (digits : Nat → Nat), 5 ≤ L →
      Canonical (orbit 196 t) digits L →
      wordPrefix (columnSum digits L) 5 ∈ closedRows → False := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
      intro L digits hL hd hmem
      have hchecked := (List.all_eq_true.mp all_rows_checked)
        (wordPrefix (columnSum digits L) 5) hmem
      have hparts := Bool.and_eq_true_iff.mp hchecked
      have had : Admissible L (columnSum digits L) :=
        canonical_admissible _ _ _ hd
      have hL6 := actual_width_six (columnSum digits L) L had hL hparts.1
      have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
        t L digits (by omega) hd
      obtain ⟨earlier,K,he,hwidth,hcolumns⟩ :=
        Direct196Overflow.ZeroGapASecondActual.previous_columns t L digits ht hd
      let q := columnSum earlier K
      have hq : Admissible K q := canonical_admissible _ _ _ he
      change nextWidth q K = L at hwidth
      change ∀ i, i < L → nextColumns q K i = columnSum digits L i at hcolumns
      have hmax : nextWidth q K ≤ K+1 := by
        unfold nextWidth
        split <;> omega
      have hK : 5 ≤ K := by omega
      have hforward : wordPrefix (nextColumns q K) 5 =
          wordPrefix (columnSum digits L) 5 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4] =
          [columnSum digits L 0,columnSum digits L 1,columnSum digits L 2,
            columnSum digits L 3,columnSum digits L 4]
        rw [hcolumns 0 (by omega),hcolumns 1 (by omega),hcolumns 2 (by omega),
          hcolumns 3 (by omega),hcolumns 4 (by omega)]
      have hactual := SevenColumnProjection.actual_mem_prefixPredecessors
        q K 5 hq (by decide) hK
      rw [hforward] at hactual
      have hchosen :=
        (List.all_eq_true.mp hparts.2) (wordPrefix q 5) hactual
      exact ih (t-1) (by omega) K earlier hK he (of_decide_eq_true hchosen)

theorem actual_sixteen_eleven_eight_three_small_fifth_impossible
    (t L k : Nat) (digits : Nat → Nat) (hL : 5 ≤ L) (hk : k < 2)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [16,11,8,3,2+9*k]) : False := by
  have hroot : [16,11,8,3,2+9*k] ∈ closedRows := by
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> decide +kernel
  exact actual_closed_impossible t L digits hL hd (by rw [hp]; exact hroot)

#print axioms actual_sixteen_eleven_eight_three_small_fifth_impossible

end Actual196SixteenElevenEightThreeObstruction
