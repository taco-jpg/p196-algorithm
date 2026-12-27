import P196.Actual196BSecondNongrowingElevenAncestryCore

/-!
A ten-coefficient obstruction found by inspecting already saved root1 records.
Both predecessor modes fail before the suffix is read. The suffix is arbitrary;
no new inverse query or finite ancestry expansion is used.

The actual consumer retains one genuine predecessor, the same canonical row,
positive time, and width at least twelve. This is a local prefix exclusion,
not an exclusion of the whole root1 family. Strict compilation remains pending.
-/
namespace Actual196BSecondNongrowingRootOneDeadTen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingElevenAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def deadTenPrefix : List Nat := [5,6,17,9,10,5,12,9,8,0]


/- Local head equations keep the arbitrary tail opaque during reduction. -/

private theorem no_head_5_0_0 (p : List Nat) :
    noPred2 (5 :: p) 0 0 = (noPred2 p 0 1).map (2 :: ·) := by
  change (noPred2 p 0 1).map (2 :: ·) ++ [] ++ [] = (noPred2 p 0 1).map (2 :: ·)
  simp only [List.append_nil]

private theorem no_head_6_0_1 (p : List Nat) :
    noPred2 (6 :: p) 0 1 = (noPred2 p 1 0).map (13 :: ·) := by
  change (noPred2 p 1 0).map (13 :: ·) ++ [] = (noPred2 p 1 0).map (13 :: ·)
  simp only [List.append_nil]

private theorem no_head_17_1_0 (p : List Nat) :
    noPred2 (17 :: p) 1 0 = (noPred2 p 0 0).map (8 :: ·) := by
  change (noPred2 p 0 0).map (8 :: ·) ++ [] ++ [] ++ [] = (noPred2 p 0 0).map (8 :: ·)
  simp only [List.append_nil]

private theorem no_head_9_0_0 (p : List Nat) :
    noPred2 (9 :: p) 0 0 = (noPred2 p 0 1).map (4 :: ·) := by
  change (noPred2 p 0 1).map (4 :: ·) ++ [] ++ [] = (noPred2 p 0 1).map (4 :: ·)
  simp only [List.append_nil]

private theorem no_head_10_0_1 (p : List Nat) :
    noPred2 (10 :: p) 0 1 = (noPred2 p 1 0).map (15 :: ·) := by
  change (noPred2 p 1 0).map (15 :: ·) ++ [] = (noPred2 p 1 0).map (15 :: ·)
  simp only [List.append_nil]

private theorem no_head_5_1_0 (p : List Nat) :
    noPred2 (5 :: p) 1 0 = (noPred2 p 0 0).map (2 :: ·) := by
  change (noPred2 p 0 0).map (2 :: ·) ++ [] ++ [] ++ [] = (noPred2 p 0 0).map (2 :: ·)
  simp only [List.append_nil]

private theorem no_head_12_0_0 (p : List Nat) :
    noPred2 (12 :: p) 0 0 = (noPred2 p 0 0).map (6 :: ·) := by
  change (noPred2 p 0 0).map (6 :: ·) ++ [] ++ [] ++ [] = (noPred2 p 0 0).map (6 :: ·)
  simp only [List.append_nil]

private theorem no_head_8_0_1 (p : List Nat) :
    noPred2 (8 :: p) 0 1 = (noPred2 p 1 0).map (14 :: ·) := by
  change (noPred2 p 1 0).map (14 :: ·) ++ [] = (noPred2 p 1 0).map (14 :: ·)
  simp only [List.append_nil]

private theorem no_head_0_1_0 (p : List Nat) :
    noPred2 (0 :: p) 1 0 = [] := by
  rfl

private theorem ov_head_5 (p : List Nat) :
    ovPred2 (5 :: p) = (ovTailPred2 p 14 1 1).map (14 :: ·) := by
  rfl

private theorem ov_head_6_14_1_1 (p : List Nat) :
    ovTailPred2 (6 :: p) 14 1 1 =
      (ovTailPred2 p 1 0 0).map (1 :: ·) ++
      (ovTailPred2 p 0 0 1).map (0 :: ·) ++
      (ovTailPred2 p 11 1 0).map (11 :: ·) ++
      (ovTailPred2 p 10 1 1).map (10 :: ·) := by
  rfl

private theorem ov_head_17_1_0_0 (p : List Nat) :
    ovTailPred2 (17 :: p) 1 0 0 = [] := by
  rfl

private theorem ov_head_17_0_0_1 (p : List Nat) :
    ovTailPred2 (17 :: p) 0 0 1 = [] := by
  rfl

private theorem ov_head_17_11_1_0 (p : List Nat) :
    ovTailPred2 (17 :: p) 11 1 0 = [] := by
  rfl

private theorem ov_head_17_10_1_1 (p : List Nat) :
    ovTailPred2 (17 :: p) 10 1 1 = [] := by
  rfl

attribute [local irreducible] noPred2 ovTailPred2 ovPred2

/-- The nongrowing branch stops before reading an arbitrary suffix. -/
theorem noPred2_dead_ten_append (suffix : List Nat) :
    noPred2 (deadTenPrefix ++ suffix) 0 0 = [] := by
  simp only [deadTenPrefix,List.cons_append,List.nil_append,
    no_head_5_0_0,no_head_6_0_1,no_head_17_1_0,no_head_9_0_0,no_head_10_0_1,no_head_5_1_0,no_head_12_0_0,no_head_8_0_1,
    no_head_0_1_0,List.map_nil]

/-- The growing branch also stops before reading an arbitrary suffix. -/
theorem ovPred2_dead_ten_append (suffix : List Nat) :
    ovPred2 (deadTenPrefix ++ suffix) = [] := by
  simp only [deadTenPrefix,List.cons_append,List.nil_append,
    ov_head_5,ov_head_6_14_1_1,ov_head_17_1_0_0,ov_head_17_0_0_1,
    ov_head_17_11_1_0,ov_head_17_10_1_1,List.map_nil]

/-- Both predecessor modes are included, with no restriction on the suffix. -/
theorem pred2_dead_ten_append (suffix : List Nat) :
    pred2 (deadTenPrefix ++ suffix) = [] := by
  unfold pred2
  rw [noPred2_dead_ten_append, ovPred2_dead_ten_append]
  rfl

/-- Every eleventh coefficient is excluded on the same genuine canonical row. -/
theorem actual_dead_ten_extension_impossible
    (t L z : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 12 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11 = deadTenPrefix ++ [z]) :
    False := by
  obtain ⟨_e, _K, _he, _hLK, hmem⟩ :=
    actual_previous_eleven_columns t L d ht hL hd
  rw [hp, pred2_dead_ten_append] at hmem
  exact List.not_mem_nil hmem

#print axioms actual_dead_ten_extension_impossible

end Actual196BSecondNongrowingRootOneDeadTen
