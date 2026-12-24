import P196.Boundaries.V3Junctions.NeutralPrefix.Compatibility
import P196.Boundaries.V3Junctions.NeutralRegeneration.HandPatch

/-! The eight-splice compatibility theorem applies to the published local
realization. No new candidate or temporal return is asserted. -/
namespace V3NeutralPrefix
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail V3NeutralRegeneration
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem hand_patch_prefix_compatibility :
    (norm 10 ((U 1).take 19 ++ [6]) (mwcU 10 (B 1) (U 1))).2 = 0 ∧
    ∃ D1 D2 D3 D4 D5,
      handJ 1 = D1 ++ [9, 2, 9, 10] ∧ handJ 2 = D2 ++ [12, 12, 0] ∧
      handJ 3 = D3 ++ [5, 5, 1] ∧ handJ 4 = D4 ++ [10, 6] ∧
      handJ 5 = D5 ++ [1, 13] ∧
      (norm 10 D1 (mwcU 10 (B 2) (U 2))).2 = 1 ∧
      (norm 10 D2 (mwcU 10 (B 3) (U 3))).2 = 0 ∧
      (norm 10 D4 (mwcU 10 (B 5) (U 5))).2 = 1 := by
  let A := (U 1).take 19 ++ [6]
  have hstart : handJ 0 = A ++ [4, 11, 4, 5] := by decide +kernel
  have hin : (norm 10 (A ++ [4]) (mwcU 10 (B 1) (U 1))).2 = 0 := by
    decide +kernel
  have hf : ∀ i : Fin 8, (handJ i.val).all (fun v => decide (v ≤ 18)) = true := by
    decide +kernel
  have hb : ∀ i, i < 8 → ∀ v ∈ handJ i, v ≤ 18 := by
    intro i hi v hv
    exact of_decide_eq_true (List.all_eq_true.mp (hf ⟨i, hi⟩) v hv)
  have hs : ∀ i, i < 8 →
      mwNextJ 10 (B (1 + i)) (U (1 + i)) (handJ i) (V (1 + i)) (C (1 + i)) =
        U (1 + i + 1) ++ (handJ (i + 1) ++ V (1 + i + 1)) := by
    intro i hi
    have he := hand_patch_nine_edges ⟨i, by omega⟩
    have h := (edge_iff_junction (1 + i) (handJ i) (handJ (i + 1)) (hb i hi)).mp he
    simpa only [rp, List.append_nil] using h
  exact (neutral_prefix_compatibility 1 handJ A 4 (by decide) hstart hin hb hs).2

#print axioms hand_patch_prefix_compatibility
end V3NeutralPrefix
