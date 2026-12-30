import P196.Boundaries.V3Junctions.NeutralRegeneration.NeutralRegeneration

/-! Exact conditional regeneration through six original splices.
This is not an existence proof for those six splices or a returning seam. -/
namespace V3NeutralRegeneration
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem last_decomp (J : List Nat) (hJ : 0 < J.length) :
    ∃ A x, J = A ++ [x] := by
  cases h : J.reverse with
  | nil =>
    have hl := congrArg List.length h
    simp only [List.length_reverse, List.length_nil] at hl
    omega
  | cons x A =>
    refine ⟨A.reverse, x, ?_⟩
    have hr := congrArg List.reverse h
    simpa only [List.reverse_reverse, List.reverse_cons] using hr

private theorem prefix_carry_le (t : Nat) (A S : List Nat)
    (hJ : ∀ v ∈ A ++ S, v ≤ 18) :
    (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 := by
  apply norm_carry_le_one 10 (by decide) A _
  · intro v hv
    exact hJ v (by simp [hv])
  · exact (background_hyp t (A ++ S) hJ).cU_le

theorem neutral_branch_regenerates_thirteen (t : Nat) (J : Nat → List Nat) (A : List Nat)
    (ht : t % 6 = 1) (hstart : J 0 = A ++ [11, 4, 5])
    (hin : (norm 10 A (mwcU 10 (B t) (U t))).2 = 0)
    (hb : ∀ i < 6, ∀ v ∈ J i, v ≤ 18)
    (hs : ∀ i < 6,
      mwNextJ 10 (B (t + i)) (U (t + i)) (J i) (V (t + i)) (C (t + i)) =
        U (t + i + 1) ++ (J (i + 1) ++ V (t + i + 1))) :
    ∃ A1 A2 A3 A4 A5,
      J 1 = A1 ++ [2, 9, 10] ∧ J 2 = A2 ++ [12, 0] ∧
      J 3 = A3 ++ [5, 1] ∧ J 4 = A4 ++ [6] ∧ J 5 = A5 ++ [13] ∧
      (norm 10 A2 (mwcU 10 (B (t + 2)) (U (t + 2)))).2 = 1 ∧
      (norm 10 A4 (mwcU 10 (B (t + 4)) (U (t + 4)))).2 = 1 := by
  have hb0 : ∀ v ∈ A ++ [11, 4, 5], v ≤ 18 := by simpa only [hstart] using hb 0 (by decide)
  have hs0 : mwNextJ 10 (B t) (U t) (A ++ [11, 4, 5]) (V t) (C t) =
      U (t + 1) ++ (J 1 ++ V (t + 1)) := by
    simpa only [Nat.add_zero, hstart] using hs 0 (by decide)
  obtain ⟨A1, h1⟩ := neutral_1145_to_2910 t A (J 1) ht hb0 hin hs0
  have hb1 : ∀ v ∈ A1 ++ [2, 9, 10], v ≤ 18 := by simpa only [h1] using hb 1 (by decide)
  have hs1 := hs 1 (by decide)
  rw [h1] at hs1
  obtain ⟨A2, h2⟩ := neutral_2910_to_120 (t + 1) A1 (J 2) (by omega) hb1 hs1
  have hb2 : ∀ v ∈ A2 ++ [12, 0], v ≤ 18 := by simpa only [h2] using hb 2 (by decide)
  have hs2 := hs 2 (by decide)
  rw [h2] at hs2
  obtain ⟨A3, h3⟩ := neutral_120_next (t + 2) A2 (J 3) (by omega) hb2 hs2
  let c := (norm 10 A2 (mwcU 10 (B (t + 2)) (U (t + 2)))).2
  have hc : c ≤ 1 := prefix_carry_le (t + 2) A2 [12, 0] hb2
  change J 3 = A3 ++ [4 + c, 1] at h3
  have hl4 := splice_length (t + 3) (J 3) (J 4) (hb 3 (by decide)) (hs 3 (by decide))
  obtain ⟨A4, x4, h4⟩ := last_decomp (J 4) (by rw [hl4, h3]; simp)
  have hl5 := splice_length (t + 4) (J 4) (J 5) (hb 4 (by decide)) (hs 4 (by decide))
  obtain ⟨A5, x5, h5⟩ := last_decomp (J 5) (by rw [hl5, h4]; simp)
  have hb3 : ∀ v ∈ (A3 ++ [4 + c]) ++ [1], v ≤ 18 := by
    simpa only [h3, List.append_assoc, List.cons_append, List.nil_append] using hb 3 (by decide)
  have hs3 : mwNextJ 10 (B (t + 3)) (U (t + 3)) ((A3 ++ [4 + c]) ++ [1])
      (V (t + 3)) (C (t + 3)) = U (t + 3 + 1) ++ ((A4 ++ [x4]) ++ V (t + 3 + 1)) := by
    simpa only [h3, h4, List.append_assoc, List.cons_append, List.nil_append] using hs 3 (by decide)
  have he := even_next_tail (t + 3) A3 A4 1 (4 + c) x4 (by omega) hb3 hs3
  have hmod4 : (t + 3) % 6 = 4 := by omega
  have hr : rightCarry (t + 3) = 0 := by simp [rightCarry, hmod4]
  have hb3' : ∀ v ∈ A3 ++ [4 + c, 1], v ≤ 18 := by simpa only [h3] using hb 3 (by decide)
  have hc3 := prefix_carry_le (t + 3) A3 [4 + c, 1] hb3'
  have hd : (4 + c + (norm 10 A3 (mwcU 10 (B (t + 3)) (U (t + 3)))).2) / 10 = 0 := by omega
  rw [hr, hd] at he
  have hmc : (4 + c) % 10 = 4 + c := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.add_zero, Nat.reduceDiv, Nat.reduceMod, hmc] at he
  have hx4 : x4 = 5 + c := by omega
  have hb4 : ∀ v ∈ A4 ++ [x4], v ≤ 18 := by simpa only [h4] using hb 4 (by decide)
  have hs4 : mwNextJ 10 (B (t + 4)) (U (t + 4)) (A4 ++ [x4]) (V (t + 4)) (C (t + 4)) =
      U (t + 4 + 1) ++ ((A5 ++ [x5]) ++ V (t + 4 + 1)) := by
    simpa only [h4, h5] using hs 4 (by decide)
  have ho := odd_next_tail (t + 4) A4 A5 x4 x5 (by omega) hb4 hs4
  have hc4 := prefix_carry_le (t + 4) A4 [x4] hb4
  have hb5 : ∀ v ∈ A5 ++ [x5], v ≤ 18 := by simpa only [h5] using hb 5 (by decide)
  have hs5 : mwNextJ 10 (B (t + 5)) (U (t + 5)) (A5 ++ [x5]) (V (t + 5)) (C (t + 5)) =
      U (t + 5 + 1) ++ (J 6 ++ V (t + 5 + 1)) := by
    simpa only [h5] using hs 5 (by decide)
  have ha := tail_constraint (t + 5) A5 (J 6) x5 hb5 hs5
  have hmod0 : (t + 5) % 6 = 0 := by omega
  simp only [tailAllowed, hmod0, ↓reduceIte] at ha
  have hforced : c = 1 ∧ x4 = 6 ∧ x5 = 13 ∧
      (norm 10 A4 (mwcU 10 (B (t + 4)) (U (t + 4)))).2 = 1 := by omega
  refine ⟨A1, A2, A3, A4, A5, h1, h2, ?_, ?_, ?_, hforced.1, hforced.2.2.2⟩
  · simpa only [hforced.1] using h3
  · simpa only [hforced.2.1] using h4
  · simpa only [hforced.2.2.1] using h5

#print axioms neutral_branch_regenerates_thirteen
end V3NeutralRegeneration
