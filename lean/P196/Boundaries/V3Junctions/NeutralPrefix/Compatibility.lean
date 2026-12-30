import P196.Boundaries.V3Junctions.NeutralPrefix.Arithmetic

/-! Exact upstream compatibility through eight complete original splices.
All carry values are normalization outputs; existence is supplied separately
for the published local hand patch, not for a returning cycle. -/
namespace V3NeutralPrefix
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail V3NeutralRegeneration
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem prefix_carry_le (t : Nat) (A S : List Nat)
    (hJ : ∀ v ∈ A ++ S, v ≤ 18) :
    (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 := by
  apply norm_carry_le_one 10 (by decide) A _
  · intro v hv
    exact hJ v (by simp [hv])
  · exact (background_hyp t (A ++ S) hJ).cU_le

private theorem odd_suffix_formula (t : Nat) (A S K : List Nat) (ht : t % 2 = 1)
    (hJ : ∀ v ∈ A ++ S, v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ S) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ List.zipWith (· + ·)
      (norm 10 S (norm 10 A (mwcU 10 (B t) (U t))).2).1
      (norm 10 S.reverse (rightCarry t)).1.reverse := by
  have hm := ((odd_splice_iff t (A ++ S) K ht hJ).mp h).2.2
  unfold oddMiddle at hm
  rw [norm_append, List.reverse_append, norm_append, List.reverse_append] at hm
  rw [List.zipWith_append (by simp [norm_length])] at hm
  exact ⟨_, hm.symm⟩

theorem odd_a1145_prefix (t : Nat) (A K : List Nat) (a : Nat)
    (ht : t % 6 = 1) (hJ : ∀ v ∈ A ++ [a, 11, 4, 5], v ≤ 18)
    (hout : (norm 10 (A ++ [a]) (mwcU 10 (B t) (U t))).2 = 0)
    (h : mwNextJ 10 (B t) (U t) (A ++ [a, 11, 4, 5]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [(a + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10 +
      (a + 1) % 10, 2, 9, 10] := by
  obtain ⟨D, hD⟩ := odd_suffix_formula t A [a, 11, 4, 5] K (by omega) hJ h
  have hr : rightCarry t = 0 := by simp [rightCarry, ht]
  have ha : (a + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 0 := by
    simpa [norm_append, norm_cons] using hout
  exact ⟨D, by simpa [norm_cons, hr, ha] using hD⟩

theorem even_b2910_prefix (t : Nat) (A K : List Nat) (b : Nat)
    (ht : t % 6 = 2) (hJ : ∀ v ∈ A ++ [b, 2, 9, 10], v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ [b, 2, 9, 10]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [2 + (b + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 + b % 10, 12, 0] := by
  have hb : ∀ v ∈ (A ++ [b, 2, 9]) ++ [10], v ≤ 18 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hJ
  have hm := ((even_splice_iff t (A ++ [b, 2, 9]) K 10 (by omega) hb).mp
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h)).2
  have hr : rightCarry t = 1 := by simp [rightCarry, ht]
  have hc := prefix_carry_le t A [b, 2, 9, 10] hJ
  have hbval : b ≤ 18 := hJ b (by simp)
  have hcb : (b + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 ≤ 1 := by omega
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A ++ [b, 2, 9]) ++ [10]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++
      [(b + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10])
    (l₂ := z :: (norm 10 A.reverse (b / 10)).1.reverse)
    (l₁' := [2 + (b + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10, 9, 0])
    (l₂' := [b % 10, 3, 0]) (by simp [norm_length])
  refine ⟨List.zipWith (· + ·) ((norm 10 A (mwcU 10 (B t) (U t))).1 ++
    [(b + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10])
    (z :: (norm 10 A.reverse (b / 10)).1.reverse), ?_⟩
  rw [← hm]
  rcases (by omega : (b + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 0 ∨
    (b + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 1) with hc0 | hc0
  all_goals simpa [evenMiddle, norm_append, norm_cons, hr, hc0, z, List.append_assoc] using hs

theorem odd_w120_prefix (t : Nat) (A K : List Nat) (w : Nat)
    (ht : t % 6 = 3) (hJ : ∀ v ∈ A ++ [w, 12, 0], v ≤ 18)
    (hout : (w + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 1)
    (h : mwNextJ 10 (B t) (U t) (A ++ [w, 12, 0]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [(w + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10 +
      (w + 1) % 10, 5, 1] := by
  obtain ⟨D, hD⟩ := odd_suffix_formula t A [w, 12, 0] K (by omega) hJ h
  have hr : rightCarry t = 0 := by simp [rightCarry, ht]
  exact ⟨D, by simpa [norm_cons, hr, hout] using hD⟩

theorem even_q51_prefix (t : Nat) (A K : List Nat) (q : Nat)
    (ht : t % 6 = 4) (hq : q ≤ 6) (hJ : ∀ v ∈ A ++ [q, 5, 1], v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ [q, 5, 1]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [5 + q, 6] := by
  have hb : ∀ v ∈ (A ++ [q, 5]) ++ [1], v ≤ 18 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hJ
  have hm := ((even_splice_iff t (A ++ [q, 5]) K 1 (by omega) hb).mp
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h)).2
  have hr : rightCarry t = 0 := by simp [rightCarry, ht]
  have hc := prefix_carry_le t A [q, 5, 1] hJ
  have hqc : (q + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 0 := by omega
  have hq0 : q / 10 = 0 := by omega
  have hqm : q % 10 = q := Nat.mod_eq_of_lt (by omega)
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A ++ [q, 5]) ++ [1]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a + b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++
      [(q + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10])
    (l₂ := z :: (norm 10 A.reverse 0).1.reverse)
    (l₁' := [5, 1]) (l₂' := [q, 5]) (by simp [norm_length])
  refine ⟨List.zipWith (· + ·) ((norm 10 A (mwcU 10 (B t) (U t))).1 ++
    [(q + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10])
    (z :: (norm 10 A.reverse 0).1.reverse), ?_⟩
  rw [← hm]
  simpa [evenMiddle, norm_append, norm_cons, hr, hqc, hq0, hqm, z, List.append_assoc] using hs

theorem odd_y6_prefix (t : Nat) (A K : List Nat) (y : Nat)
    (ht : t % 6 = 5) (hJ : ∀ v ∈ A ++ [y, 6], v ≤ 18)
    (hout : (y + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 1)
    (h : mwNextJ 10 (B t) (U t) (A ++ [y, 6]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [(y + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10 + y % 10, 13] := by
  obtain ⟨D, hD⟩ := odd_suffix_formula t A [y, 6] K (by omega) hJ h
  have hr : rightCarry t = 0 := by simp [rightCarry, ht]
  exact ⟨D, by simpa [norm_cons, hr, hout] using hD⟩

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

/-- Eight original splices force the adjoining prefix, including its actual
carry inputs. This theorem does not assert those splices exist. -/
theorem neutral_prefix_compatibility (t : Nat) (J : Nat → List Nat)
    (A : List Nat) (a : Nat)
    (ht : t % 6 = 1) (hstart : J 0 = A ++ [a, 11, 4, 5])
    (hin : (norm 10 (A ++ [a]) (mwcU 10 (B t) (U t))).2 = 0)
    (hb : ∀ i < 8, ∀ v ∈ J i, v ≤ 18)
    (hs : ∀ i < 8,
      mwNextJ 10 (B (t + i)) (U (t + i)) (J i) (V (t + i)) (C (t + i)) =
        U (t + i + 1) ++ (J (i + 1) ++ V (t + i + 1))) :
    (a = 4 ∨ a = 9) ∧ (norm 10 A (mwcU 10 (B t) (U t))).2 = 0 ∧
    ∃ D1 D2 D3 D4 D5,
      J 1 = D1 ++ [9, 2, 9, 10] ∧ J 2 = D2 ++ [12, 12, 0] ∧
      J 3 = D3 ++ [5, 5, 1] ∧ J 4 = D4 ++ [10, 6] ∧ J 5 = D5 ++ [1, 13] ∧
      (norm 10 D1 (mwcU 10 (B (t + 1)) (U (t + 1)))).2 = 1 ∧
      (norm 10 D2 (mwcU 10 (B (t + 2)) (U (t + 2)))).2 = 0 ∧
      (norm 10 D4 (mwcU 10 (B (t + 4)) (U (t + 4)))).2 = 1 := by
  have hstart' : J 0 = (A ++ [a]) ++ [11, 4, 5] := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hstart
  obtain ⟨R1, R2, R3, R4, R5, hr1, hr2, hr3, hr4, hr5, hrc2, hrc4⟩ :=
    neutral_branch_regenerates_thirteen t J (A ++ [a]) ht hstart' hin
      (fun i hi => hb i (by omega)) (fun i hi => hs i (by omega))
  have hb0 : ∀ v ∈ A ++ [a, 11, 4, 5], v ≤ 18 := by simpa only [hstart] using hb 0 (by decide)
  have hs0 : mwNextJ 10 (B t) (U t) (A ++ [a, 11, 4, 5]) (V t) (C t) =
      U (t + 1) ++ (J 1 ++ V (t + 1)) := by
    simpa only [hstart, Nat.add_zero] using hs 0 (by decide)
  let e0 := (norm 10 A (mwcU 10 (B t) (U t))).2
  have he0 : e0 ≤ 1 := prefix_carry_le t A [a, 11, 4, 5] hb0
  have ha : a ≤ 18 := hb0 a (by simp)
  have haout : a + e0 < 10 := by
    have hh : (a + e0) / 10 = 0 := by simpa [e0, norm_append, norm_cons] using hin
    omega
  let b := (a + e0) % 10 + (a + 1) % 10
  obtain ⟨D1, h1⟩ := odd_a1145_prefix t A (J 1) a ht hb0 hin hs0
  change J 1 = D1 ++ [b, 2, 9, 10] at h1
  have hb1 : ∀ v ∈ D1 ++ [b, 2, 9, 10], v ≤ 18 := by simpa only [h1] using hb 1 (by decide)
  have hs1 := hs 1 (by decide)
  rw [h1] at hs1
  let e1 := (norm 10 D1 (mwcU 10 (B (t + 1)) (U (t + 1)))).2
  have he1 : e1 ≤ 1 := prefix_carry_le (t + 1) D1 [b, 2, 9, 10] hb1
  have hbb : b ≤ 18 := hb1 b (by simp)
  let w := 2 + (b + e1) / 10 + b % 10
  have hw := neutral_third_bound b e1 hbb he1
  change w ≤ 12 ∧ (w = 12 → b = 9 ∧ e1 = 1) at hw
  obtain ⟨D2, h2⟩ := even_b2910_prefix (t + 1) D1 (J 2) b (by omega) hb1 hs1
  change J 2 = D2 ++ [w, 12, 0] at h2
  have er2 : R2 = D2 ++ [w] := (List.append_left_inj [12, 0]).mp (by
    rw [← hr2, h2]
    simp only [List.append_assoc, List.cons_append, List.nil_append])
  rw [er2] at hrc2
  let e2 := (norm 10 D2 (mwcU 10 (B (t + 2)) (U (t + 2)))).2
  have houtw : (w + e2) / 10 = 1 := by simpa [e2, norm_append, norm_cons] using hrc2
  have hb2 : ∀ v ∈ D2 ++ [w, 12, 0], v ≤ 18 := by simpa only [h2] using hb 2 (by decide)
  have he2 : e2 ≤ 1 := prefix_carry_le (t + 2) D2 [w, 12, 0] hb2
  let q := (w + e2) % 10 + (w + 1) % 10
  have hq := neutral_odd_third w e2 hw.1 he2 houtw
  change q ≤ 6 ∧ (q = 5 → w = 12 ∧ e2 = 0) at hq
  have hs2 := hs 2 (by decide)
  rw [h2] at hs2
  obtain ⟨D3, h3⟩ := odd_w120_prefix (t + 2) D2 (J 3) w (by omega) hb2 houtw hs2
  change J 3 = D3 ++ [q, 5, 1] at h3
  have hb3 : ∀ v ∈ D3 ++ [q, 5, 1], v ≤ 18 := by simpa only [h3] using hb 3 (by decide)
  have hs3 := hs 3 (by decide)
  rw [h3] at hs3
  obtain ⟨D4, h4⟩ := even_q51_prefix (t + 3) D3 (J 4) q (by omega) hq.1 hb3 hs3
  have er4 : R4 = D4 ++ [5 + q] := (List.append_left_inj [6]).mp (by
    rw [← hr4, h4]
    simp only [List.append_assoc, List.cons_append, List.nil_append])
  rw [er4] at hrc4
  let e4 := (norm 10 D4 (mwcU 10 (B (t + 4)) (U (t + 4)))).2
  have houty : (5 + q + e4) / 10 = 1 := by simpa [e4, norm_append, norm_cons] using hrc4
  have hb4 : ∀ v ∈ D4 ++ [5 + q, 6], v ≤ 18 := by simpa only [h4] using hb 4 (by decide)
  have he4 : e4 ≤ 1 := prefix_carry_le (t + 4) D4 [5 + q, 6] hb4
  have hs4 := hs 4 (by decide)
  rw [h4] at hs4
  let z := (5 + q + e4) % 10 + (5 + q) % 10
  obtain ⟨D5, h5⟩ := odd_y6_prefix (t + 4) D4 (J 5) (5 + q) (by omega) hb4 houty hs4
  change J 5 = D5 ++ [z, 13] at h5
  have hl6 := splice_length (t + 5) (J 5) (J 6) (hb 5 (by decide)) (hs 5 (by decide))
  obtain ⟨A6, x6, h6⟩ := last_decomp (J 6) (by rw [hl6, h5]; simp)
  have hl7 := splice_length (t + 6) (J 6) (J 7) (hb 6 (by decide)) (hs 6 (by decide))
  obtain ⟨A7, x7, h7⟩ := last_decomp (J 7) (by rw [hl7, h6]; simp)
  have hb5 : ∀ v ∈ (D5 ++ [z]) ++ [13], v ≤ 18 := by
    simpa only [h5, List.append_assoc, List.cons_append, List.nil_append] using hb 5 (by decide)
  have hb6 : ∀ v ∈ A6 ++ [x6], v ≤ 18 := by simpa only [h6] using hb 6 (by decide)
  have hb7 : ∀ v ∈ A7 ++ [x7], v ≤ 18 := by simpa only [h7] using hb 7 (by decide)
  have ht0 : (t + 5) % 6 = 0 := by omega
  have hf := phase01_forced_tail (t + 5) (D5 ++ [z]) A6 A7 (J 8) 13 x6 x7 ht0 hb5 hb6 hb7
    (by simpa only [h5, h6, Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append] using hs 5 (by decide))
    (by simpa only [h6, h7, Nat.add_assoc] using hs 6 (by decide))
    (by simpa only [h7, Nat.add_assoc] using hs 7 (by decide))
  have hz := phase0_penultimate (t + 5) D5 A6 13 z ht0 hb5
    (by simpa only [h5, h6, hf.1, Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append] using hs 5 (by decide))
  have hback := neutral_return_neighbor q e4 hq.1 he4 houty hz
  have hwback := hq.2 hback.1
  have hbback := hw.2 hwback.1
  have haback := neutral_predecessor_nine a e0 ha he0 haout hbback.1
  refine ⟨haback.1, haback.2, D1, D2, D3, D4, D5, ?_, ?_, ?_, ?_, ?_, hbback.2, hwback.2, hback.2.1⟩
  · simpa only [hbback.1] using h1
  · simpa only [hwback.1] using h2
  · simpa only [hback.1] using h3
  · simpa only [hback.1] using h4
  · have hz1 : z = 1 := hback.2.2
    simpa only [hz1] using h5

#print axioms odd_a1145_prefix
#print axioms even_b2910_prefix
#print axioms odd_w120_prefix
#print axioms even_q51_prefix
#print axioms odd_y6_prefix
#print axioms neutral_prefix_compatibility
end V3NeutralPrefix
