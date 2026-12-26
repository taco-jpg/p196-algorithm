import P196.Boundaries.V3Junctions.JunctionTail.EvenSplice
import P196.Boundaries.V3Junctions.JunctionTail.TailDynamics

/-! Exact constructive analysis of an actual neutral-nine branch.
The hypotheses always contain complete original splices; no cycle exists
merely because the displayed local suffix pattern is compatible. -/
namespace V3NeutralRegeneration
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem odd_suffix (t : Nat) (A S K : List Nat) (ht : t % 2 = 1)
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

theorem neutral_1145_to_2910 (t : Nat) (A K : List Nat)
    (ht : t % 6 = 1) (hJ : ∀ v ∈ A ++ [11, 4, 5], v ≤ 18)
    (hc : (norm 10 A (mwcU 10 (B t) (U t))).2 = 0)
    (h : mwNextJ 10 (B t) (U t) (A ++ [11, 4, 5]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [2, 9, 10] := by
  obtain ⟨D, hD⟩ := odd_suffix t A [11, 4, 5] K (by omega) hJ h
  have hr : rightCarry t = 0 := by simp [rightCarry, ht]
  exact ⟨D, by simpa [norm_cons, hc, hr] using hD⟩

theorem neutral_2910_to_120 (t : Nat) (A K : List Nat)
    (ht : t % 6 = 2) (hJ : ∀ v ∈ A ++ [2, 9, 10], v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ [2, 9, 10]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [12, 0] := by
  have hb : ∀ v ∈ (A ++ [2, 9]) ++ [10], v ≤ 18 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hJ
  have hm := ((even_splice_iff t (A ++ [2, 9]) K 10 (by omega) hb).mp
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h)).2
  have hr : rightCarry t = 1 := by simp [rightCarry, ht]
  have hA : ∀ v ∈ A, v ≤ 18 := by intro v hv; exact hJ v (by simp [hv])
  have hc : (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 :=
    norm_carry_le_one 10 (by decide) A _ hA (background_hyp t (A ++ [2, 9, 10]) hJ).cU_le
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A ++ [2, 9]) ++ [10]) (V t) (C t))).1.headD 0
  rcases (by omega : (norm 10 A (mwcU 10 (B t) (U t))).2 = 0 ∨
    (norm 10 A (mwcU 10 (B t) (U t))).2 = 1) with hc0 | hc1
  · have hs := List.zipWith_append (f := fun a b : Nat => a + b)
      (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++ [2])
      (l₂ := z :: (norm 10 A.reverse 0).1.reverse)
      (l₁' := [9, 0]) (l₂' := [3, 0]) (by simp [norm_length])
    refine ⟨List.zipWith (· + ·) ((norm 10 A (mwcU 10 (B t) (U t))).1 ++ [2])
      (z :: (norm 10 A.reverse 0).1.reverse), ?_⟩
    rw [← hm]
    simpa [evenMiddle, norm_append, norm_cons, hr, hc0, z, List.append_assoc] using hs
  · have hs := List.zipWith_append (f := fun a b : Nat => a + b)
      (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++ [3])
      (l₂ := z :: (norm 10 A.reverse 0).1.reverse)
      (l₁' := [9, 0]) (l₂' := [3, 0]) (by simp [norm_length])
    refine ⟨List.zipWith (· + ·) ((norm 10 A (mwcU 10 (B t) (U t))).1 ++ [3])
      (z :: (norm 10 A.reverse 0).1.reverse), ?_⟩
    rw [← hm]
    simpa [evenMiddle, norm_append, norm_cons, hr, hc1, z, List.append_assoc] using hs

theorem neutral_120_next (t : Nat) (A K : List Nat)
    (ht : t % 6 = 3) (hJ : ∀ v ∈ A ++ [12, 0], v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ [12, 0]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [4 + (norm 10 A (mwcU 10 (B t) (U t))).2, 1] := by
  obtain ⟨D, hD⟩ := odd_suffix t A [12, 0] K (by omega) hJ h
  have hr : rightCarry t = 0 := by simp [rightCarry, ht]
  have hA : ∀ v ∈ A, v ≤ 18 := by intro v hv; exact hJ v (by simp [hv])
  have hc : (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 :=
    norm_carry_le_one 10 (by decide) A _ hA (background_hyp t (A ++ [12, 0]) hJ).cU_le
  rcases (by omega : (norm 10 A (mwcU 10 (B t) (U t))).2 = 0 ∨
    (norm 10 A (mwcU 10 (B t) (U t))).2 = 1) with hc0 | hc0
  all_goals exact ⟨D, by simpa [norm_cons, hc0, hr] using hD⟩

#print axioms neutral_1145_to_2910
#print axioms neutral_2910_to_120
#print axioms neutral_120_next
end V3NeutralRegeneration
