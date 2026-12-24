import P196.Boundaries.V3Junctions.NeutralPrefix.ForwardTailCompatibility

/-! Exact exact six-phase transport of the next neutral-prefix coefficient. -/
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
  rw [norm_append,List.reverse_append,norm_append,List.reverse_append] at hm
  rw [List.zipWith_append (by simp [norm_length])] at hm
  exact ⟨_,hm.symm⟩

theorem odd_ba1145_prefix (t : Nat) (A K : List Nat) (b a : Nat)
    (ht : t % 6 = 1) (ha : a = 4 ∨ a = 9)
    (hJ : ∀ v ∈ A ++ [b,a,11,4,5], v ≤ 18)
    (hout : (norm 10 (A ++ [b]) (mwcU 10 (B t) (U t))).2 = 0)
    (h : mwNextJ 10 (B t) (U t) (A ++ [b,a,11,4,5]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [(b + (norm 10 A (mwcU 10 (B t) (U t))).2) % 10 +
      (b + a / 9) % 10,9,2,9,10] := by
  obtain ⟨D,hD⟩ := odd_suffix_formula t A [b,a,11,4,5] K (by omega) hJ h
  have hr : rightCarry t = 0 := by simp [rightCarry,ht]
  have hbc : (b + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 0 := by
    simpa [norm_append,norm_cons] using hout
  rcases ha with rfl | rfl
  · exact ⟨D,by simpa [norm_cons,hr,hbc] using hD⟩
  · exact ⟨D,by simpa [norm_cons,hr,hbc] using hD⟩

theorem even_b92910_prefix (t : Nat) (A K : List Nat) (b : Nat)
    (ht : t % 6 = 2) (hJ : ∀ v ∈ A ++ [b,9,2,9,10], v ≤ 18)
    (hout : (b + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 1)
    (h : mwNextJ 10 (B t) (U t) (A ++ [b,9,2,9,10]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [b % 10,12,12,0] := by
  have hb : ∀ v ∈ (A ++ [b,9,2,9]) ++ [10], v ≤ 18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A ++ [b,9,2,9]) K 10 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t = 1 := by simp [rightCarry,ht]
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A ++ [b,9,2,9]) ++ [10]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++
      [(b + (norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (l₂ := z :: (norm 10 A.reverse (b/10)).1.reverse)
    (l₁' := [0,3,9,0]) (l₂' := [b%10,9,3,0]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1 ++
    [(b + (norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (z :: (norm 10 A.reverse (b/10)).1.reverse),?_⟩
  rw [←hm]
  simpa [evenMiddle,norm_append,norm_cons,hr,hout,z,List.append_assoc] using hs

theorem odd_r12120_prefix (t : Nat) (A K : List Nat) (r : Nat)
    (ht : t % 6 = 3) (hJ : ∀ v ∈ A ++ [r,12,12,0], v ≤ 18)
    (hout : (r + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 0)
    (h : mwNextJ 10 (B t) (U t) (A ++ [r,12,12,0]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [(r + (norm 10 A (mwcU 10 (B t) (U t))).2)%10 +
      (r+1)%10,5,5,1] := by
  obtain ⟨D,hD⟩ := odd_suffix_formula t A [r,12,12,0] K (by omega) hJ h
  have hr : rightCarry t = 0 := by simp [rightCarry,ht]
  exact ⟨D,by simpa [norm_cons,hr,hout] using hD⟩

theorem even_r551_prefix (t : Nat) (A K : List Nat) (r : Nat)
    (ht : t % 6 = 4) (hJ : ∀ v ∈ A ++ [r,5,5,1], v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ [r,5,5,1]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [5 + (r + (norm 10 A (mwcU 10 (B t) (U t))).2)/10 + r%10,10,6] := by
  have hb : ∀ v ∈ (A ++ [r,5,5]) ++ [1], v ≤ 18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A ++ [r,5,5]) K 1 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t = 0 := by simp [rightCarry,ht]
  have hc := prefix_carry_le t A [r,5,5,1] hJ
  have hv : r ≤ 18 := hJ r (by simp)
  have hcr : (r + (norm 10 A (mwcU 10 (B t) (U t))).2)/10 ≤ 1 := by omega
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A ++ [r,5,5]) ++ [1]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++
      [(r + (norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (l₂ := z :: (norm 10 A.reverse (r/10)).1.reverse)
    (l₁' := [5 + (r + (norm 10 A (mwcU 10 (B t) (U t))).2)/10,5,1])
    (l₂' := [r%10,5,5]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1 ++
    [(r + (norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (z :: (norm 10 A.reverse (r/10)).1.reverse),?_⟩
  rw [←hm]
  rcases (by omega : (r + (norm 10 A (mwcU 10 (B t) (U t))).2)/10 = 0 ∨
    (r + (norm 10 A (mwcU 10 (B t) (U t))).2)/10 = 1) with hcr0 | hcr0
  all_goals simpa [evenMiddle,norm_append,norm_cons,hr,hcr0,z,List.append_assoc] using hs

theorem odd_s106_prefix (t : Nat) (A K : List Nat) (s : Nat)
    (ht : t % 6 = 5) (hJ : ∀ v ∈ A ++ [s,10,6], v ≤ 18)
    (hout : (s + (norm 10 A (mwcU 10 (B t) (U t))).2)/10 = 1)
    (h : mwNextJ 10 (B t) (U t) (A ++ [s,10,6]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [(s + (norm 10 A (mwcU 10 (B t) (U t))).2)%10 +
      (s+1)%10,1,13] := by
  obtain ⟨D,hD⟩ := odd_suffix_formula t A [s,10,6] K (by omega) hJ h
  have hr : rightCarry t = 0 := by simp [rightCarry,ht]
  exact ⟨D,by simpa [norm_cons,hr,hout] using hD⟩

theorem even_u113_prefix (t : Nat) (A K : List Nat) (u : Nat)
    (ht : t % 6 = 0) (hJ : ∀ v ∈ A ++ [u,1,13], v ≤ 18)
    (h : mwNextJ 10 (B t) (U t) (A ++ [u,1,13]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [1 + (u + (norm 10 A (mwcU 10 (B t) (U t))).2)/10 + u%10,5] := by
  have hb : ∀ v ∈ (A ++ [u,1]) ++ [13], v ≤ 18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A ++ [u,1]) K 13 (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t = 1 := by simp [rightCarry,ht]
  have hc := prefix_carry_le t A [u,1,13] hJ
  have hv : u ≤ 18 := hJ u (by simp)
  have hcu : (u + (norm 10 A (mwcU 10 (B t) (U t))).2)/10 ≤ 1 := by omega
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A ++ [u,1]) ++ [13]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++
      [(u + (norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (l₂ := z :: (norm 10 A.reverse (u/10)).1.reverse)
    (l₁' := [1 + (u + (norm 10 A (mwcU 10 (B t) (U t))).2)/10,3])
    (l₂' := [u%10,2]) (by simp [norm_length])
  refine ⟨List.zipWith (·+·) ((norm 10 A (mwcU 10 (B t) (U t))).1 ++
    [(u + (norm 10 A (mwcU 10 (B t) (U t))).2)%10])
    (z :: (norm 10 A.reverse (u/10)).1.reverse),?_⟩
  rw [←hm]
  rcases (by omega : (u + (norm 10 A (mwcU 10 (B t) (U t))).2)/10 = 0 ∨
    (u + (norm 10 A (mwcU 10 (B t) (U t))).2)/10 = 1) with hcu0 | hcu0
  all_goals simpa [evenMiddle,norm_append,norm_cons,hr,hcu0,z,List.append_assoc] using hs

#print axioms odd_ba1145_prefix
#print axioms even_b92910_prefix
#print axioms odd_r12120_prefix
#print axioms even_r551_prefix
#print axioms odd_s106_prefix
#print axioms even_u113_prefix
end V3NeutralPrefix
