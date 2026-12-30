import P196.Boundaries.V3Junctions.NeutralPrefix.ForwardTailCompatibility

/-! The actual third-phase carry in each of the three phase-one pair branches. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail V3NeutralPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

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
    (hJ : ∀ x ∈ A ++ S, x ≤ 18) :
    (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 := by
  apply norm_carry_le_one 10 (by decide) A _
  · intro x hx
    exact hJ x (by simp [hx])
  · exact (background_hyp t (A ++ S) hJ).cU_le

theorem phase1_pair_four_splices_exact (t : Nat) (J : Nat → List Nat)
    (A : List Nat) (v : Nat) (ht : t % 6 = 1)
    (hstart : J 0 = A ++ [v,5])
    (hb : ∀ i < 4, ∀ x ∈ J i, x ≤ 18)
    (hs : ∀ i < 4,
      mwNextJ 10 (B (t+i)) (U (t+i)) (J i) (V (t+i)) (C (t+i)) =
        U (t+i+1) ++ (J (i+1) ++ V (t+i+1))) :
    ∃ D E F,
      let e := (norm 10 A (mwcU 10 (B t) (U t))).2
      let f := (norm 10 D (mwcU 10 (B (t+1)) (U (t+1)))).2
      let g := (norm 10 E (mwcU 10 (B (t+2)) (U (t+2)))).2
      J 1 = D ++ [2*v+e,10] ∧
      ((v=2 ∧ e=0 ∧ J 2=E++[5] ∧ J 3=F++[10] ∧ g=0) ∨
       (v=4 ∧ e=1 ∧ f=0 ∧ J 2=E++[0] ∧ J 3=F++[1] ∧ g=1) ∨
       (v=6 ∧ e=1 ∧ J 2=E++[5] ∧ J 3=F++[10] ∧ g=0)) := by
  obtain ⟨D,h1,hbranches⟩ := phase1_pair_four_splices t J A v ht hstart hb hs
  let e := (norm 10 A (mwcU 10 (B t) (U t))).2
  let f := (norm 10 D (mwcU 10 (B (t+1)) (U (t+1)))).2
  change J 1 = D ++ [2*v+e,10] at h1
  change (v=2 ∧ e=0) ∨ (v=4 ∧ e=1 ∧ f=0) ∨ (v=6 ∧ e=1) at hbranches
  have hb1 : ∀ x ∈ (D ++ [2*v+e]) ++ [10], x ≤ 18 := by
    simpa only [h1,List.append_assoc,List.cons_append,List.nil_append] using hb 1 (by decide)
  have hf : f ≤ 1 := prefix_carry_le (t+1) D [2*v+e,10]
    (by simpa only [h1] using hb 1 (by decide))
  have hl2 := splice_length (t+1) (J 1) (J 2) (hb 1 (by decide)) (hs 1 (by decide))
  obtain ⟨E,x2,h2⟩ := last_decomp (J 2) (by rw [hl2,h1]; simp)
  have he := even_next_tail (t+1) D E 10 (2*v+e) x2 (by omega) hb1
    (by simpa only [h1,h2,List.append_assoc,List.cons_append,List.nil_append] using hs 1 (by decide))
  have ht1 : (t+1)%6=2 := by omega
  have hr : rightCarry (t+1)=1 := by simp [rightCarry,ht1]
  change x2 = (10+(2*v+e+f)/10)%10 + (2*v+e+(10+rightCarry (t+1))/10)%10 at he
  rw [hr] at he
  have hb2 : ∀ x ∈ E ++ [x2], x ≤ 18 := by simpa only [h2] using hb 2 (by decide)
  let g := (norm 10 E (mwcU 10 (B (t+2)) (U (t+2)))).2
  have hg : g ≤ 1 := prefix_carry_le (t+2) E [x2] hb2
  have hl3 := splice_length (t+2) (J 2) (J 3) (hb 2 (by decide)) (hs 2 (by decide))
  obtain ⟨F,x3,h3⟩ := last_decomp (J 3) (by rw [hl3,h2]; simp)
  have ho := odd_next_tail (t+2) E F x2 x3 (by omega) hb2
    (by simpa only [h2,h3,Nat.add_assoc] using hs 2 (by decide))
  have hoEq := ho.1
  change x3=2*x2+g at hoEq
  have hc := tail_constraint (t+3) F (J 4) x3
    (by simpa only [h3] using hb 3 (by decide))
    (by simpa only [h3,Nat.add_assoc] using hs 3 (by decide))
  have ht3 : (t+3)%6=4 := by omega
  simp only [tailAllowed,ht3,Nat.reduceEqDiff,or_true,true_or,↓reduceIte] at hc
  refine ⟨D,E,F,h1,?_⟩
  rcases hbranches with ⟨hv,he0⟩ | ⟨hv,he1,hf0⟩ | ⟨hv,he1⟩
  · have hx2 : x2=5 := by rw [hv,he0] at he; omega
    have hx3 : x3=10 ∧ g=0 := by omega
    exact Or.inl ⟨hv,he0,by simpa only [hx2] using h2,
      by simpa only [hx3.1] using h3,hx3.2⟩
  · have hx2 : x2=0 := by rw [hv,he1,hf0] at he; omega
    have hx3 : x3=1 ∧ g=1 := by omega
    exact Or.inr (Or.inl ⟨hv,he1,hf0,by simpa only [hx2] using h2,
      by simpa only [hx3.1] using h3,hx3.2⟩)
  · have hx2 : x2=5 := by rw [hv,he1] at he; omega
    have hx3 : x3=10 ∧ g=0 := by omega
    exact Or.inr (Or.inr ⟨hv,he1,by simpa only [hx2] using h2,
      by simpa only [hx3.1] using h3,hx3.2⟩)

#print axioms phase1_pair_four_splices_exact
end V3BackwardCompatibility
