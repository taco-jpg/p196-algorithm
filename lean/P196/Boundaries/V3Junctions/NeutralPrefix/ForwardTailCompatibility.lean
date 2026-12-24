import P196.Boundaries.V3Junctions.NeutralPrefix.Compatibility

/-! Exact forward compatibility of the phase1 terminal pair.
Every carry in the main theorem is obtained from the original normalization. -/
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

private theorem phase1_v5_step (t : Nat) (A K : List Nat) (v : Nat)
    (ht : t % 6 = 1) (hJ : ∀ x ∈ A ++ [v,5], x ≤ 18)
    (hout : (norm 10 (A ++ [v]) (mwcU 10 (B t) (U t))).2 = 0)
    (h : mwNextJ 10 (B t) (U t) (A ++ [v,5]) (V t) (C t) =
      U (t + 1) ++ (K ++ V (t + 1))) :
    ∃ D, K = D ++ [2 * v + (norm 10 A (mwcU 10 (B t) (U t))).2,10] := by
  have hm := ((odd_splice_iff t (A ++ [v,5]) K (by omega) hJ).mp h).2.2
  unfold oddMiddle at hm
  rw [norm_append, List.reverse_append, norm_append, List.reverse_append] at hm
  rw [List.zipWith_append (by simp [norm_length])] at hm
  have hr : rightCarry t = 0 := by simp [rightCarry, ht]
  have hvc : (v + (norm 10 A (mwcU 10 (B t) (U t))).2) / 10 = 0 := by
    simpa [norm_append, norm_cons] using hout
  have hvc' : v + (norm 10 A (mwcU 10 (B t) (U t))).2 < 10 := by omega
  have hv' : v < 10 := by omega
  refine ⟨List.zipWith (· + ·) (norm 10 A (mwcU 10 (B t) (U t))).1
    (norm 10 A.reverse (norm 10 [v,5].reverse (rightCarry t)).2).1.reverse, ?_⟩
  simpa [norm_cons, hr, hvc, Nat.mod_eq_of_lt hvc', Nat.mod_eq_of_lt hv',
    Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm.symm

private theorem phase1_pair_arithmetic (v e f : Nat)
    (hv : v ≤ 9) (he : e ≤ 1) (hf : f ≤ 1)
    (hin : v + e < 10)
    (hout : (2 * v + e + f) / 10 + (2 * v + e + 1) % 10 = 0 ∨
      (2 * v + e + f) / 10 + (2 * v + e + 1) % 10 = 5) :
    (v = 2 ∧ e = 0) ∨ (v = 4 ∧ e = 1 ∧ f = 0) ∨ (v = 6 ∧ e = 1) := by
  have h : ∀ vv : Fin 10, ∀ ee ff : Fin 2, vv.val + ee.val < 10 →
      ((2 * vv.val + ee.val + ff.val) / 10 + (2 * vv.val + ee.val + 1) % 10 = 0 ∨
       (2 * vv.val + ee.val + ff.val) / 10 + (2 * vv.val + ee.val + 1) % 10 = 5) →
      (vv.val = 2 ∧ ee.val = 0) ∨ (vv.val = 4 ∧ ee.val = 1 ∧ ff.val = 0) ∨
      (vv.val = 6 ∧ ee.val = 1) := by decide +kernel
  exact h ⟨v, by omega⟩ ⟨e, by omega⟩ ⟨f, by omega⟩ hin hout

/-- Four complete splices beginning with a terminal5 constrain its neighbor
and the actual low carries. The other junction coefficients remain arbitrary. -/
theorem phase1_pair_four_splices (t : Nat) (J : Nat → List Nat)
    (A : List Nat) (v : Nat) (ht : t % 6 = 1)
    (hstart : J 0 = A ++ [v,5])
    (hb : ∀ i < 4, ∀ x ∈ J i, x ≤ 18)
    (hs : ∀ i < 4,
      mwNextJ 10 (B (t + i)) (U (t + i)) (J i) (V (t + i)) (C (t + i)) =
        U (t + i + 1) ++ (J (i + 1) ++ V (t + i + 1))) :
    ∃ D,
      J 1 = D ++ [2 * v + (norm 10 A (mwcU 10 (B t) (U t))).2,10] ∧
      ((v = 2 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2 = 0) ∨
       (v = 4 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2 = 1 ∧
         (norm 10 D (mwcU 10 (B (t + 1)) (U (t + 1)))).2 = 0) ∨
       (v = 6 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2 = 1)) := by
  have hb0 : ∀ x ∈ A ++ [v,5], x ≤ 18 := by simpa only [hstart] using hb 0 (by decide)
  have hb0' : ∀ x ∈ (A ++ [v]) ++ [5], x ≤ 18 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hb0
  have hs0 := hs 0 (by decide)
  simp only [Nat.add_zero, hstart] at hs0
  have hl1 := splice_length t (J 0) (J 1) (by simpa using hb 0 (by decide))
    (by simpa using hs 0 (by decide))
  obtain ⟨A1,x1,h1⟩ := last_decomp (J 1) (by rw [hl1,hstart]; simp)
  have htail1 := odd_next_tail t (A ++ [v]) A1 5 x1 (by omega) hb0'
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append,h1] using hs0)
  have htail1c := tail_constraint (t + 1) A1 (J 2) x1
    (by simpa only [h1] using hb 1 (by decide))
    (by simpa only [h1] using hs 1 (by decide))
  have ht1 : (t + 1) % 6 = 2 := by omega
  simp only [tailAllowed,ht1,Nat.reduceEqDiff,or_true,true_or,↓reduceIte] at htail1c
  have hx1 : x1 = 10 := by omega
  have hout : (norm 10 (A ++ [v]) (mwcU 10 (B t) (U t))).2 = 0 := by omega
  let e := (norm 10 A (mwcU 10 (B t) (U t))).2
  have he : e ≤ 1 := prefix_carry_le t A [v,5] hb0
  have hve : v + e < 10 := by
    have hh : (v + e) / 10 = 0 := by simpa [e,norm_append,norm_cons] using hout
    omega
  obtain ⟨D,hD⟩ := phase1_v5_step t A (J 1) v ht hb0 hout hs0
  change J 1 = D ++ [2*v+e,10] at hD
  have hb1 : ∀ x ∈ (D ++ [2*v+e]) ++ [10], x ≤ 18 := by
    simpa only [hD,List.append_assoc,List.cons_append,List.nil_append] using hb 1 (by decide)
  let f := (norm 10 D (mwcU 10 (B (t + 1)) (U (t + 1)))).2
  have hf : f ≤ 1 := prefix_carry_le (t + 1) D [2*v+e,10]
    (by simpa only [hD] using hb 1 (by decide))
  have hl2 := splice_length (t + 1) (J 1) (J 2) (hb 1 (by decide)) (hs 1 (by decide))
  obtain ⟨A2,x2,h2⟩ := last_decomp (J 2) (by rw [hl2,hD]; simp)
  have hx2 := even_next_tail (t + 1) D A2 10 (2*v+e) x2 (by omega) hb1
    (by simpa only [hD,h2,List.append_assoc,List.cons_append,List.nil_append] using hs 1 (by decide))
  have hr1 : rightCarry (t + 1) = 1 := by simp [rightCarry,ht1]
  have hsum : 2*v+e ≤ 18 := hb1 (2*v+e) (by simp)
  have hdiv : (2*v+e+f)/10 ≤ 1 := by omega
  have hdiv' : (10+(2*v+e+f)/10)%10 = (2*v+e+f)/10 := by omega
  change x2 = (10 + (2*v+e+f)/10)%10 + (2*v+e+(10+rightCarry (t+1))/10)%10 at hx2
  rw [hdiv',hr1] at hx2
  change x2 = (2*v+e+f)/10 + (2*v+e+1)%10 at hx2
  have hl3 := splice_length (t + 2) (J 2) (J 3) (hb 2 (by decide)) (hs 2 (by decide))
  obtain ⟨A3,x3,h3⟩ := last_decomp (J 3) (by rw [hl3,h2]; simp)
  have htail3 := odd_next_tail (t + 2) A2 A3 x2 x3 (by omega)
    (by simpa only [h2] using hb 2 (by decide))
    (by simpa only [h2,h3,Nat.add_assoc] using hs 2 (by decide))
  have hc2 := prefix_carry_le (t + 2) A2 [x2]
    (by simpa only [h2] using hb 2 (by decide))
  have htail3c := tail_constraint (t + 3) A3 (J 4) x3
    (by simpa only [h3] using hb 3 (by decide))
    (by simpa only [h3,Nat.add_assoc] using hs 3 (by decide))
  have ht3 : (t + 3) % 6 = 4 := by omega
  simp only [tailAllowed,ht3,Nat.reduceEqDiff,or_true,true_or,↓reduceIte] at htail3c
  have hx2c : x2 = 0 ∨ x2 = 5 := by omega
  refine ⟨D,hD,?_⟩
  apply phase1_pair_arithmetic v e f (by omega) he hf hve
  simpa only [← hx2] using hx2c

#print axioms phase1_pair_four_splices
end V3NeutralPrefix
