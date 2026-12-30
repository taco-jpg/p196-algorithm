import P196.Boundaries.UniformCaps.UniformZeroCap.Edge

/-! Exclusion of the uniform-zero returning cap family for the unchanged
original 228-frame interface, at every finite cap width. -/
namespace N76UniformZeroCap
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem zero_bounded (n : Nat) : bounded (List.replicate n 0) := by
  intro x hx
  simp only [List.mem_replicate] at hx
  rcases hx with ⟨_,rfl⟩
  decide

private theorem exit_zeros (n : Nat) : exitCarry (List.replicate n 0) 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,exitCarry,Nat.zero_add,Nat.zero_div] using ih

private theorem body1_zeros (n : Nat) :
    body1 (List.replicate n 0) 1 0=List.replicate n 0++[1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change body1 (0::List.replicate n 0) 1 0=0::(List.replicate n 0++[1])
    rw [body1_zero _ _ _ (by decide) (zero_bounded n),ih]

/-- The actual phase-zero right border requires five, while a wholly zero
cap produces one there, so the returning stream must have a nonzero front. -/
theorem phase_zero_nonconstant (n : Nat) (Z : List Nat) :
    ¬ Accept (rightFrame (tableFrame 0) 0 0 0)
      (0::0::List.replicate n 0) (0::0::Z) := by
  intro h
  have hL : (if exitCarry (List.replicate n 0) 0=0 then
      (tableFrame 0).lowHead0 else (tableFrame 0).lowHead1)=[0] := by
    rw [exit_zeros]
    rfl
  have he := h.2.2.1
  rw [raw_one (tableFrame 0) 0 _ (table_shape 0 (by decide)) (by decide)
    (zero_bounded n) hL] at he
  change 0::0::body1 (List.replicate n 0) 1 0=0::0::(Z++[5]) at he
  have hh := (List.cons.inj (List.cons.inj he).2).2
  rw [body1_zeros] at hh
  have hx := congrArg List.reverse hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append] at hx
  have hnum : 1=5 := (List.cons.inj hx).1
  omega

/-- No finite right-cap stream can close through all original 228 frames
against the zero bulk. The nonzero front is nonincreasing, and phase seven
strictly advances it; the genuine 227-to-zero closure is contradictory. -/
theorem no_right_zero_caps (R : Nat → List Nat) :
    ¬ (∀ t, t<228 →
      Accept (rightFrame (tableFrame (t%76)) 0 0 0)
        (0::0::R t) (0::0::R ((t+1)%228))) := by
  intro hr
  have hstart : ∃ i, Front (R 0) i := by
    rcases front_or_zero (R 0) with h | hz
    · exact h
    · have h0 := hr 0 (by decide)
      change Accept (rightFrame (tableFrame 0) 0 0 0) (0::0::R 0) (0::0::R 1) at h0
      rw [hz] at h0
      exact False.elim (phase_zero_nonconstant _ _ h0)
  obtain ⟨i0,hf0⟩ := hstart
  have hwalk : ∀ n, n≤228 →
      ∃ i, Front (R (n%228)) i ∧ i+(if 8≤n then 1 else 0)≤i0 := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨i0,by simpa using hf0,by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨i,hFi,hi⟩ := ih (by omega)
      have ht : n<228 := by omega
      have hs := hr n ht
      have hF : Front (R n) i := by simpa only [Nat.mod_eq_of_lt ht] using hFi
      obtain ⟨j,hFj,hj⟩ := cap_front (tableFrame (n%76)) (R n) (R ((n+1)%228)) i
        (table_shape _ (Nat.mod_lt _ (by decide))) hs hF
      refine ⟨j,?_,?_⟩
      · simpa only [Nat.succ_eq_add_one] using hFj
      · by_cases he : 8≤n
        · have he' : 8≤n+1 := by omega
          simp only [if_pos he] at hi
          simp only [Nat.succ_eq_add_one,if_pos he']
          omega
        · by_cases h7 : n=7
          · subst n
            have hc7 : (tableFrame (7%76)).targetLeft.length=1 := by decide
            rw [hc7] at hj
            simp at hi ⊢
            omega
          · have he' : ¬ 8≤n+1 := by omega
            simp only [if_neg he] at hi
            simp only [Nat.succ_eq_add_one,if_neg he']
            omega
  obtain ⟨j,hfj,hj⟩ := hwalk 228 (by decide)
  have hf' : Front (R 0) j := by simpa using hfj
  have hji : j=i0 := hf'.zeros.symm.trans hf0.zeros
  have hbad : j+1≤i0 := by simpa using hj
  omega

/-- The zero scalar bulk admits no exact two-cap certificate at any widths. -/
theorem no_zero_caps (P R : Nat → List Nat) :
    ¬ Caps228 P R (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  intro h
  apply no_right_zero_caps R
  intro t ht
  simpa only [List.cons_append,List.nil_append] using h.right t ht

#print axioms phase_zero_nonconstant
#print axioms no_right_zero_caps
#print axioms no_zero_caps
end N76UniformZeroCap
