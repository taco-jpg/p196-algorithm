import P196.NeutralNineCap.TransparentHead

namespace NeutralNineCap.TransparentHeadCycle
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHead
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem step_length (g e c : Nat) (W Z : List Nat)
    (h : TransparentStep g e c W Z) : Z.length = W.length := by
  have H := congrArg List.length h.2.2.2.2
  by_cases hg : g=0
  · simp [wireNextRow,hg,List.length_zipWith,length_loDigits,length_hiDigits] at H
    omega
  · simp [wireNextRow,hg,List.length_zipWith,length_loDigits,length_hiDigits,List.length_dropLast] at H
    omega

private theorem all_lengths (m : Nat) (Q : Nat → List Nat) (h : Cycle m Q) :
    ∀ t, t<4*m → (Q t).length=(Q 0).length := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have he := h t (by omega)
    rw [Nat.mod_eq_of_lt (by omega : t+1<4*m)] at he
    exact (step_length _ _ _ _ _ he).trans (ih (by omega))

private theorem two_edge_heads (m : Nat) (Q : Nat → List Nat) (h : Cycle m Q)
    (hn : Q 0 ≠ []) (i : Nat) (hi : i<2*m) :
    (Q (2*i)).headD 0 ≤ (Q ((2*(i+1))%(4*m))).headD 0 ∧
    ((Q (2*i)).headD 0 = (Q ((2*(i+1))%(4*m))).headD 0 →
      (Q (2*i)).headD 0=0 ∨ (Q (2*i)).headD 0=9) := by
  have hp : 0<4*m := by omega
  have hn0 : 0<(Q 0).length := by
    cases hq : Q 0 with
    | nil => exact False.elim (hn hq)
    | cons a A => simp
  have l₀ := all_lengths m Q h (2*i) (by omega)
  have l₁ := all_lengths m Q h (2*i+1) (by omega)
  have l₂ := all_lengths m Q h ((2*(i+1))%(4*m)) (Nat.mod_lt _ hp)
  have h₀ := h (2*i) (by omega)
  have h₁ := h (2*i+1) (by omega)
  have e₀ : entryClock (2*i)=1 := by simp [entryClock,Nat.mul_mod]
  have e₁ : entryClock (2*i+1)=0 := by simp [entryClock,Nat.add_mod,Nat.mul_mod]
  rw [e₀,Nat.mod_eq_of_lt (by omega : 2*i+1<4*m)] at h₀
  rw [e₁,show 2*i+1+1=2*(i+1) by omega] at h₁
  cases E₀ : Q (2*i) with
  | nil => simp [E₀] at l₀; omega
  | cons a A =>
    cases E₁ : Q (2*i+1) with
    | nil => simp [E₁] at l₁; omega
    | cons b B =>
      cases E₂ : Q ((2*(i+1))%(4*m)) with
      | nil => simp [E₂] at l₂; omega
      | cons d D =>
        rw [E₀,E₁] at h₀
        rw [E₁,E₂] at h₁
        simpa [E₀,E₂] using head_two_edges a b d A B D _ _ h₀ h₁

private theorem bounded_monotone (F : Nat → Nat) (n : Nat)
    (h : ∀ i, i<n → F i ≤ F (i+1)) :
    ∀ i j, i≤j → j≤n → F i ≤ F j := by
  intro i j
  induction j with
  | zero =>
    intro hij _
    have he : i=0 := by omega
    rw [he]; exact Nat.le_refl _
  | succ j ih =>
    intro hij hj
    by_cases he : i=j+1
    · subst i; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (h j (by omega))

/-- In a nonempty complete physical return every even head is constant,
    and the only possibilities are zero and nine. No coefficient bounds,
    smaller temporal return, or four-row identification are required. -/
theorem cycle_even_head_constant (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hn : Q 0 ≠ []) :
    ((Q 0).headD 0=0 ∨ (Q 0).headD 0=9) ∧
    ∀ i, i<2*m → (Q (2*i)).headD 0=(Q 0).headD 0 := by
  let F : Nat → Nat := fun i => (Q ((2*i)%(4*m))).headD 0
  have hF (i : Nat) (hi : i<2*m) : F i≤F (i+1) ∧ (F i=F (i+1) → F i=0 ∨ F i=9) := by
    simpa only [F,Nat.mod_eq_of_lt (by omega : 2*i<4*m)] using two_edge_heads m Q h hn i hi
  have hc : F (2*m)=F 0 := by
    simp [F,show 2*(2*m)=4*m by omega]
  have heq (i : Nat) (hi : i≤2*m) : F i=F 0 := by
    have h0 := bounded_monotone F (2*m) (fun j hj => (hF j hj).1) 0 i (by omega) hi
    have h1 := bounded_monotone F (2*m) (fun j hj => (hF j hj).1) i (2*m) hi (by omega)
    omega
  constructor
  · have hz := (hF 0 (by omega)).2 ((heq 1 (by omega)).symm)
    simpa [F] using hz
  · intro i hi
    simpa only [F,Nat.zero_mul,Nat.mul_zero,Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 2*i<4*m)] using heq i (by omega)

#print axioms cycle_even_head_constant
end NeutralNineCap.TransparentHeadCycle
