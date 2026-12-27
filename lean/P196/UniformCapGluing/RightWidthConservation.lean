import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The complete original right-frame equality preserves each row length.
This routine transport discharges later width premises from a displayed
prefix at one actual phase. It assumes neither a fixed width nor any
independent source or target width. The original Right228 clock is retained.
-/
namespace N76RightWidthConservation
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem accepted_width_eq
    (f : CapFrame) (Q Z : List Nat) (hf : Shape f) (he : Accept f Q Z) :
    Z.length=Q.length := by
  have lowLength : (lowOperand f Q).length=Q.length+1 := by
    simp only [lowOperand,List.length_append,digits_length,
      selected_lo_length f Q hf]
  have highLength : (highOperand f Q).length=Q.length+1 := by
    simp only [highOperand,List.length_append,List.length_reverse,digits_length,
      selected_hi_length f Q hf,selected_end_length f Q hf]
    have total := hf.highSum
    omega
  have whole := congrArg List.length he.2.2.1
  rw [frameWindow_operands,List.length_zipWith,lowLength,highLength,
    Nat.min_self] at whole
  simp only [List.length_append] at whole
  have target := hf.targetSum
  omega

private theorem right_shape
    (f : CapFrame) (c d v : Nat) (hf : Shape f) (hc : c≤1) :
    Shape (rightFrame f c d v) := by
  refine ⟨hc,hf.highIn,hf.lowHead0,hf.lowHead1,?_,hf.highRight,?_,?_⟩
  · simp only [rightFrame,List.length_replicate]
  · simpa only [rightFrame,List.length_replicate] using hf.highSum
  · simpa only [rightFrame,List.length_replicate] using hf.targetSum

private theorem original_next_width
    (R : Nat → List Nat) (rotation t : Nat) (h : Right228 R rotation)
    (ht : t<227) :
    (R (t+1)).length=(R t).length := by
  have hc : sixCarry rotation t≤1 := by
    have hu := six_bound rotation t
    unfold sixCarry
    omega
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have he := h t (by omega)
  have lengthEq := accepted_width_eq _ _ _
    (right_shape _ _ _ _ hf hc) he
  have next : (t+1)%228=t+1 := Nat.mod_eq_of_lt (by omega)
  rw [next] at lengthEq
  simp only [List.length_append,List.length_cons,List.length_nil] at lengthEq
  omega

/-- All actual row lengths agree as a consequence of their complete edges. -/
theorem right228_width_eq
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (p q : Fin 228) :
    (R p).length=(R q).length := by
  have fromZero : ∀ t, t<228 → (R t).length=(R 0).length := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        have previous := ih (by omega)
        have next := original_next_width R rotation t h (by omega)
        exact next.trans previous
  exact (fromZero p p.isLt).trans (fromZero q q.isLt).symm

/-- A lower bound at one phase transports to every actual phase. -/
theorem right228_width_lower_of_phase
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (p : Fin 228) (n : Nat) (hp : n≤(R p).length) :
    ∀ q : Fin 228,n≤(R q).length := by
  intro q
  rw [←right228_width_eq R rotation h p q]
  exact hp

end N76RightWidthConservation

#print axioms N76RightWidthConservation.right228_width_eq
#print axioms N76RightWidthConservation.right228_width_lower_of_phase
