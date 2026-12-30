import P196.Boundaries.UniformCaps.UniformCapAccounting.LeftForced

/-! Canonical cap accounting needs no extra width premise: the complete
accepted synthetic windows already preserve it at every edge. This ports the
independently checked width argument without duplicating cap-charge laws. -/
namespace N76UniformCapAccounting
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge Agent2Exterior
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem accepted_shape_width (f : CapFrame) (Q Z : List Nat)
    (hf : Shape f) (h : Accept f Q Z) : Q.length=Z.length := by
  have hl : (lowOperand f Q).length=Q.length+1 := by
    simp only [lowOperand,List.length_append,digits_length,selected_lo_length f Q hf]
  have hr : (highOperand f Q).length=Q.length+1 := by
    simp only [highOperand,List.length_append,List.length_reverse,digits_length,
      selected_hi_length f Q hf,selected_end_length f Q hf]
    have hh := hf.highSum
    omega
  have hw := congrArg List.length h.2.2.1
  rw [frameWindow_operands,List.length_zipWith,hl,hr,Nat.min_self] at hw
  simp only [List.length_append] at hw
  have ht := hf.targetSum
  omega

private theorem right_frame_shape (f : CapFrame) (c d v : Nat)
    (hf : Shape f) (hc : c≤1) : Shape (rightFrame f c d v) := by
  refine ⟨hc,hf.highIn,hf.lowHead0,hf.lowHead1,?_,hf.highRight,?_,?_⟩
  · rfl
  · simpa only [rightFrame,List.length_replicate] using hf.highSum
  · simpa only [rightFrame,List.length_replicate] using hf.targetSum

private theorem left_frame_shape (f : CapFrame) (c d v : Nat)
    (hf : Shape f) (hc : c≤1) : Shape (leftFrame f c d v) := by
  refine ⟨hf.lowIn,hc,by rfl,by rfl,hf.highLeft,?_,?_,?_⟩
  · rfl
  · simpa only [leftFrame,List.length_replicate] using hf.highSum
  · simpa only [leftFrame,List.length_replicate] using hf.targetSum

theorem right_cap_step_width (t r : Nat) (Q Z : List Nat)
    (h : rightCapStep t r Q Z) : Q.length=Z.length := by
  have hc : uniformCarry t r≤1 := by
    unfold uniformCarry
    split <;> omega
  have hf := right_frame_shape (tableFrame (t%76)) (uniformCarry t r)
    (uniformDigit t r) (uniformValue (t+1) r)
    (table_shape (t%76) (Nat.mod_lt _ (by decide))) hc
  have hw := accepted_shape_width _ _ _ hf h
  simp only [List.length_append,List.length_cons,List.length_nil] at hw
  exact Nat.add_left_cancel hw

theorem left_cap_step_width (t r : Nat) (Q Z : List Nat)
    (h : leftCapStep t r Q Z) : Q.length=Z.length := by
  have hc : uniformCarry t r≤1 := by
    unfold uniformCarry
    split <;> omega
  have hf := left_frame_shape (tableFrame (t%76)) (uniformCarry t r)
    (uniformDigit t r) (uniformValue (t+1) r)
    (table_shape (t%76) (Nat.mod_lt _ (by decide))) hc
  have hw := accepted_shape_width _ _ _ hf h
  simp only [List.length_append,List.length_cons,List.length_nil] at hw
  exact Nat.add_right_cancel hw

theorem returning_right_constant_width (r : Nat) (Q : Nat → List Nat)
    (h : ReturningRightCap r Q) : ConstantCapWidth Q := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : t<228 := by omega
    have hw := right_cap_step_width t r _ _ (h t hn)
    rw [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt ht] at hw
    exact hw.symm.trans (ih hn)

theorem returning_left_constant_width (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) : ConstantCapWidth Q := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : t<228 := by omega
    have hw := left_cap_step_width t r _ _ (h t hn)
    rw [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt ht] at hw
    exact hw.symm.trans (ih hn)

/-- The canonical all-phase law follows from an actual returned cap alone. -/
theorem returning_right_all_phase_charge_automatic (r : Nat) (Q : Nat → List Nat)
    (h : ReturningRightCap r Q) (t : Fin 228) :
    alternatingSum (Q t)%11=rightPhaseResidue (Q 0).length r t :=
  returning_right_all_phase_charge r Q (returning_right_constant_width r Q h) h t

theorem returning_left_all_phase_charge_automatic (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (t : Fin 228) :
    alternatingSum (Q t)%11=leftPhaseResidue (Q 0).length r t :=
  returning_left_all_phase_charge r Q (returning_left_constant_width r Q h) h t

/-- A successful actual finite checker supplies the width relation too. -/
theorem checked_right_all_phase_charge_automatic (r : Nat) (rows : List (List Nat))
    (h : rightRowsB r rows=true) (t : Fin 228) :
    alternatingSum (rowFn rows t)%11=rightPhaseResidue (rowFn rows 0).length r t :=
  returning_right_all_phase_charge_automatic r (rowFn rows)
    (returning_right_of_checked r rows h) t

theorem checked_left_all_phase_charge_automatic (r : Nat) (rows : List (List Nat))
    (h : leftRowsB r rows=true) (t : Fin 228) :
    alternatingSum (rowFn rows t)%11=leftPhaseResidue (rowFn rows 0).length r t :=
  returning_left_all_phase_charge_automatic r (rowFn rows)
    (returning_left_of_checked r rows h) t

#print axioms returning_right_constant_width
#print axioms returning_left_constant_width
#print axioms returning_right_all_phase_charge_automatic
#print axioms returning_left_all_phase_charge_automatic
#print axioms checked_right_all_phase_charge_automatic
#print axioms checked_left_all_phase_charge_automatic
end N76UniformCapAccounting
