import P196.N76LiteralBridge.FlatValuation

/-! Construct the integer rows from the same two normalizations on every
accepted seam. Width is unrestricted, including the empty source. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def Low (f : LiteralFrame) (Q : List Nat) := trace Q f.lowIn
def High (f : LiteralFrame) (Q : List Nat) := trace Q.reverse f.highIn

/-- The integer witnesses are given explicitly in normalization order. -/
structure Realized (f : LiteralFrame) (Q Z L H : List Nat) : Prop where
  boundedQ : bounded Q
  sourceL : L.headD 0 = f.lowIn
  sourceH : H.headD 0 = f.highIn
  rowsL : CarryRows Q L
  rowsH : CarryRows Q.reverse H
  bitsL : ∀ c ∈ L, c ≤ 1
  bitsH : ∀ c ∈ H, c ≤ 1
  gateH : GateRows f.prefix0 f.prefix1 (H.getLastD 0)
  gateL : GateRows f.suffix0 f.suffix1 (L.getLastD 0)
  windowEq : linearWindow f Q L H = castWord (f.targetLeft ++ Z ++ f.targetRight)

private theorem trace_cons (Q : List Nat) (c : Nat) :
    trace Q c = c :: (trace Q c).tail := by cases Q <;> rfl

private theorem trace_rows (Q : List Nat) (c : Nat) : CarryRows Q (trace Q c) := by
  induction Q generalizing c with
  | nil => exact True.intro
  | cons a Q ih =>
    have h := ih ((a+c)/10)
    rw [trace, trace_cons Q]
    rw [trace_cons Q] at h
    exact ⟨by omega, by omega, h⟩

private theorem trace_residuals (Q : List Nat) (c : Nat) :
    residuals Q (trace Q c) = castWord (digits Q c) := by
  have h := trace_rows Q c
  rw [trace_cons] at h ⊢
  exact (carry_rows_sound _ _ _ h).2

private theorem trace_bits (Q : List Nat) (c : Nat) (hb : bounded Q) (hc : c ≤ 1) :
    ∀ a ∈ trace Q c, a ≤ 1 := by
  induction Q generalizing c with
  | nil => simpa [trace] using hc
  | cons a Q ih =>
    have ha := hb a (by simp)
    have hQ : bounded Q := fun b h => hb b (by simp [h])
    rw [trace]
    exact List.forall_mem_cons.mpr ⟨hc, ih _ hQ (by omega)⟩

private theorem select (A B : List Nat) (c : Nat) (hc : c ≤ 1)
    (hl : A.length = B.length) :
    linearPadding A B c = castWord (if c = 0 then A else B) := by
  unfold linearPadding castWord
  apply List.ext_getElem
  · simp only [linearPadding, List.length_zipWith, castWord, List.length_map]
    split <;> omega
  · intro i hi hj
    rw [List.getElem_zipWith, List.getElem_map]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp <;> omega

private theorem gate (a b : Bool) (c : Nat) (hc : c ≤ 1)
    (h : (if c = 0 then a else b) = true) : GateRows a b c := by
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp_all [GateRows]

theorem frame_parameters (t : Nat) (ht : t < 76) :
    PaddingShape (tableFrame t) ∧ (tableFrame t).lowIn ≤ 1 ∧
      (tableFrame t).highIn ≤ 1 := by
  have h : ∀ i : Fin 76, PaddingShape (tableFrame i.val) ∧
      (tableFrame i.val).lowIn ≤ 1 ∧ (tableFrame i.val).highIn ≤ 1 := by
    unfold PaddingShape
    decide
  exact h ⟨t, ht⟩

theorem accept_realized (f : LiteralFrame) (Q Z : List Nat)
    (hp : PaddingShape f) (hl : f.lowIn ≤ 1) (hh : f.highIn ≤ 1)
    (h : Accept f Q Z) : Realized f Q Z (Low f Q) (High f Q) := by
  obtain ⟨hb, hpf, hw, hsf⟩ := h
  have hbr : bounded Q.reverse := fun a ha => hb a (List.mem_reverse.mp ha)
  have hL := exit_bound Q _ hl hb
  have hH := exit_bound Q.reverse _ hh hbr
  have el : (Low f Q).getLastD 0 = exitCarry Q f.lowIn := traceExit_eq _ _
  have eh : (High f Q).getLastD 0 = exitCarry Q.reverse f.highIn := traceExit_eq _ _
  refine ⟨hb, trace_head _ _, trace_head _ _, trace_rows _ _, trace_rows _ _,
    trace_bits _ _ hb hl, trace_bits _ _ hbr hh, ?_, ?_, ?_⟩
  · rw [eh]
    exact gate _ _ _ hH hpf
  · rw [el]
    exact gate _ _ _ hL hsf
  · unfold linearWindow
    rw [el, eh, Low, High, trace_residuals, trace_residuals,
      select _ _ _ hL hp.1, select _ _ _ hH hp.2.1, select _ _ _ hL hp.2.2, ← hw]
    simp only [frameWindow, window, castWord, List.map_zipWith, Int.natCast_add,
      List.map_append, List.map_reverse, ← List.zipWith_map]

theorem original_integer_rows_iff (Q : Nat → List Nat) :
    First228 Q ↔ IntegerRows228 Q := by
  refine ⟨?_, integer_rows228_original Q⟩
  intro h t ht
  obtain ⟨p, l, r⟩ := frame_parameters (t % 76) (Nat.mod_lt _ (by decide))
  have d := accept_realized _ _ _ p l r ((literal_first228_iff_original Q).mpr h t ht)
  exact ⟨d.boundedQ, Low (tableFrame (t % 76)) (Q (t % 228)),
    High (tableFrame (t % 76)) (Q (t % 228)), d.sourceL, d.sourceH, d.rowsL, d.rowsH,
    d.bitsL, d.bitsH, d.gateH, d.gateL, d.windowEq⟩

#print axioms frame_parameters
#print axioms accept_realized
#print axioms original_integer_rows_iff
end N76LiteralBridge.FlatComplete
