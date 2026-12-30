import P196.Boundaries.UniformCaps.UniformCapGluing.SixChecker

/-! The physical right frame has period 38 after its left port is replaced
by the uniform collar.  Consequently the specified six-cycle admits an exact
114-step right-cap construction target.  Repeating a successful right cap
twice supplies its original 228-step obligation.  No left-frame periodicity,
cap-existence claim, or completeness of the shorter-period subclass is used. -/
namespace N76UniformCapGluing
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem rightFrame_reapply (f : CapFrame) (c d v : Nat) :
    rightFrame (rightFrame f 0 0 0) c d v = rightFrame f c d v := by
  simp only [rightFrame, List.length_replicate]

private theorem rightFrame38_data : ∀ i : Fin 76,
    rightFrame (tableFrame i.val) 0 0 0 =
      rightFrame (tableFrame (i.val%38)) 0 0 0 := by
  decide +kernel

/-- Every retained physical field and both actual exit-selected branches
repeat at 38.  Arbitrary collar data preserve the identity. -/
theorem rightFrame_reduce38 (t c d v : Nat) :
    rightFrame (tableFrame (t%76)) c d v =
      rightFrame (tableFrame (t%38)) c d v := by
  have he := congrArg (fun f => rightFrame f c d v)
    (rightFrame38_data ⟨t%76,Nat.mod_lt _ (by decide)⟩)
  have hm : t%76%38=t%38 := by omega
  simpa only [rightFrame_reapply, hm] using he

/-- Exact period of the right-hand physical frame; the left frame is not
asserted to have this period. -/
theorem rightFrame_period38 (t c d v : Nat) :
    rightFrame (tableFrame ((t+38)%76)) c d v =
      rightFrame (tableFrame (t%76)) c d v := by
  rw [rightFrame_reduce38, rightFrame_reduce38]
  have hm : (t+38)%38=t%38 := by omega
  rw [hm]

/-- Reducing time modulo 114 retains every physical right-frame field. -/
theorem rightFrame_mod114 (t c d v : Nat) :
    rightFrame (tableFrame ((t%114)%76)) c d v =
      rightFrame (tableFrame (t%76)) c d v := by
  rw [rightFrame_reduce38, rightFrame_reduce38]
  have hm : t%114%38=t%38 := by omega
  rw [hm]

theorem sixValue_mod114 (rotation t : Nat) :
    sixValue rotation (t%114) = sixValue rotation t := by
  unfold sixValue
  have hm : (t%114+rotation)%6=(t+rotation)%6 := by omega
  rw [hm]

private theorem sixCarry_mod114 (rotation t : Nat) :
    sixCarry rotation (t%114) = sixCarry rotation t := by
  simp only [sixCarry, sixValue_mod114]

private theorem sixDigit_mod114 (rotation t : Nat) :
    sixDigit rotation (t%114) = sixDigit rotation t := by
  simp only [sixDigit, sixValue_mod114, sixCarry_mod114]

private theorem next_mod114 (t : Nat) :
    ((t%114)+1)%114 = ((t+1)%228)%114 := by omega

private theorem six_next114_eq228 (rotation t : Nat) :
    sixValue rotation (((t%114)+1)%114) =
      sixValue rotation ((t+1)%228) := by
  rw [next_mod114, sixValue_mod114]

/-- The actual 114 right edges, including 113 to 0, with the same original
normalizers, pads, and guards as the canonical cap interface. -/
def Right114 (R : Nat → List Nat) (rotation : Nat) : Prop :=
  ∀ t, t < 114 →
    Accept (rightFrame (tableFrame (t%76)) (sixCarry rotation t)
      (sixDigit rotation t) (sixValue rotation ((t+1)%114)))
      ([sixValue rotation t,sixValue rotation t]++R t)
      ([sixValue rotation ((t+1)%114),sixValue rotation ((t+1)%114)]++
        R ((t+1)%114))

/-- A literal 114-step right return repeats to satisfy every original
228-step right-cap obligation, including 227 to 0. -/
theorem right114_lift (R : Nat → List Nat) (rotation : Nat)
    (h : Right114 R rotation) (t : Nat) (ht : t < 228) :
    Accept (rightFrame (tableFrame (t%76)) (sixCarry rotation t)
      (sixDigit rotation t) (sixValue rotation ((t+1)%228)))
      ([sixValue rotation t,sixValue rotation t]++R (t%114))
      ([sixValue rotation ((t+1)%228),sixValue rotation ((t+1)%228)]++
        R (((t+1)%228)%114)) := by
  have he := h (t%114) (Nat.mod_lt _ (by decide))
  simpa only [sixCarry_mod114, sixDigit_mod114, sixValue_mod114,
    six_next114_eq228, next_mod114, rightFrame_mod114] using he

/-- Reuses the canonical combined cap interface.  The left side still
requires all 228 of its actual checks. -/
theorem caps228_of_right114 (P R : Nat → List Nat) (rotation : Nat)
    (hr : Right114 R rotation)
    (hl : ∀ t, t < 228 →
      Accept (leftFrame (tableFrame (t%76)) (sixCarry rotation t)
        (sixDigit rotation t) (sixValue rotation ((t+1)%228)))
        (P t++[sixValue rotation t,sixValue rotation t])
        (P ((t+1)%228)++
          [sixValue rotation ((t+1)%228),sixValue rotation ((t+1)%228)])) :
    Caps228 P (fun t => R (t%114))
      (sixValue rotation) (sixCarry rotation) (sixDigit rotation) := by
  refine ⟨?_,?_,?_,?_,hl,?_⟩
  · intro t _; exact six_bound rotation t
  · intro t _ b hb; exact six_reset rotation t b hb
  · intro t _; rfl
  · intro t _; exact six_next228 rotation t
  · intro t ht; exact right114_lift R rotation hr t ht

def rightRow114B (rotation : Nat) (rows : List (List Nat)) (t : Nat) : Bool :=
  let v := sixValue rotation ((t+1)%114)
  acceptB (rightFrame (tableFrame (t%76)) (sixCarry rotation t) (sixDigit rotation t) v)
    ([sixValue rotation t,sixValue rotation t] ++ rowFn rows t)
    ([v,v] ++ rowFn rows ((t+1)%114))

def rightRows114B (rotation : Nat) (rows : List (List Nat)) : Bool :=
  decide (rows.length = 114) && (List.range 114).all (rightRow114B rotation rows)

/-- The finite Boolean checker retains all literal edge obligations and
the actual closing edge.  The hypothesis is not claimed to be inhabited. -/
theorem rightRows114B_sound (rotation : Nat) (rows : List (List Nat))
    (h : rightRows114B rotation rows = true) : Right114 (rowFn rows) rotation := by
  have hall : ∀ t ∈ List.range 114, rightRow114B rotation rows t = true := by
    simpa only [rightRows114B, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] using (show
        rows.length = 114 ∧ ∀ t ∈ List.range 114,
          rightRow114B rotation rows t = true from by
        simpa only [rightRows114B, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] using h).2
  intro t ht
  exact (acceptB_iff _ _ _).mp (hall t (List.mem_range.mpr ht))

#print axioms rightFrame_reduce38
#print axioms rightFrame_period38
#print axioms rightFrame_mod114
#print axioms sixValue_mod114
#print axioms right114_lift
#print axioms caps228_of_right114
#print axioms rightRows114B_sound
end N76UniformCapGluing
