import P196.Boundaries.UniformCaps.UniformCapGluing.Right114

/-! Deterministic propagation of the new physical half-period symmetry.
This supports disjoint construction domains; it supplies no cap witness. -/
namespace N76UniformCapGluing
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem cancel_prefix (A B C : List Nat) (h : A++B=A++C) : B=C := by
  induction A with
  | nil => simpa using h
  | cons a A ih =>
    apply ih
    exact (List.cons.inj h).2

private theorem cancel_suffix (A B C : List Nat) (h : B++A=C++A) : B=C := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append] at hr
  have he := cancel_prefix A.reverse B.reverse C.reverse hr
  have hh := congrArg List.reverse he
  simpa only [List.reverse_reverse] using hh

private theorem accepted_target_unique (f : CapFrame) (Q A B : List Nat)
    (ha : Accept f Q A) (hb : Accept f Q B) : A=B := by
  have he := ha.2.2.1.symm.trans hb.2.2.1
  exact cancel_suffix f.targetRight A B
    (cancel_prefix f.targetLeft (A++f.targetRight) (B++f.targetRight)
      (by simpa only [List.append_assoc] using he))

/-- Exactly the existing right field of Caps228, without requiring a left cap. -/
abbrev Right228 (R : Nat → List Nat) (rotation : Nat) : Prop :=
  ∀ t, t<228 →
    Accept (rightFrame (tableFrame (t%76)) (sixCarry rotation t)
      (sixDigit rotation t) (sixValue rotation ((t+1)%228)))
      ([sixValue rotation t,sixValue rotation t]++R t)
      ([sixValue rotation ((t+1)%228),sixValue rotation ((t+1)%228)]++
        R ((t+1)%228))

private theorem value_add114 (r t : Nat) :
    sixValue r (t+114)=sixValue r t := by
  unfold sixValue
  have he : (t+114+r)%6=(t+r)%6 := by omega
  rw [he]

private theorem frame_add114 (t c d v : Nat) :
    rightFrame (tableFrame ((t+114)%76)) c d v =
      rightFrame (tableFrame (t%76)) c d v := by
  rw [rightFrame_reduce38,rightFrame_reduce38]
  have he : (t+114)%38=t%38 := by omega
  rw [he]

/-- Equal roots force equal paired rows because each full accepted window
has one target. No independently chosen carries enter the argument. -/
theorem right228_halves_of_root_eq (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (h0 : R 0=R 114) :
    ∀ t, t<114 → R t=R (t+114) := by
  intro t
  induction t with
  | zero => intro _; simpa using h0
  | succ t ih =>
    intro ht
    have ht0 : t<114 := by omega
    have hleft := h t (by omega)
    have hright := h (t+114) (by omega)
    have hmod1 : (t+1)%228=t+1 := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (t+114+1)%228=t+114+1 := Nat.mod_eq_of_lt (by omega)
    have hnext : t+114+1=(t+1)+114 := by omega
    simp only [hmod1] at hleft
    simp only [hmod2,hnext,value_add114,sixCarry,sixDigit,frame_add114] at hright
    simp only [sixCarry,sixDigit] at hleft
    rw [←ih ht0] at hright
    have he := accepted_target_unique _ _ _ _ hleft hright
    exact cancel_prefix _ _ _ he

/-- Exact equality of the two halves is detected by their initial rows. -/
theorem right228_halves_iff_root_eq (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) :
    (∀ t, t<114 → R t=R (t+114)) ↔ R 0=R 114 := by
  constructor
  · intro he
    simpa using he 0 (by decide)
  · exact right228_halves_of_root_eq R rotation h

/-- The shorter return follows from middle-root equality once the complete
original right edges are available. -/
theorem right114_of_middle_eq (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (h0 : R 0=R 114) : Right114 R rotation := by
  intro t ht
  have he := h t (by omega)
  have hn : (t+1)%228=t+1 := Nat.mod_eq_of_lt (by omega)
  rw [hn] at he
  by_cases hh : t+1<114
  · simpa only [Nat.mod_eq_of_lt hh] using he
  · have htlast : t=113 := by omega
    subst t
    have hv : sixValue rotation 114=sixValue rotation 0 := by
      simpa using value_add114 rotation 0
    simpa only [show 113+1=114 from rfl,show 114%114=0 from rfl,hv,←h0] using he

/-- A disjoint covering of the full original right-cap domain: an actual
114 return with equal halves, or unequal initial rows in the two halves. -/
theorem right228_period_split (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) :
    (Right114 R rotation ∧ ∀ t, t<114 → R t=R (t+114)) ∨ R 0≠R 114 := by
  by_cases he : R 0=R 114
  · exact Or.inl ⟨right114_of_middle_eq R rotation h he,
      right228_halves_of_root_eq R rotation h he⟩
  · exact Or.inr he

#print axioms right228_halves_of_root_eq
#print axioms right228_halves_iff_root_eq
#print axioms right114_of_middle_eq
#print axioms right228_period_split
end N76UniformCapGluing
