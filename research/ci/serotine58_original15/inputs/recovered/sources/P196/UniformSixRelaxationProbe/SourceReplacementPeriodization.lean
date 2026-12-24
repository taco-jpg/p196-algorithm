import P196.UniformSixRelaxationProbe.PeriodicSegment

/-!
Conditional period-twelve closure by replacing one odd-block source.

The explicit source-replacement premise is a separate mathematical obligation.
Given that premise for the selected observed phase, seven original two-edge
blocks suffice: replace only the state at time s by the original state at s+12,
retain the states at s+1 through s+12, and repeat the resulting closed segment.
This source does not prove the original physical source-replacement rule.

SOURCE ONLY: no compilation, official replay, or axiom output is claimed.
-/

namespace UniformSixRelaxationProbe.SourceReplacementPeriodization

set_option autoImplicit false
set_option Elab.async false

universe u
variable {α : Type u}

/-- A complete two-edge block at one observed phase. -/
structure TwoEdgeBlock
    (P : Nat → α → Prop) (R : Nat → α → α → Prop)
    (G : Nat → α → α → α → Prop)
    (q : Nat) (x0 x1 x2 : α) : Prop where
  source_valid : P q x0
  middle_valid : P ((q + 1) % 12) x1
  target_valid : P ((q + 2) % 12) x2
  first_edge : R q x0 x1
  second_edge : R ((q + 1) % 12) x1 x2
  odd_guard : G q x0 x1 x2

/-- Only the selected phase is required. Both supplied blocks retain their
complete three states, two edges, and guard; the conclusion changes just x0. -/
def SourceReplacementAt
    (P : Nat → α → Prop) (R : Nat → α → α → Prop)
    (G : Nat → α → α → α → Prop) (q : Nat) : Prop :=
  ∀ x0 x1 x2 y0 y1 y2,
    TwoEdgeBlock P R G q x0 x1 x2 →
    TwoEdgeBlock P R G q y0 y1 y2 →
    TwoEdgeBlock P R G q y0 x1 x2

/-- Package an original absolute-time block without changing its observed phase. -/
theorem block_of_absolute
    (f : Nat → α) (P : Nat → α → Prop)
    (R : Nat → α → α → Prop) (G : Nat → α → α → α → Prop)
    (t : Nat)
    (hp0 : P (t % 12) (f t))
    (hp1 : P ((t + 1) % 12) (f (t + 1)))
    (hp2 : P ((t + 2) % 12) (f (t + 2)))
    (hr0 : R (t % 12) (f t) (f (t + 1)))
    (hr1 : R ((t + 1) % 12) (f (t + 1)) (f (t + 2)))
    (hg : G (t % 12) (f t) (f (t + 1)) (f (t + 2))) :
    TwoEdgeBlock P R G (t % 12) (f t) (f (t + 1)) (f (t + 2)) := by
  refine ⟨hp0, ?_, ?_, hr0, ?_, hg⟩
  · simpa only [Nat.mod_add_mod] using hp1
  · simpa only [Nat.mod_add_mod] using hp2
  · simpa only [Nat.mod_add_mod] using hr1

/-- Under an explicit same-phase source-replacement rule, fourteen original
edges beginning at an odd absolute time supply an exact period-twelve lift. -/
theorem source_replacement_periodization
    (f : Nat → α) (P : Nat → α → Prop)
    (R : Nat → α → α → Prop) (G : Nat → α → α → α → Prop)
    (s : Nat) (hs : s % 2 = 1)
    (hreplace : SourceReplacementAt P R G (s % 12))
    (hstates : ∀ t, s ≤ t → t ≤ s + 14 → P (t % 12) (f t))
    (hedges : ∀ t, s ≤ t → t < s + 14 →
      R (t % 12) (f t) (f (t + 1)))
    (hguards : ∀ t, s ≤ t → t + 2 ≤ s + 14 → t % 2 = 1 →
      G (t % 12) (f t) (f (t + 1)) (f (t + 2))) :
    ∃ g : Nat → α,
      (∀ t, g (t + 12) = g t) ∧
      (∀ t, P ((s + t) % 12) (g t)) ∧
      (∀ t, R ((s + t) % 12) (g t) (g (t + 1))) ∧
      (∀ t, (s + t) % 2 = 1 →
        G ((s + t) % 12) (g t) (g (t + 1)) (g (t + 2))) := by
  have hblock (t : Nat) (hlo : s ≤ t) (hhi : t + 2 ≤ s + 14)
      (hodd : t % 2 = 1) :
      TwoEdgeBlock P R G (t % 12) (f t) (f (t + 1)) (f (t + 2)) := by
    apply block_of_absolute f P R G t
    · exact hstates t hlo (by omega)
    · exact hstates (t + 1) (by omega) (by omega)
    · exact hstates (t + 2) (by omega) hhi
    · exact hedges t hlo (by omega)
    · exact hedges (t + 1) (by omega) (by omega)
    · exact hguards t hlo hhi hodd
  have hblock0 := hblock s (by omega) (by omega) hs
  have hblock12 : TwoEdgeBlock P R G (s % 12)
      (f (s + 12)) (f (s + 13)) (f (s + 14)) := by
    have hb := hblock (s + 12) (by omega) (by omega) (by omega)
    simpa only [Nat.add_mod_right, Nat.add_assoc] using hb
  have replaced : TwoEdgeBlock P R G (s % 12)
      (f (s + 12)) (f (s + 1)) (f (s + 2)) :=
    hreplace (f s) (f (s + 1)) (f (s + 2))
      (f (s + 12)) (f (s + 13)) (f (s + 14)) hblock0 hblock12
  let patched : Nat → α := fun t => if t = s then f (s + 12) else f t
  have hpatch0 : patched s = f (s + 12) := by simp [patched]
  have hpatch_ne (t : Nat) (ht : t ≠ s) : patched t = f t := by
    simp only [patched, if_neg ht]
  have hpatch1 : patched (s + 1) = f (s + 1) :=
    hpatch_ne (s + 1) (by omega)
  have hpatch2 : patched (s + 2) = f (s + 2) :=
    hpatch_ne (s + 2) (by omega)
  have hend : patched (s + 12) = patched s := by
    rw [hpatch_ne (s + 12) (by omega), hpatch0]
  have hP : ∀ r, r < 12 →
      P ((s + r) % 12) (patched (s + r)) := by
    intro r hr
    by_cases hz : r = 0
    · subst r
      simpa only [Nat.add_zero, hpatch0] using replaced.source_valid
    · rw [hpatch_ne (s + r) (by omega)]
      exact hstates (s + r) (by omega) (by omega)
  have hR : ∀ r, r < 12 →
      R ((s + r) % 12) (patched (s + r)) (patched (s + r + 1)) := by
    intro r hr
    by_cases hz : r = 0
    · subst r
      simpa only [Nat.add_zero, hpatch0, hpatch1] using replaced.first_edge
    · rw [hpatch_ne (s + r) (by omega), hpatch_ne (s + r + 1) (by omega)]
      exact hedges (s + r) (by omega) (by omega)
  have hG : ∀ r, r + 2 ≤ 12 → (s + r) % 2 = 1 →
      G ((s + r) % 12) (patched (s + r))
        (patched (s + r + 1)) (patched (s + r + 2)) := by
    intro r hr hodd
    by_cases hz : r = 0
    · subst r
      simpa only [Nat.add_zero, hpatch0, hpatch1, hpatch2] using replaced.odd_guard
    · rw [hpatch_ne (s + r) (by omega), hpatch_ne (s + r + 1) (by omega),
        hpatch_ne (s + r + 2) (by omega)]
      exact hguards (s + r) (by omega) (by omega) hodd
  exact PeriodicSegment.periodic_extension patched P R G s 12 12
    (by decide) (by decide) hs (by decide) hend hP hR hG

#print axioms block_of_absolute
#print axioms source_replacement_periodization

end UniformSixRelaxationProbe.SourceReplacementPeriodization
