import P196.Direct196Nongrowth.OriginalOverflowNineRuns
import P196.Direct196Nongrowth.OriginalSourceGrammar

/-!
# Complete original-source 1110 grammar

INACTIVE SOURCE DRAFT: compilation and kernel replay are pending.

Every scalar emission and maximal interval belongs to the same original
complete word. The definition contains no carry, successor operation, or
independently chosen intermediate word. The two physical output edges,
their neighboring positions, and both boundaries of every internal nine-run
are retained. The growing first successor has physical width L+1; the next
emission has width L+2. Every scalar is bound by original reset cuts. The
imported interval adapter retains every interior position and both maximality
guards.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Two-step emission from original coefficients: an overflowing addition
followed by the nine-high overflowing addition. The header in the complete
grammar supplies the exact conditions for this relation's actual semantics. -/
def Original1110Emission (r : Nat → Nat) (L i v : Nat) : Prop :=
  ((i = 0 ∨ i = L + 1) ∧ v = 10) ∨
  ((i = 1 ∨ i = L) ∧
    ∃ h, OriginalOverflowEmission r L 1 h ∧ v = h - 10) ∨
  (1 < i ∧ i < L ∧
    ((∃ x y,
        OriginalOverflowEmission r L (i - 1) x ∧
        OriginalOverflowEmission r L i y ∧
        x ≠ 9 ∧ y ≠ 9 ∧ v = base x + base y) ∨
      ∃ a b x y,
        OriginalOverflowNineRun r L a b ∧
        1 < a ∧ b < L ∧
        OriginalOverflowEmission r L (a - 1) x ∧
        OriginalOverflowEmission r L b y ∧
        ((i = a ∧ v =
            (9 + kap x) % 10 + (x + kap y) % 10) ∨
         (a < i ∧ i < b ∧ v = 18 - 9 * (kap x + kap y)) ∨
         (i = b ∧ v =
            (9 + kap y) % 10 + (y + kap x) % 10))))

/-- Exact constructor transport to the accepted nine-high relation.
All positions used by scalar witnesses are physical. No new emission
arithmetic, carry recurrence, or run propagation is proved here. -/
private theorem original1110_emission_transport
    (r : Nat → Nat) (L i v : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L + 1) (hover : carry r L = 1) :
    Original1110Emission r L i v ↔
      OriginalNineHighEmission (nextColumns r L) (L + 1) i v := by
  unfold Original1110Emission OriginalNineHighEmission
  simp only [Nat.add_sub_cancel]
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · obtain ⟨hpos, z, hemit, hv⟩ := h
      have heq := (original_overflow_emission_iff r L 1 z
        ha hover (by omega)).mp hemit
      refine Or.inr (Or.inl ⟨hpos, ?_⟩)
      simpa only [heq] using hv
    · obtain ⟨hlo, hhi, hcase⟩ := h
      refine Or.inr (Or.inr ⟨hlo, hhi, ?_⟩)
      rcases hcase with ⟨x, y, hx, hy, hxn, hyn, hv⟩ |
        ⟨a, b, x, y, hr, hal, hbr, hx, hy, hvalues⟩
      · have hxEq := (original_overflow_emission_iff r L (i - 1) x
          ha hover hx.1).mp hx
        have hyEq := (original_overflow_emission_iff r L i y
          ha hover hy.1).mp hy
        refine Or.inl ⟨?_, ?_, ?_⟩
        · rw [hxEq]
          exact hxn
        · rw [hyEq]
          exact hyn
        · simpa only [hxEq, hyEq] using hv
      · have hr' := (original_overflow_nine_run_iff r L a b
          ha hover).mp hr
        have hxEq := (original_overflow_emission_iff r L (a - 1) x
          ha hover hx.1).mp hx
        have hyEq := (original_overflow_emission_iff r L b y
          ha hover hy.1).mp hy
        refine Or.inr ⟨a, b, hr', hal, hbr, ?_⟩
        simpa only [hxEq, hyEq] using hvalues
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · obtain ⟨hpos, hv⟩ := h
      refine Or.inr (Or.inl ⟨hpos, nextColumns r L 1, ?_, hv⟩)
      exact (original_overflow_emission_iff r L 1
        (nextColumns r L 1) ha hover (by omega)).mpr rfl
    · obtain ⟨hlo, hhi, hcase⟩ := h
      refine Or.inr (Or.inr ⟨hlo, hhi, ?_⟩)
      rcases hcase with ⟨hprev, hcur, hv⟩ |
        ⟨a, b, hr, hal, hbr, hvalues⟩
      · refine Or.inl ⟨nextColumns r L (i - 1), nextColumns r L i,
          ?_, ?_, hprev, hcur, hv⟩
        · exact (original_overflow_emission_iff r L (i - 1)
            (nextColumns r L (i - 1)) ha hover (by omega)).mpr rfl
        · exact (original_overflow_emission_iff r L i
            (nextColumns r L i) ha hover (by omega)).mpr rfl
      · have hab := hr.1
        refine Or.inr ⟨a, b, nextColumns r L (a - 1), nextColumns r L b,
          (original_overflow_nine_run_iff r L a b ha hover).mpr hr,
          hal, hbr, ?_, ?_, hvalues⟩
        · exact (original_overflow_emission_iff r L (a - 1)
            (nextColumns r L (a - 1)) ha hover (by omega)).mpr rfl
        · exact (original_overflow_emission_iff r L b
            (nextColumns r L b) ha hover (by omega)).mpr rfl

/-- Complete original-coefficient 1110 language. The terminal reset fixes
the first overflow; the two original emissions fix the actual nine-high
prefix. All following tests refer to the same complete two-step emission. -/
def Original1110Grammar (r : Nat → Nat) (L : Nat) : Prop :=
  2 ≤ L + 1 ∧ OriginalResetCut r L 1 ∧
  OriginalOverflowEmission r L 0 9 ∧
  (∃ h, 10 ≤ h ∧ OriginalOverflowEmission r L 1 h) ∧
  (∀ i a b, 0 < i → i ≤ L + 1 →
    Original1110Emission r L (i - 1) a →
    Original1110Emission r L i b →
    a ≠ 9 → b ≠ 9 → base a + base b ≤ 9) ∧
  (∀ i a b, 0 < i → i + 1 ≤ L + 1 →
    Original1110Emission r L (i - 1) a →
    Original1110Emission r L i 9 →
    Original1110Emission r L (i + 1) b →
    (a = 0 ∧ b = 0) ∨ (9 ≤ a ∧ 9 ≤ b))

/-- Exact complete source-language pullback. The converse derives the
actual first overflow before invoking any growing emission formula.
Neither an intermediate word nor its physical inlet is independently chosen. -/
theorem overflow_then_original110_iff_original1110
    (r : Nat → Nat) (L : Nat) (ha : Admissible L r) :
    (carry r L = 1 ∧ Original110Grammar (nextColumns r L) (L + 1)) ↔
      Original1110Grammar r L := by
  constructor
  · rintro ⟨hover, hsource⟩
    obtain ⟨hL, hhead, hone, hadj, hnine⟩ := hsource
    refine ⟨hL,
      (original_reset_cut_iff r L L 1 ha (Nat.le_refl L)).mpr hover,
      (original_overflow_emission_iff r L 0 9 ha hover (Nat.zero_le L)).mpr hhead,
      ⟨nextColumns r L 1, hone, ?_⟩, ?_, ?_⟩
    · exact (original_overflow_emission_iff r L 1
        (nextColumns r L 1) ha hover (by omega)).mpr rfl
    · intro i a b hi0 hiL hleft hright hane hbne
      exact hadj i a b hi0 hiL
        ((original1110_emission_transport r L (i - 1) a ha hL hover).mp hleft)
        ((original1110_emission_transport r L i b ha hL hover).mp hright)
        hane hbne
    · intro i a b hi0 hiL hleft hmiddle hright
      exact hnine i a b hi0 hiL
        ((original1110_emission_transport r L (i - 1) a ha hL hover).mp hleft)
        ((original1110_emission_transport r L i 9 ha hL hover).mp hmiddle)
        ((original1110_emission_transport r L (i + 1) b ha hL hover).mp hright)
  · rintro ⟨hL, hterminal, hhead, ⟨h, hhigh, hemit⟩, hadj, hnine⟩
    have hover : carry r L = 1 :=
      (original_reset_cut_iff r L L 1 ha (Nat.le_refl L)).mp hterminal
    have hheadEq : nextColumns r L 0 = 9 :=
      (original_overflow_emission_iff r L 0 9 ha hover (Nat.zero_le L)).mp hhead
    have honeEq : nextColumns r L 1 = h :=
      (original_overflow_emission_iff r L 1 h ha hover (by omega)).mp hemit
    refine ⟨hover, hL, hheadEq, ?_, ?_, ?_⟩
    · rw [honeEq]
      exact hhigh
    · intro i a b hi0 hiL hleft hright hane hbne
      exact hadj i a b hi0 hiL
        ((original1110_emission_transport r L (i - 1) a ha hL hover).mpr hleft)
        ((original1110_emission_transport r L i b ha hL hover).mpr hright)
        hane hbne
    · intro i a b hi0 hiL hleft hmiddle hright
      exact hnine i a b hi0 hiL
        ((original1110_emission_transport r L (i - 1) a ha hL hover).mpr hleft)
        ((original1110_emission_transport r L i 9 ha hL hover).mpr hmiddle)
        ((original1110_emission_transport r L (i + 1) b ha hL hover).mpr hright)

#print axioms overflow_then_original110_iff_original1110

end Direct196Nongrowth
