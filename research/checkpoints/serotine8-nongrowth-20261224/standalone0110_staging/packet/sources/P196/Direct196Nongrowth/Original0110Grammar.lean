import P196.Direct196Nongrowth.OriginalNongrowthNineRuns
import P196.Direct196Nongrowth.OriginalSourceGrammar

/-!
# Complete original-source 0110 grammar

INACTIVE SOURCE DRAFT: compilation and kernel replay are pending.

Every scalar emission and maximal interval belongs to the same original
complete word. The definition contains no carry, successor operation, or
independently chosen intermediate word. The two physical output edges,
their neighboring positions, and both boundaries of every internal nine-run
are retained. The imported interval adapter fixes all four route ports by
original reset cuts and retains actual maximality at the physical boundaries.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Two-step emission from original coefficients: a nongrowing addition
followed by the nine-high overflowing addition. The header in the complete
grammar supplies the exact conditions for this relation's actual semantics. -/
def Original0110Emission (r : Nat → Nat) (L i v : Nat) : Prop :=
  ((i = 0 ∨ i = L) ∧ v = 10) ∨
  ((i = 1 ∨ i = L - 1) ∧
    ∃ h, OriginalNongrowthEmission r L 1 h ∧ v = h - 10) ∨
  (1 < i ∧ i < L - 1 ∧
    ((∃ x y,
        OriginalNongrowthEmission r L (i - 1) x ∧
        OriginalNongrowthEmission r L i y ∧
        x ≠ 9 ∧ y ≠ 9 ∧ v = base x + base y) ∨
      ∃ a b x y,
        OriginalNongrowthNineRun r L a b ∧
        1 < a ∧ b < L - 1 ∧
        OriginalNongrowthEmission r L (a - 1) x ∧
        OriginalNongrowthEmission r L b y ∧
        ((i = a ∧ v =
            (9 + kap x) % 10 + (x + kap y) % 10) ∨
         (a < i ∧ i < b ∧ v = 18 - 9 * (kap x + kap y)) ∨
         (i = b ∧ v =
            (9 + kap y) % 10 + (y + kap x) % 10))))

/-- Exact constructor transport to the accepted nine-high relation.
All positions used by scalar witnesses are physical. No new emission
arithmetic, carry recurrence, or run propagation is proved here. -/
private theorem original0110_emission_transport
    (r : Nat → Nat) (L i v : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L) (hzero : carry r L = 0) :
    Original0110Emission r L i v ↔
      OriginalNineHighEmission (nextColumns r L) L i v := by
  unfold Original0110Emission OriginalNineHighEmission
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · obtain ⟨hpos, z, hemit, hv⟩ := h
      have heq := (original_nongrowth_emission_iff r L 1 z
        ha hzero (by omega)).mp hemit
      refine Or.inr (Or.inl ⟨hpos, ?_⟩)
      simpa only [heq] using hv
    · obtain ⟨hlo, hhi, hcase⟩ := h
      refine Or.inr (Or.inr ⟨hlo, hhi, ?_⟩)
      rcases hcase with ⟨x, y, hx, hy, hxn, hyn, hv⟩ |
        ⟨a, b, x, y, hr, hal, hbr, hx, hy, hvalues⟩
      · have hxEq := (original_nongrowth_emission_iff r L (i - 1) x
          ha hzero hx.1).mp hx
        have hyEq := (original_nongrowth_emission_iff r L i y
          ha hzero hy.1).mp hy
        refine Or.inl ⟨?_, ?_, ?_⟩
        · rw [hxEq]
          exact hxn
        · rw [hyEq]
          exact hyn
        · simpa only [hxEq, hyEq] using hv
      · have hr' := (original_nongrowth_nine_run_iff r L a b
          ha hzero).mp hr
        have hxEq := (original_nongrowth_emission_iff r L (a - 1) x
          ha hzero hx.1).mp hx
        have hyEq := (original_nongrowth_emission_iff r L b y
          ha hzero hy.1).mp hy
        refine Or.inr ⟨a, b, hr', hal, hbr, ?_⟩
        simpa only [hxEq, hyEq] using hvalues
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · obtain ⟨hpos, hv⟩ := h
      refine Or.inr (Or.inl ⟨hpos, nextColumns r L 1, ?_, hv⟩)
      exact (original_nongrowth_emission_iff r L 1
        (nextColumns r L 1) ha hzero (by omega)).mpr rfl
    · obtain ⟨hlo, hhi, hcase⟩ := h
      refine Or.inr (Or.inr ⟨hlo, hhi, ?_⟩)
      rcases hcase with ⟨hprev, hcur, hv⟩ |
        ⟨a, b, hr, hal, hbr, hvalues⟩
      · refine Or.inl ⟨nextColumns r L (i - 1), nextColumns r L i,
          ?_, ?_, hprev, hcur, hv⟩
        · exact (original_nongrowth_emission_iff r L (i - 1)
            (nextColumns r L (i - 1)) ha hzero (by omega)).mpr rfl
        · exact (original_nongrowth_emission_iff r L i
            (nextColumns r L i) ha hzero (by omega)).mpr rfl
      · have hab := hr.1
        refine Or.inr ⟨a, b, nextColumns r L (a - 1), nextColumns r L b,
          (original_nongrowth_nine_run_iff r L a b ha hzero).mpr hr,
          hal, hbr, ?_, ?_, hvalues⟩
        · exact (original_nongrowth_emission_iff r L (a - 1)
            (nextColumns r L (a - 1)) ha hzero (by omega)).mpr rfl
        · exact (original_nongrowth_emission_iff r L b
            (nextColumns r L b) ha hzero (by omega)).mpr rfl

/-- Complete original-coefficient 0110 language. The terminal reset fixes
the first nongrowth; the two original emissions fix the actual nine-high
prefix. All following tests refer to the same complete two-step emission. -/
def Original0110Grammar (r : Nat → Nat) (L : Nat) : Prop :=
  2 ≤ L ∧ OriginalResetCut r L 0 ∧
  OriginalNongrowthEmission r L 0 9 ∧
  (∃ h, 10 ≤ h ∧ OriginalNongrowthEmission r L 1 h) ∧
  (∀ i a b, 0 < i → i ≤ L →
    Original0110Emission r L (i - 1) a →
    Original0110Emission r L i b →
    a ≠ 9 → b ≠ 9 → base a + base b ≤ 9) ∧
  (∀ i a b, 0 < i → i + 1 ≤ L →
    Original0110Emission r L (i - 1) a →
    Original0110Emission r L i 9 →
    Original0110Emission r L (i + 1) b →
    (a = 0 ∧ b = 0) ∨ (9 ≤ a ∧ 9 ≤ b))

/-- Exact complete source-language pullback. The converse derives the
actual first zero carry before invoking any nongrowth emission formula.
Neither an intermediate word nor its physical inlet is independently chosen. -/
theorem nongrowth_then_original110_iff_original0110
    (r : Nat → Nat) (L : Nat) (ha : Admissible L r) :
    (carry r L = 0 ∧ Original110Grammar (nextColumns r L) L) ↔
      Original0110Grammar r L := by
  constructor
  · rintro ⟨hzero, hsource⟩
    obtain ⟨hL, hhead, hone, hadj, hnine⟩ := hsource
    refine ⟨hL,
      (original_reset_cut_iff r L L 0 ha (Nat.le_refl L)).mpr hzero,
      (original_nongrowth_emission_iff r L 0 9 ha hzero ha.1).mpr hhead,
      ⟨nextColumns r L 1, hone, ?_⟩, ?_, ?_⟩
    · exact (original_nongrowth_emission_iff r L 1
        (nextColumns r L 1) ha hzero (by omega)).mpr rfl
    · intro i a b hi0 hiL hleft hright hane hbne
      exact hadj i a b hi0 hiL
        ((original0110_emission_transport r L (i - 1) a ha hL hzero).mp hleft)
        ((original0110_emission_transport r L i b ha hL hzero).mp hright)
        hane hbne
    · intro i a b hi0 hiL hleft hmiddle hright
      exact hnine i a b hi0 hiL
        ((original0110_emission_transport r L (i - 1) a ha hL hzero).mp hleft)
        ((original0110_emission_transport r L i 9 ha hL hzero).mp hmiddle)
        ((original0110_emission_transport r L (i + 1) b ha hL hzero).mp hright)
  · rintro ⟨hL, hterminal, hhead, ⟨h, hhigh, hemit⟩, hadj, hnine⟩
    have hzero : carry r L = 0 :=
      (original_reset_cut_iff r L L 0 ha (Nat.le_refl L)).mp hterminal
    have hheadEq : nextColumns r L 0 = 9 :=
      (original_nongrowth_emission_iff r L 0 9 ha hzero ha.1).mp hhead
    have honeEq : nextColumns r L 1 = h :=
      (original_nongrowth_emission_iff r L 1 h ha hzero (by omega)).mp hemit
    refine ⟨hzero, hL, hheadEq, ?_, ?_, ?_⟩
    · rw [honeEq]
      exact hhigh
    · intro i a b hi0 hiL hleft hright hane hbne
      exact hadj i a b hi0 hiL
        ((original0110_emission_transport r L (i - 1) a ha hL hzero).mpr hleft)
        ((original0110_emission_transport r L i b ha hL hzero).mpr hright)
        hane hbne
    · intro i a b hi0 hiL hleft hmiddle hright
      exact hnine i a b hi0 hiL
        ((original0110_emission_transport r L (i - 1) a ha hL hzero).mpr hleft)
        ((original0110_emission_transport r L i 9 ha hL hzero).mpr hmiddle)
        ((original0110_emission_transport r L (i + 1) b ha hL hzero).mpr hright)

#print axioms nongrowth_then_original110_iff_original0110

end Direct196Nongrowth
