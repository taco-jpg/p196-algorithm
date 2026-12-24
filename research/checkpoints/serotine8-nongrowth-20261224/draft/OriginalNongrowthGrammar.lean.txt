import P196.Direct196Nongrowth.OriginalNongrowthEmission
import P196.Direct196Nongrowth.LocalGrammar

/-!
# Complete original-source 010 grammar

Inactive source draft: native verification is pending.
The definition mentions only original coefficients and their uniquely
specified reset suffixes. Every emitted value belongs to the same source.
The physical width-one case and the two zero boundaries are included.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Original-source criterion for a nongrowing source followed by the
accepted small-overflow language. The terminal reset clause establishes
nongrowth; the remaining clauses concern the actual complete width-L
emissions, including a total physical exterior at index zero. -/
def Original010Grammar (q : Nat → Nat) (L : Nat) : Prop :=
  0 < L ∧ OriginalResetCut q L 0 ∧
  (∀ v, OriginalNongrowthEmission q L 0 v → 10 ≤ v) ∧
  (∀ i a b, 0 < i → i < L →
    OriginalNongrowthEmission q L (i - 1) a →
    OriginalNongrowthEmission q L i b →
    a ≠ 9 → b ≠ 9 → base a + base b ≤ 9) ∧
  (∀ i a b, 0 < i → i + 1 < L →
    OriginalNongrowthEmission q L (i - 1) a →
    OriginalNongrowthEmission q L i 9 →
    OriginalNongrowthEmission q L (i + 1) b →
    (a = 0 ∧ b = 0) ∨ (9 ≤ a ∧ 9 ≤ b))

/-- Exact complete-word nongrowth companion to the accepted original110
criterion. The converse derives the actual terminal carry from original
reset data before using any successor-emission formula. -/
theorem nongrowth_successor_local_iff_original (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    (carry q L = 0 ∧ LocalSmallGrammar (nextColumns q L) L) ↔
      Original010Grammar q L := by
  constructor
  · rintro ⟨hg, hgrammar⟩
    refine ⟨ha.1, (original_reset_cut_iff q L L 0 ha (Nat.le_refl L)).mpr hg,
      ?_, ?_, ?_⟩
    · intro v hv
      have heq := (original_nongrowth_emission_iff q L 0 v ha hg ha.1).mp hv
      simpa only [heq] using hgrammar.1
    · intro i a b hi0 hiL hleft hright hane hbne
      have hleftEq := (original_nongrowth_emission_iff q L (i - 1) a
        ha hg (by omega)).mp hleft
      have hrightEq := (original_nongrowth_emission_iff q L i b
        ha hg hiL).mp hright
      have hprev : nextColumns q L (i - 1) ≠ 9 := by
        rw [hleftEq]
        exact hane
      have hcur : nextColumns q L i ≠ 9 := by
        rw [hrightEq]
        exact hbne
      have hbound := hgrammar.2.1 i hi0 hiL hprev hcur
      simpa only [hleftEq, hrightEq] using hbound
    · intro i a b hi0 hiL hleft hmiddle hright
      have hleftEq := (original_nongrowth_emission_iff q L (i - 1) a
        ha hg (by omega)).mp hleft
      have hmiddleEq := (original_nongrowth_emission_iff q L i 9
        ha hg (by omega)).mp hmiddle
      have hrightEq := (original_nongrowth_emission_iff q L (i + 1) b
        ha hg hiL).mp hright
      have hcase := hgrammar.2.2 i hi0 hiL hmiddleEq
      simpa only [hleftEq, hrightEq] using hcase
  · rintro ⟨hpositive, hterminal, hhead, hadj, hnine⟩
    have hg : carry q L = 0 :=
      (original_reset_cut_iff q L L 0 ha (Nat.le_refl L)).mp hterminal
    refine ⟨hg, ?_, ?_, ?_⟩
    · exact hhead (nextColumns q L 0)
        ((original_nongrowth_emission_iff q L 0 (nextColumns q L 0)
          ha hg hpositive).mpr rfl)
    · intro i hi0 hiL hprev hcur
      exact hadj i (nextColumns q L (i - 1)) (nextColumns q L i)
        hi0 hiL
        ((original_nongrowth_emission_iff q L (i - 1)
          (nextColumns q L (i - 1)) ha hg (by omega)).mpr rfl)
        ((original_nongrowth_emission_iff q L i
          (nextColumns q L i) ha hg hiL).mpr rfl)
        hprev hcur
    · intro i hi0 hiL hmiddle
      exact hnine i (nextColumns q L (i - 1)) (nextColumns q L (i + 1))
        hi0 hiL
        ((original_nongrowth_emission_iff q L (i - 1)
          (nextColumns q L (i - 1)) ha hg (by omega)).mpr rfl)
        ((original_nongrowth_emission_iff q L i 9
          ha hg (by omega)).mpr hmiddle)
        ((original_nongrowth_emission_iff q L (i + 1)
          (nextColumns q L (i + 1)) ha hg hiL).mpr rfl)

#print axioms nongrowth_successor_local_iff_original

end Direct196Nongrowth
