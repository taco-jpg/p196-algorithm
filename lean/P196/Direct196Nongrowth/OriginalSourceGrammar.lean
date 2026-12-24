import P196.Direct196Nongrowth.OriginalNineHighEmission
import P196.Direct196Nongrowth.NineHighPrefixOverflow
import P196.Direct196Nongrowth.TwoOverflowPrefix

/-! Complete original-source110 grammar. Inactive source; native verification
pending. The definition uses only the original coefficients and their actual
maximal runs, without independent intermediate words or carry ports. -/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Every index is within the physical length-(L+1) output. The relation
fixes every emission from the same complete original source q. -/
def Original110Grammar (q : Nat → Nat) (L : Nat) : Prop :=
  2 ≤ L ∧ q 0 = 9 ∧ 10 ≤ q 1 ∧
  (∀ i a b, 0 < i → i ≤ L →
    OriginalNineHighEmission q L (i - 1) a →
    OriginalNineHighEmission q L i b →
    a ≠ 9 → b ≠ 9 → base a + base b ≤ 9) ∧
  (∀ i a b, 0 < i → i + 1 ≤ L →
    OriginalNineHighEmission q L (i - 1) a →
    OriginalNineHighEmission q L i 9 →
    OriginalNineHighEmission q L (i + 1) b →
    (a = 0 ∧ b = 0) ∨ (9 ≤ a ∧ 9 ≤ b))

/-- Exact original-source criterion. The reverse direction establishes
the original overflow instead of assuming it. -/
theorem overflow_successor_local_iff_original (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    (carry q L = 1 ∧ LocalSmallGrammar (nextColumns q L) (L + 1)) ↔
      Original110Grammar q L := by
  constructor
  · rintro ⟨hg, hgrammar⟩
    obtain ⟨hwide, hhead, hone⟩ :=
      overflow_before_small_grammar_prefix q L ha hg hgrammar
    refine ⟨by omega, hhead, hone, ?_, ?_⟩
    · intro i a b hi0 hiL hleft hright hane hbne
      have hleftEq := (original_nine_high_emission_iff q L (i - 1) a
        ha hg hhead hone (by omega)).mp hleft
      have hrightEq := (original_nine_high_emission_iff q L i b
        ha hg hhead hone hiL).mp hright
      have hprev : nextColumns q L (i - 1) ≠ 9 := by
        rw [hleftEq]
        exact hane
      have hcur : nextColumns q L i ≠ 9 := by
        rw [hrightEq]
        exact hbne
      have hbound := hgrammar.2.1 i hi0 (by omega) hprev hcur
      simpa only [hleftEq, hrightEq] using hbound
    · intro i a b hi0 hiL hleft hmiddle hright
      have hleftEq := (original_nine_high_emission_iff q L (i - 1) a
        ha hg hhead hone (by omega)).mp hleft
      have hmiddleEq := (original_nine_high_emission_iff q L i 9
        ha hg hhead hone (by omega)).mp hmiddle
      have hrightEq := (original_nine_high_emission_iff q L (i + 1) b
        ha hg hhead hone hiL).mp hright
      have hcase := hgrammar.2.2 i hi0 (by omega) hmiddleEq
      simpa only [hleftEq, hrightEq] using hcase
  · rintro ⟨hL, hhead, hone, hadj, hnine⟩
    obtain ⟨hwide, hg⟩ := nine_high_prefix_forces_overflow q L ha hL hhead hone
    have hedges := nine_high_overflow_edges q L ha hg hhead hone
    refine ⟨hg, ?_, ?_, ?_⟩
    · have hzero := hedges.2.1
      omega
    · intro i hi0 hiL hprev hcur
      exact hadj i (nextColumns q L (i - 1)) (nextColumns q L i)
        hi0 (by omega)
        ((original_nine_high_emission_iff q L (i - 1)
          (nextColumns q L (i - 1)) ha hg hhead hone (by omega)).mpr rfl)
        ((original_nine_high_emission_iff q L i
          (nextColumns q L i) ha hg hhead hone (by omega)).mpr rfl)
        hprev hcur
    · intro i hi0 hiL hmiddle
      exact hnine i (nextColumns q L (i - 1)) (nextColumns q L (i + 1))
        hi0 (by omega)
        ((original_nine_high_emission_iff q L (i - 1)
          (nextColumns q L (i - 1)) ha hg hhead hone (by omega)).mpr rfl)
        ((original_nine_high_emission_iff q L i 9
          ha hg hhead hone (by omega)).mpr hmiddle)
        ((original_nine_high_emission_iff q L (i + 1)
          (nextColumns q L (i + 1)) ha hg hhead hone (by omega)).mpr rfl)

#print axioms overflow_successor_local_iff_original
end Direct196Nongrowth
