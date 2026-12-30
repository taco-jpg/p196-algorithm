import P196.Drafts.RadixArithmetic.NormalizationSharpness.BaseDigits

/-! The unchanged quotient-carry semantics, at the actual next width, for
REPORT_202. Agent422BaseDigits supplies ordinary numeric reversal and carrying. -/

namespace PaperPureProfiles

open Agent422BaseDigits

def Admissible (b L : Nat) (q : Nat → Nat) : Prop :=
  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 2*(b-1)) ∧
    (∀ i, i < L → q i = q (L-1-i)) ∧
    (∀ i, i < L → i = L-1-i → q i % 2 = 0)

def extended (b : Nat) (q : Nat → Nat) (L i : Nat) : Nat :=
  if i < L then output b q i else carry b q L

def nextWidth (b : Nat) (q : Nat → Nat) (L : Nat) : Nat := L + carry b q L

def nextColumns (b : Nat) (q : Nat → Nat) (L : Nat) : Nat → Nat :=
  columnSum (extended b q L) (nextWidth b q L)

theorem canonical_admissible (b n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical b n d L) : Admissible b L (columnSum d L) := by
  refine ⟨hcan.1, ?_, columnSum_bounded b d L hcan.2.1,
    columnSum_symmetric d L, ?_⟩
  · have hp := hcan.2.2.1
    simp only [columnSum, reflected, Nat.sub_zero]
    omega
  · intro i _ hi
    simp only [columnSum, reflected, ←hi]
    omega

theorem admissible_congr (b L : Nat) (q r : Nat → Nat) (ha : Admissible b L q)
    (he : ∀ i, i < L → r i = q i) : Admissible b L r := by
  refine ⟨ha.1, ?_, ?_, ?_, ?_⟩
  · rw [he 0 ha.1]; exact ha.2.1
  · intro i hi; rw [he i hi]; exact ha.2.2.1 i hi
  · intro i hi; rw [he i hi,he (L-1-i) (by omega)]; exact ha.2.2.2.1 i hi
  · intro i hi hf; rw [he i hi]; exact ha.2.2.2.2 i hi hf

theorem extended_value (b : Nat) (q : Nat → Nat) (L : Nat) :
    value b (extended b q L) L = value b (output b q) L :=
  value_congr b _ _ L (fun i hi => by simp only [extended, hi, if_true])

/-- Actual canonical output, including overflow, for an arbitrary positive
integer with this pair word. There is no symbolic-to-numeric hypothesis. -/
theorem canonical_next (b : Nat) (hb : 1 < b) (n : Nat) (d q : Nat → Nat)
    (L : Nat) (hcan : Canonical b n d L)
    (hrep : ∀ i, i < L → q i = columnSum d L i) :
    Canonical b (step b hb n) (extended b q L) (nextWidth b q L) := by
  have ha := admissible_congr b L (columnSum d L) q (canonical_admissible b n d L hcan) hrep
  have hc := carry_bounded b (by omega) q L ha.2.2.1 L (Nat.le_refl L)
  have hvalue := step_eq_word_value b hb n d q L hcan hrep
  have hconserve := value_output b q L
  have houter : 0 < q (L-1) := by
    have hs := ha.2.2.2.1 0 ha.1
    have hp := ha.2.1
    simp only [Nat.sub_zero] at hs
    omega
  by_cases hz : carry b q L = 0
  · have hw : nextWidth b q L = L := by simp [nextWidth,hz]
    rw [hw]
    refine ⟨ha.1, ?_, ?_, ?_⟩
    · intro i hi
      simp only [extended, hi, if_true]
      exact output_bounded b (by omega) q i
    · have he := column_equation b q (L-1)
      have hind : L-1+1=L := by have := ha.1; omega
      rw [hind,hz,Nat.mul_zero,Nat.add_zero] at he
      simp only [extended, show L-1<L by have := ha.1; omega, if_true]
      omega
    · rw [extended_value,hvalue]
      rw [hz,Nat.zero_mul,Nat.add_zero] at hconserve
      omega
  · have ho : carry b q L = 1 := by omega
    have hw : nextWidth b q L = L+1 := by simp [nextWidth,ho]
    rw [hw]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hi
      unfold extended
      split
      · exact output_bounded b (by omega) q i
      · omega
    · simp [extended,ho]
    · rw [value,extended_value]
      simp only [extended, Nat.lt_irrefl, if_false]
      omega

theorem next_admissible_of_canonical (b : Nat) (hb : 1 < b) (n : Nat)
    (d q : Nat → Nat) (L : Nat) (hcan : Canonical b n d L)
    (hrep : ∀ i, i < L → q i = columnSum d L i) :
    Admissible b (nextWidth b q L) (nextColumns b q L) :=
  canonical_admissible b (step b hb n) (extended b q L) (nextWidth b q L)
    (canonical_next b hb n d q L hcan hrep)

end PaperPureProfiles
