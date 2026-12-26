import P196.Automata.Actual196.FoldedDFA.NativeEncodingCompleteness.ProductWitness
import P196.Automata.BooleanCertificates.Extraction.DFAAlphabet

/-! Every bounded folded prefix with the original positive outer boundary
and a valid center is the fold of an original admissible symmetric word. -/
namespace Agent104.DFASafety.NativeEncodingCompleteness
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem bounded_prefix_completion (k : Nat) (q : Nat → Nat) (c : Option Nat)
    (hb : ∀ i, i < k → q i ≤ 18)
    (ho : 0 < k → 0 < q 0)
    (hc : Encoding.CenterValid c)
    (hz : k = 0 → 0 < c.getD 0) :
    ∃ L r, Admissible L r ∧ foldPrefix L r = ⟨inputPairs k q, c⟩ := by
  let L := 2 * k + c.toList.length
  let r : Nat → Nat := fun i => if i < k then q i else c.getD 0
  have hhalf : L / 2 = k := by
    cases c <;> simp only [L, Option.toList_none, Option.toList_some,
      List.length_nil, List.length_cons] <;> omega
  have hpos : 0 < L := by
    cases c with
    | none =>
        have hk : 0 < k := by
          by_cases he : k = 0
          · have hf := hz he
            simp at hf
          · omega
        simp only [L, Option.toList_none, List.length_nil]
        omega
    | some v =>
        simp only [L, Option.toList_some, List.length_cons, List.length_nil]
        omega
  have hcb : c.getD 0 ≤ 18 := by
    cases c with
    | none => simp
    | some v => have hv := hc.1; simpa using (show v ≤ 18 by omega)
  have hrb (i : Nat) : r i ≤ 18 := by
    by_cases hi : i < k
    · simpa only [r, if_pos hi] using hb i hi
    · simpa only [r, if_neg hi] using hcb
  have hr0 : 0 < r 0 := by
    by_cases hk : 0 < k
    · simpa only [r, if_pos hk] using ho hk
    · have he : k = 0 := by omega
      simpa only [r, if_neg hk] using hz he
  have had : Admissible L (symmetrize L r) := by
    refine ⟨hpos, ?_, ?_, symmetrize_symmetric L r, ?_⟩
    · simpa [symmetrize] using hr0
    · intro i hi
      rw [symmetrize_eq_min]
      exact hrb _
    · intro i hi he
      cases c with
      | none =>
          simp only [L, Option.toList_none, List.length_nil] at hi he
          omega
      | some v =>
          have hik : i = k := by
            simp only [L, Option.toList_some, List.length_cons, List.length_nil] at hi he
            omega
          subst i
          rw [symmetrize_eq_min, ← he, Nat.min_self]
          simpa [r] using hc.2
  have hpairs : inputPairs (L / 2) (symmetrize L r) = inputPairs k q := by
    rw [hhalf]
    unfold inputPairs
    congr 1
    funext i
    rw [symmetrize_pair L r i.val (by simpa only [hhalf] using i.isLt)]
    simp [r, i.isLt]
  have hcenter : inputCenter L (symmetrize L r) = c := by
    rw [inputCenter_symmetrize]
    cases c with
    | none =>
        have he : L % 2 = 0 := by
          simp only [L, Option.toList_none, List.length_nil]
          omega
        simp [inputCenter, he]
    | some v =>
        have he : L % 2 ≠ 0 := by
          simp only [L, Option.toList_some, List.length_cons, List.length_nil]
          omega
        simp [inputCenter, he, hhalf, r]
  refine ⟨L, symmetrize L r, had, ?_⟩
  change Word.mk (inputPairs (L / 2) (symmetrize L r))
    (inputCenter L (symmetrize L r)) = _
  rw [hpairs, hcenter]

#print axioms bounded_prefix_completion
end Agent104.DFASafety.NativeEncodingCompleteness
