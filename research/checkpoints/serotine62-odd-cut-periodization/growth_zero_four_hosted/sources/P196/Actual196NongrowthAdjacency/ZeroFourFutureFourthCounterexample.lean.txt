import P196.Foundations.LychrelDigitSums

/-! Source only; no compilation or replay is claimed.
A literal admissible word retains fourth value14 through the full local
growth/nongrowth future. No earlier000 history or actual196 ancestry is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def exampleWord (i : Nat) : Nat :=
  ([11,0,4,14,18,7,7,18,14,4,0,11] : List Nat).getD i 0

private def A : Nat → Nat := nextColumns exampleWord 12
private def B : Nat → Nat := nextColumns A 13
private def S : Nat → Nat := nextColumns B 13

private theorem example_admissible : Admissible 12 exampleWord := by
  have hfinite : ∀ i : Fin 12,
      exampleWord i.val ≤ 18 ∧
      exampleWord i.val = exampleWord (12-1-i.val) ∧
      (i.val = 12-1-i.val → exampleWord i.val % 2 = 0) := by
    decide +kernel
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (hfinite ⟨i,hi⟩).1
  · intro i hi
    exact (hfinite ⟨i,hi⟩).2.1
  · intro i hi he
    exact (hfinite ⟨i,hi⟩).2.2 he

private theorem actual_row_certificates :
    (∀ i : Fin 13, A i.val =
      ([2,2,4,9,14,16,14,16,14,9,4,2,2] : List Nat).getD i.val 0) ∧
    (∀ i : Fin 13, B i.val =
      ([4,4,9,9,9,14,10,14,9,9,9,4,4] : List Nat).getD i.val 0) ∧
    (∀ i : Fin 13, S i.val =
      ([8,9,9,9,9,9,2,9,9,9,9,9,8] : List Nat).getD i.val 0) := by
  decide +kernel

private theorem finite_certificate :
    exampleWord 0 = 11 ∧ exampleWord 1 = 0 ∧
    exampleWord 2 = 4 ∧ exampleWord 3 = 14 ∧
    carry exampleWord 12 = 1 ∧ carry A 13 = 0 ∧
    carry B 13 = 0 ∧ carry S 13 = 0 ∧
    (∀ i : Fin 13, S i.val ≤ 9 ∧
      output S i.val = output S (13-1-i.val)) ∧
    ¬ (exampleWord 3 = 5 ∨ exampleWord 3 = 9) := by
  decide +kernel

/-- Fourth14 survives all local future carries and whole-S smallness.
The actual emitted S digits are symmetric; no earlier ancestry is supplied. -/
theorem whole_future_fourteen_counterexample :
    ∃ Q : Nat → Nat,
      let A := nextColumns Q 12
      let B := nextColumns A 13
      let S := nextColumns B 13
      Admissible 12 Q ∧
      Q 0 = 11 ∧ Q 1 = 0 ∧ Q 2 = 4 ∧ Q 3 = 14 ∧
      carry Q 12 = 1 ∧ carry A 13 = 0 ∧
      carry B 13 = 0 ∧ carry S 13 = 0 ∧
      (∀ i, i < 13 → S i ≤ 9) ∧
      (∀ i, i < 13 → output S i = output S (13-1-i)) ∧
      ¬ (Q 3 = 5 ∨ Q 3 = 9) := by
  refine ⟨exampleWord, example_admissible, ?_⟩
  obtain ⟨h0,h1,h2,h3,hg,ha,hb,hs,hfinite,hnot⟩ := finite_certificate
  refine ⟨h0,h1,h2,h3,hg,ha,hb,hs,?_,?_,hnot⟩
  · intro i hi
    exact (hfinite ⟨i,hi⟩).1
  · intro i hi
    exact (hfinite ⟨i,hi⟩).2

#print axioms whole_future_fourteen_counterexample
end P196.Actual196NongrowthAdjacency.ZeroFourFutureFourthCounterexample

