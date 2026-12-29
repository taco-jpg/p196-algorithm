import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Three literal finite-row controls for the first nonnine U exit.
All original flat maps, full-word symmetry, center conditions, and carries
are retained. This does not assert incidence in the orbit of 196. -/
namespace P196.Direct196Nongrowth.Earlier000NeutralFlatEscapes
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def escapeU (k i : Nat) : Nat :=
  match k with
  | 0 => ([1,6,4,12,3,3,12,4,6,1] : List Nat).getD i 0
  | 1 => ([1,6,4,13,7,7,13,4,6,1] : List Nat).getD i 0
  | _ => ([1,6,4,14,12,12,14,4,6,1] : List Nat).getD i 0

def escapeV (k i : Nat) : Nat :=
  match k with
  | 0 => ([2,12,9,4,7,7,4,9,12,2] : List Nat).getD i 0
  | 1 => ([2,12,9,6,15,15,6,9,12,2] : List Nat).getD i 0
  | _ => ([2,12,9,9,6,6,9,9,12,2] : List Nat).getD i 0

def escapeR (k i : Nat) : Nat :=
  match k with
  | 0 => ([5,4,9,9,14,14,9,9,4,5] : List Nat).getD i 0
  | 1 => ([5,4,9,14,11,11,14,9,4,5] : List Nat).getD i 0
  | _ => ([5,4,9,9,13,13,9,9,4,5] : List Nat).getD i 0

def escapeG (k i : Nat) : Nat :=
  match k with
  | 0 => ([10,9,9,9,9,9,9,9,9,10] : List Nat).getD i 0
  | 1 => ([10,9,9,9,4,4,9,9,9,10] : List Nat).getD i 0
  | _ => ([10,9,9,9,7,7,9,9,9,10] : List Nat).getD i 0

private theorem escape_index (i : Nat) (hi : i < 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
    i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  omega

private theorem escape_rows (k : Nat) (hk : k ≤ 2) (i : Nat) (hi : i < 10) :
    (escapeU k i ≤ 18 ∧ escapeV k i ≤ 18 ∧
      escapeR k i ≤ 18 ∧ escapeG k i ≤ 18) ∧
    (escapeU k i = escapeU k (10 - 1 - i) ∧
      escapeV k i = escapeV k (10 - 1 - i) ∧
      escapeR k i = escapeR k (10 - 1 - i) ∧
      escapeG k i = escapeG k (10 - 1 - i)) ∧
    (nextColumns (escapeU k) 10 i = escapeV k i ∧
      nextColumns (escapeV k) 10 i = escapeR k i ∧
      nextColumns (escapeR k) 10 i = escapeG k i) := by
  have hK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hI := escape_index i hi
  rcases hK with rfl | rfl | rfl <;>
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem admissible_ten (q : Nat → Nat) (h0 : 0 < q 0)
    (hb : ∀ i, i < 10 → q i ≤ 18)
    (hs : ∀ i, i < 10 → q i = q (10 - 1 - i)) : Admissible 10 q := by
  refine ⟨by decide, h0, hb, hs, ?_⟩
  intro i hi hCenter
  omega

/-- All three output-nine first-exit states have complete finite physical controls. -/
theorem neutral_flat_three_escapes (k : Nat) (hk : k ≤ 2) :
    Admissible 10 (escapeU k) ∧ Admissible 10 (escapeV k) ∧
    Admissible 10 (escapeR k) ∧ Admissible 10 (escapeG k) ∧
    (∀ i, i < 10 →
      nextColumns (escapeU k) 10 i = escapeV k i ∧
      nextColumns (escapeV k) 10 i = escapeR k i ∧
      nextColumns (escapeR k) 10 i = escapeG k i) ∧
    (carry (escapeU k) 10 = 0 ∧ carry (escapeV k) 10 = 0 ∧
      carry (escapeR k) 10 = 0 ∧ carry (escapeG k) 10 = 1 ∧
      escapeU k 0 = 1 ∧ escapeU k 1 = 6 ∧ escapeU k 2 = 4 ∧
      escapeU k 3 = 12 + k ∧ escapeG k 0 = 10 ∧
      escapeG k 1 = 9 ∧ escapeG k 2 = 9 ∧ escapeG k 3 = 9 ∧
      carry (escapeU k) 3 = 0 ∧ carry (escapeV k) 3 = 1 ∧
      carry (escapeR k) 3 = 0 ∧ carry (escapeU k) 7 = 1 ∧
      carry (escapeV k) 7 = 0 ∧ carry (escapeR k) 7 = 1 ∧
      carry (escapeU k) 4 = 1 ∧
      (k = 0 → carry (escapeV k) 4 = 0 ∧ carry (escapeR k) 4 = 0 ∧
        carry (escapeU k) 6 = 0 ∧ carry (escapeV k) 6 = 0 ∧
        carry (escapeR k) 6 = 1) ∧
      (k = 1 → carry (escapeV k) 4 = 0 ∧ carry (escapeR k) 4 = 1 ∧
        carry (escapeU k) 6 = 0 ∧ carry (escapeV k) 6 = 1 ∧
        carry (escapeR k) 6 = 1) ∧
      (k = 2 → carry (escapeV k) 4 = 1 ∧ carry (escapeR k) 4 = 0 ∧
        carry (escapeU k) 6 = 1 ∧ carry (escapeV k) 6 = 0 ∧
        carry (escapeR k) 6 = 1)) ∧
    (∃ n d, 0 < n ∧ Canonical n d 10 ∧
      ∀ i, i < 10 → columnSum d 10 i = escapeU k i) := by
  have hK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hHeads : 0 < escapeU k 0 ∧ 0 < escapeV k 0 ∧
      0 < escapeR k 0 ∧ 0 < escapeG k 0 := by
    rcases hK with rfl | rfl | rfl <;> decide
  have hu : Admissible 10 (escapeU k) :=
    admissible_ten (escapeU k) hHeads.1
      (fun i hi => (escape_rows k hk i hi).1.1)
      (fun i hi => (escape_rows k hk i hi).2.1.1)
  have hv : Admissible 10 (escapeV k) :=
    admissible_ten (escapeV k) hHeads.2.1
      (fun i hi => (escape_rows k hk i hi).1.2.1)
      (fun i hi => (escape_rows k hk i hi).2.1.2.1)
  have hr : Admissible 10 (escapeR k) :=
    admissible_ten (escapeR k) hHeads.2.2.1
      (fun i hi => (escape_rows k hk i hi).1.2.2.1)
      (fun i hi => (escape_rows k hk i hi).2.1.2.2.1)
  have hg : Admissible 10 (escapeG k) :=
    admissible_ten (escapeG k) hHeads.2.2.2
      (fun i hi => (escape_rows k hk i hi).1.2.2.2)
      (fun i hi => (escape_rows k hk i hi).2.1.2.2.2)
  refine ⟨hu, hv, hr, hg, (fun i hi => (escape_rows k hk i hi).2.2), ?_, ?_⟩
  · rcases hK with rfl | rfl | rfl <;> decide
  · exact valid_word_realizable (escapeU k) 10 hu.1 hu.2.1
      hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2

#print axioms neutral_flat_three_escapes
end P196.Direct196Nongrowth.Earlier000NeutralFlatEscapes
