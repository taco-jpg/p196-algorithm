import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
A literal physical witness for the local000 [10,9,9] branch together with
its [1,6,4] <- [10,14,9] <- [5,7,4] ancestry.

These six integers are ordinary reverse-and-add neighbors. Their residues
modulo9 match actual196 ages18..23; they are divisible by11 and satisfy
the numeric196 width inequalities at those ages. No assertion identifies
any witness integer with orbit196 at any age. Actual orbit history is
an additional obligation, not supplied by these local predicates.

All concrete arithmetic uses kernel-reduced decide, never native_decide.
This source has not been compiled. It does not resolve P196.
-/
namespace P196.Direct196Nongrowth.Earlier000ModularPhysicalWitness

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def digitsOf (n i : Nat) : Nat := (n / 10 ^ i) % 10
abbrev dS : Nat → Nat := digitsOf 1449702034
abbrev qS : Nat → Nat := columnSum dS 10
abbrev dQ : Nat → Nat := digitsOf 5751781475
abbrev qQ : Nat → Nat := columnSum dQ 10
abbrev dU : Nat → Nat := digitsOf 11493653050
abbrev qU : Nat → Nat := columnSum dU 11
abbrev dV : Nat → Nat := digitsOf 16529292461
abbrev qV : Nat → Nat := columnSum dV 11
abbrev dR : Nat → Nat := digitsOf 32958585022
abbrev qR : Nat → Nat := columnSum dR 11
abbrev dG : Nat → Nat := digitsOf 55017170945
abbrev qG : Nat → Nat := columnSum dG 11

private theorem phase_step (t : Nat) :
    orbit 196 (t + 1) % 9 = (2 * (orbit 196 t % 9)) % 9 := by
  change step (orbit 196 t) % 9 = (2 * (orbit 196 t % 9)) % 9
  simpa only [Nat.mul_mod, Nat.mod_mod] using step_mod9 (orbit 196 t)

theorem canonical_rows_1449702034 :
    Canonical 1449702034 dS 10 ∧
    Canonical 5751781475 dQ 10 ∧
    Canonical 11493653050 dU 11 ∧
    Canonical 16529292461 dV 11 ∧
    Canonical 32958585022 dR 11 ∧
    Canonical 55017170945 dG 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 10, dS j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 10, dQ j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 11, dU j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 11, dV j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 11, dR j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 11, dG j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩

theorem steps_1449702034 :
    step 1449702034 = 5751781475 ∧
    step 5751781475 = 11493653050 ∧
    step 11493653050 = 16529292461 ∧
    step 16529292461 = 32958585022 ∧
    step 32958585022 = 55017170945 ∧
    step 55017170945 = 109924342000 := by
  decide

theorem folded_rows_and_carries_1449702034 :
    List.ofFn (fun i : Fin 10 => qS i.val) = [5, 7, 4, 11, 7, 7, 11, 4, 7, 5] ∧
    List.ofFn (fun i : Fin 11 => carry qS i.val) = [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 10 => qQ i.val) = [10, 14, 9, 2, 15, 15, 2, 9, 14, 10] ∧
    List.ofFn (fun i : Fin 11 => carry qQ i.val) = [0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 11 => qU i.val) = [1, 6, 4, 12, 8, 12, 8, 12, 4, 6, 1] ∧
    List.ofFn (fun i : Fin 12 => carry qU i.val) = [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 11 => qV i.val) = [2, 12, 9, 4, 18, 4, 18, 4, 9, 12, 2] ∧
    List.ofFn (fun i : Fin 12 => carry qV i.val) = [0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0] ∧
    List.ofFn (fun i : Fin 11 => qR i.val) = [5, 4, 9, 10, 16, 10, 16, 10, 9, 4, 5] ∧
    List.ofFn (fun i : Fin 12 => carry qR i.val) = [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] ∧
    List.ofFn (fun i : Fin 11 => qG i.val) = [10, 9, 9, 1, 14, 2, 14, 1, 9, 9, 10] ∧
    List.ofFn (fun i : Fin 12 => carry qG i.val) = [0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1] := by
  decide

theorem transition_maps_1449702034 :
    (∀ i, i < 10 → nextColumns qS 10 i = qQ i) ∧
    (∀ i, i < 11 → nextColumns qQ 10 i = qU i) ∧
    (∀ i, i < 11 → nextColumns qU 11 i = qV i) ∧
    (∀ i, i < 11 → nextColumns qV 11 i = qR i) ∧
    (∀ i, i < 11 → nextColumns qR 11 i = qG i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ j : Fin 10,
        nextColumns qS 10 j.val = qQ j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 11,
        nextColumns qQ 10 j.val = qU j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 11,
        nextColumns qU 11 j.val = qV j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 11,
        nextColumns qV 11 j.val = qR j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 11,
        nextColumns qR 11 j.val = qG j.val := by decide
    exact fun i hi => h ⟨i, hi⟩

theorem growth_bits_1449702034 :
    (carry qS 10 = 0 ∧ nextWidth qS 10 = 10) ∧
    (carry qQ 10 = 1 ∧ nextWidth qQ 10 = 11) ∧
    (carry qU 11 = 0 ∧ nextWidth qU 11 = 11) ∧
    (carry qV 11 = 0 ∧ nextWidth qV 11 = 11) ∧
    (carry qR 11 = 0 ∧ nextWidth qR 11 = 11) ∧
    (carry qG 11 = 1 ∧ nextWidth qG 11 = 12) := by
  decide

theorem earlier_inverse_ports_1449702034 :
    (carry qQ 10 = 1 ∧ nextWidth qQ 10 = 11 ∧
     qQ 0 = 10 ∧ qQ 1 = 14 ∧ qQ 2 = 9 ∧
     carry qQ 1 = 1 ∧ carry qQ 2 = 1 ∧ carry qQ 3 = 1 ∧
     carry qQ 9 = 1 ∧ carry qQ 8 = 0 ∧ carry qQ 7 = 0) ∧
    (carry qS 10 = 0 ∧ nextWidth qS 10 = 10 ∧
     qS 0 = 5 ∧ qS 1 = 7 ∧ qS 2 = 4 ∧
     carry qS 1 = 0 ∧ carry qS 2 = 0 ∧ carry qS 3 = 0 ∧
     carry qS 9 = 0 ∧ carry qS 8 = 0 ∧ carry qS 7 = 1) := by
  decide

theorem local000_ports_1449702034 :
    (∀ i, i < 11 → nextColumns qU 11 i = qV i) ∧
    (∀ i, i < 11 → nextColumns qV 11 i = qR i) ∧
    (∀ i, i < 11 → nextColumns qR 11 i = qG i) ∧
    carry qU 11 = 0 ∧ carry qV 11 = 0 ∧ carry qR 11 = 0 ∧
    qU 0 = 1 ∧ qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧
    qU 1 = 6 ∧ qU 2 = 4 ∧ qV 1 = 12 ∧ qV 2 = 9 ∧
    qR 1 = 4 ∧ qR 2 = 9 ∧
    carry qU 1 = 0 ∧ carry qV 1 = 0 ∧ carry qR 1 = 0 ∧
    carry qU 2 = 0 ∧ carry qV 2 = 1 ∧ carry qR 2 = 0 ∧
    carry qU 3 = 0 ∧ carry qV 3 = 1 ∧ carry qR 3 = 0 ∧
    carry qU 10 = 0 ∧ carry qV 10 = 1 ∧ carry qR 10 = 0 ∧
    carry qU 9 = 0 ∧ carry qV 9 = 0 ∧ carry qR 9 = 1 ∧
    carry qU 8 = 1 ∧ carry qV 8 = 0 ∧ carry qR 8 = 1 := by
  have h := transition_maps_1449702034
  refine ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  decide

theorem arithmetic_profile_1449702034 :
    (1449702034 % 9 = 7 ∧ 1449702034 % 11 = 0 ∧
     18 + 11 ≤ 4 * 10 ∧ 2 * 10 ≤ 18 + 7) ∧
    (5751781475 % 9 = 5 ∧ 5751781475 % 11 = 0 ∧
     19 + 11 ≤ 4 * 10 ∧ 2 * 10 ≤ 19 + 7) ∧
    (11493653050 % 9 = 1 ∧ 11493653050 % 11 = 0 ∧
     20 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 20 + 7) ∧
    (16529292461 % 9 = 2 ∧ 16529292461 % 11 = 0 ∧
     21 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 21 + 7) ∧
    (32958585022 % 9 = 4 ∧ 32958585022 % 11 = 0 ∧
     22 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 22 + 7) ∧
    (55017170945 % 9 = 8 ∧ 55017170945 % 11 = 0 ∧
     23 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 23 + 7) := by
  decide

theorem matching_mod9_ages18_23_1449702034 :
    1449702034 % 9 = orbit 196 18 % 9 ∧
    5751781475 % 9 = orbit 196 19 % 9 ∧
    11493653050 % 9 = orbit 196 20 % 9 ∧
    16529292461 % 9 = orbit 196 21 % 9 ∧
    32958585022 % 9 = orbit 196 22 % 9 ∧
    55017170945 % 9 = orbit 196 23 % 9 := by
  have h0 : orbit 196 0 % 9 = 7 := by decide
  have h1 : orbit 196 1 % 9 = 5 := by
    simpa only [h0] using phase_step 0
  have h2 : orbit 196 2 % 9 = 1 := by
    simpa only [h1] using phase_step 1
  have h3 : orbit 196 3 % 9 = 2 := by
    simpa only [h2] using phase_step 2
  have h4 : orbit 196 4 % 9 = 4 := by
    simpa only [h3] using phase_step 3
  have h5 : orbit 196 5 % 9 = 8 := by
    simpa only [h4] using phase_step 4
  have h6 : orbit 196 6 % 9 = 7 := by
    simpa only [h5] using phase_step 5
  have h7 : orbit 196 7 % 9 = 5 := by
    simpa only [h6] using phase_step 6
  have h8 : orbit 196 8 % 9 = 1 := by
    simpa only [h7] using phase_step 7
  have h9 : orbit 196 9 % 9 = 2 := by
    simpa only [h8] using phase_step 8
  have h10 : orbit 196 10 % 9 = 4 := by
    simpa only [h9] using phase_step 9
  have h11 : orbit 196 11 % 9 = 8 := by
    simpa only [h10] using phase_step 10
  have h12 : orbit 196 12 % 9 = 7 := by
    simpa only [h11] using phase_step 11
  have h13 : orbit 196 13 % 9 = 5 := by
    simpa only [h12] using phase_step 12
  have h14 : orbit 196 14 % 9 = 1 := by
    simpa only [h13] using phase_step 13
  have h15 : orbit 196 15 % 9 = 2 := by
    simpa only [h14] using phase_step 14
  have h16 : orbit 196 16 % 9 = 4 := by
    simpa only [h15] using phase_step 15
  have h17 : orbit 196 17 % 9 = 8 := by
    simpa only [h16] using phase_step 16
  have h18 : orbit 196 18 % 9 = 7 := by
    simpa only [h17] using phase_step 17
  have h19 : orbit 196 19 % 9 = 5 := by
    simpa only [h18] using phase_step 18
  have h20 : orbit 196 20 % 9 = 1 := by
    simpa only [h19] using phase_step 19
  have h21 : orbit 196 21 % 9 = 2 := by
    simpa only [h20] using phase_step 20
  have h22 : orbit 196 22 % 9 = 4 := by
    simpa only [h21] using phase_step 21
  have h23 : orbit 196 23 % 9 = 8 := by
    simpa only [h22] using phase_step 22
  exact ⟨(by decide : 1449702034 % 9 = 7).trans h18.symm,
    (by decide : 5751781475 % 9 = 5).trans h19.symm,
    (by decide : 11493653050 % 9 = 1).trans h20.symm,
    (by decide : 16529292461 % 9 = 2).trans h21.symm,
    (by decide : 32958585022 % 9 = 4).trans h22.symm,
    (by decide : 55017170945 % 9 = 8).trans h23.symm⟩

theorem weaker_57492000_diagnostic :
    step 57492000 = 57521475 ∧
    step 57521475 = 114934050 ∧
    step 114934050 = 165373461 ∧
    step 165373461 = 329747022 ∧
    step 329747022 = 550494945 ∧
    57492000 % 9 = 0 ∧ 57492000 % 11 = 5 ∧
    columnSum (digitsOf 550494945) 9 0 = 10 ∧
    columnSum (digitsOf 550494945) 9 1 = 9 ∧
    columnSum (digitsOf 550494945) 9 2 = 9 := by
  decide

#print axioms canonical_rows_1449702034
#print axioms steps_1449702034
#print axioms folded_rows_and_carries_1449702034
#print axioms transition_maps_1449702034
#print axioms growth_bits_1449702034
#print axioms earlier_inverse_ports_1449702034
#print axioms local000_ports_1449702034
#print axioms arithmetic_profile_1449702034
#print axioms matching_mod9_ages18_23_1449702034
#print axioms weaker_57492000_diagnostic

end P196.Direct196Nongrowth.Earlier000ModularPhysicalWitness
