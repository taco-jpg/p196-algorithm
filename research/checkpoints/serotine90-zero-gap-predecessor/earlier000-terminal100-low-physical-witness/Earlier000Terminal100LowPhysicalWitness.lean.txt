import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
A concrete local000 history with two actual predecessors, terminal100,
and ALL terminal columns low. Its first local palindrome is step9.
The artificial age labels108..117 satisfy the numeric196 width bounds
and match actual196 residues modulo9 and99; these labels do not assert
actual196 membership. The terminal low word is at label116.
Closed numerical proofs use kernel-reduced decide.
No actual196 branch is eliminated and P196 remains unresolved.
-/
namespace P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

def digitsOf (n i : Nat) : Nat := (n / 10 ^ i) % 10
abbrev dS : Nat → Nat := digitsOf 10024700000000000000000000599474
abbrev qS : Nat → Nat := columnSum dS 32
abbrev dQ : Nat → Nat := digitsOf 57524200000000000000000001341475
abbrev qQ : Nat → Nat := columnSum dQ 32
abbrev dU : Nat → Nat := digitsOf 114938510000000000000000001584050
abbrev qU : Nat → Nat := columnSum dU 33
abbrev dV : Nat → Nat := digitsOf 165423610000000000000000017423461
abbrev qV : Nat → Nat := columnSum dV 33
abbrev dR : Nat → Nat := digitsOf 329748320000000000000000033748022
abbrev qR : Nat → Nat := columnSum dR 33
abbrev dG : Nat → Nat := digitsOf 550595650000000000000000057595945
abbrev qG : Nat → Nat := columnSum dG 33
abbrev dE : Nat → Nat := digitsOf 1100191400000000000000000114191000
abbrev qE : Nat → Nat := columnSum dE 34
abbrev dB : Nat → Nat := digitsOf 1102105510000000000000000156101011
abbrev qB : Nat → Nat := columnSum dB 34
abbrev dD : Nat → Nat := digitsOf 2203122020000000000000000311113022
abbrev qD : Nat → Nat := columnSum dD 34
abbrev dP : Nat → Nat := digitsOf 4406233150000000000000000513326044
abbrev qP : Nat → Nat := columnSum dP 34

private def mod9Phase (n : Nat) : Nat → Nat
  | 0 => n % 9
  | k + 1 => (2 * mod9Phase n k) % 9

private theorem orbit_mod9_phase (n k : Nat) :
    orbit n k % 9 = mod9Phase n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (orbit n k) % 9 = (2 * mod9Phase n k) % 9
    calc
      step (orbit n k) % 9 = (2 * (orbit n k % 9)) % 9 := by
        simpa only [Nat.mul_mod, Nat.mod_mod] using step_mod9 (orbit n k)
      _ = (2 * mod9Phase n k) % 9 := by rw [ih]

private theorem residue99_small (a b : Nat)
    (ha : a < 99) (hb : b < 99)
    (h9 : a % 9 = b % 9) (ha11 : a % 11 = 0) (hb11 : b % 11 = 0) :
    a = b := by omega

private theorem same_mod99 (a b : Nat)
    (h9 : a % 9 = b % 9) (ha11 : a % 11 = 0) (hb11 : b % 11 = 0) :
    a % 99 = b % 99 := by
  apply residue99_small (a % 99) (b % 99)
    (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide))
  · simpa only [Nat.mod_mod_of_dvd a (by decide : 9 ∣ 99),
      Nat.mod_mod_of_dvd b (by decide : 9 ∣ 99)] using h9
  · simpa only [Nat.mod_mod_of_dvd a (by decide : 11 ∣ 99)] using ha11
  · simpa only [Nat.mod_mod_of_dvd b (by decide : 11 ∣ 99)] using hb11

private theorem exact_iterate_map
    (n m : Nat) (a b : Nat → Nat) (L W k : Nat)
    (ha : Canonical n a L) (hb : Canonical m b W)
    (hnum : orbit n k = m) :
    (iterPairs (columnSum a L) L k).1 = W ∧
    (∀ i, i < W →
      (iterPairs (columnSum a L) L k).2 i = columnSum b W i) := by
  obtain ⟨e, he, hm⟩ := iterPairs_representation n a (columnSum a L) L k
    ha (fun _ _ => rfl)
  rw [hnum] at he
  obtain ⟨hW, hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    m e b (iterPairs (columnSum a L) L k).1 W he hb
  refine ⟨hW, ?_⟩
  intro i hi
  have hi' : i < (iterPairs (columnSum a L) L k).1 := by
    rw [hW]
    exact hi
  exact (hm i hi').symm.trans (hSame i hi')

private theorem canonical_carry_matches
    (n : Nat) (a b : Nat → Nat) (L W : Nat)
    (ha : Canonical n a L) (hb : Canonical n b W) :
    carry (columnSum a L) L = carry (columnSum b W) W := by
  obtain ⟨hW, hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree n a b L W ha hb
  subst W
  exact FoldedDecimal.carry_congr_upto
    (columnSum a L) (columnSum b L) L hSame L (Nat.le_refl L)

private theorem three_times (s : Nat) (hpos : 0 < s) (hmax : s ≤ 3) :
    s = 1 ∨ s = 2 ∨ s = 3 := by omega

theorem canonical_rows :
    Canonical 10024700000000000000000000599474 dS 32 ∧
    Canonical 57524200000000000000000001341475 dQ 32 ∧
    Canonical 114938510000000000000000001584050 dU 33 ∧
    Canonical 165423610000000000000000017423461 dV 33 ∧
    Canonical 329748320000000000000000033748022 dR 33 ∧
    Canonical 550595650000000000000000057595945 dG 33 ∧
    Canonical 1100191400000000000000000114191000 dE 34 ∧
    Canonical 1102105510000000000000000156101011 dB 34 ∧
    Canonical 2203122020000000000000000311113022 dD 34 ∧
    Canonical 4406233150000000000000000513326044 dP 34 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 32, dS j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 32, dQ j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 33, dU j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 33, dV j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 33, dR j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 33, dG j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 34, dE j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 34, dB j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 34, dD j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 34, dP j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩

theorem numeric_steps :
    step 10024700000000000000000000599474 = 57524200000000000000000001341475 ∧
    step 57524200000000000000000001341475 = 114938510000000000000000001584050 ∧
    step 114938510000000000000000001584050 = 165423610000000000000000017423461 ∧
    step 165423610000000000000000017423461 = 329748320000000000000000033748022 ∧
    step 329748320000000000000000033748022 = 550595650000000000000000057595945 ∧
    step 550595650000000000000000057595945 = 1100191400000000000000000114191000 ∧
    step 1100191400000000000000000114191000 = 1102105510000000000000000156101011 ∧
    step 1102105510000000000000000156101011 = 2203122020000000000000000311113022 ∧
    step 2203122020000000000000000311113022 = 4406233150000000000000000513326044 := by
  decide

theorem folded_rows_and_carries :
    List.ofFn (fun i : Fin 32 => qS i.val) = [5, 7, 4, 11, 13, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 11, 4, 7, 5] ∧
    List.ofFn (fun i : Fin 33 => carry qS i.val) = [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 32 => qQ i.val) = [10, 14, 9, 3, 8, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 8, 3, 9, 14, 10] ∧
    List.ofFn (fun i : Fin 33 => carry qQ i.val) = [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 33 => qU i.val) = [1, 6, 4, 13, 11, 13, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 13, 11, 13, 4, 6, 1] ∧
    List.ofFn (fun i : Fin 34 => carry qU i.val) = [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 33 => qV i.val) = [2, 12, 9, 7, 4, 7, 13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 13, 7, 4, 7, 9, 12, 2] ∧
    List.ofFn (fun i : Fin 34 => carry qV i.val) = [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0] ∧
    List.ofFn (fun i : Fin 33 => qR i.val) = [5, 4, 9, 15, 8, 15, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, 15, 8, 15, 9, 4, 5] ∧
    List.ofFn (fun i : Fin 34 => carry qR i.val) = [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0] ∧
    List.ofFn (fun i : Fin 33 => qG i.val) = [10, 9, 9, 10, 18, 10, 13, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 13, 10, 18, 10, 9, 9, 10] ∧
    List.ofFn (fun i : Fin 34 => carry qG i.val) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    List.ofFn (fun i : Fin 34 => qE i.val) = [1, 1, 0, 1, 10, 10, 5, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 5, 10, 10, 1, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 35 => carry qE i.val) = [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 34 => qB i.val) = [2, 2, 0, 3, 1, 1, 11, 10, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 10, 11, 1, 1, 3, 0, 2, 2] ∧
    List.ofFn (fun i : Fin 35 => carry qB i.val) = [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 34 => qD i.val) = [4, 4, 0, 6, 2, 3, 3, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 3, 3, 2, 6, 0, 4, 4] ∧
    List.ofFn (fun i : Fin 35 => carry qD i.val) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 34 => qP i.val) = [8, 8, 0, 12, 4, 6, 6, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 2, 6, 6, 4, 12, 0, 8, 8] ∧
    List.ofFn (fun i : Fin 35 => carry qP i.val) = [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] := by
  decide

theorem complete_transition_maps :
    (∀ i, i < 32 → nextColumns qS 32 i = qQ i) ∧
    (∀ i, i < 33 → nextColumns qQ 32 i = qU i) ∧
    (∀ i, i < 33 → nextColumns qU 33 i = qV i) ∧
    (∀ i, i < 33 → nextColumns qV 33 i = qR i) ∧
    (∀ i, i < 33 → nextColumns qR 33 i = qG i) ∧
    (∀ i, i < 34 → nextColumns qG 33 i = qE i) ∧
    (∀ i, i < 34 → nextColumns qE 34 i = qB i) ∧
    (∀ i, i < 34 → nextColumns qB 34 i = qD i) ∧
    (∀ i, i < 34 → nextColumns qD 34 i = qP i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ j : Fin 32,
        nextColumns qS 32 j.val = qQ j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 33,
        nextColumns qQ 32 j.val = qU j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 33,
        nextColumns qU 33 j.val = qV j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 33,
        nextColumns qV 33 j.val = qR j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 33,
        nextColumns qR 33 j.val = qG j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 34,
        nextColumns qG 33 j.val = qE j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 34,
        nextColumns qE 34 j.val = qB j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 34,
        nextColumns qB 34 j.val = qD j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 34,
        nextColumns qD 34 j.val = qP j.val := by decide
    exact fun i hi => h ⟨i, hi⟩

theorem growth_bits :
    (carry qS 32 = 0 ∧ nextWidth qS 32 = 32) ∧
    (carry qQ 32 = 1 ∧ nextWidth qQ 32 = 33) ∧
    (carry qU 33 = 0 ∧ nextWidth qU 33 = 33) ∧
    (carry qV 33 = 0 ∧ nextWidth qV 33 = 33) ∧
    (carry qR 33 = 0 ∧ nextWidth qR 33 = 33) ∧
    (carry qG 33 = 1 ∧ nextWidth qG 33 = 34) ∧
    (carry qE 34 = 0 ∧ nextWidth qE 34 = 34) ∧
    (carry qB 34 = 0 ∧ nextWidth qB 34 = 34) ∧
    (carry qD 34 = 0 ∧ nextWidth qD 34 = 34) ∧
    (carry qP 34 = 0 ∧ nextWidth qP 34 = 34) := by
  decide

theorem local000_and_terminal_ports :
    qS 0 = 5 ∧ qS 1 = 7 ∧ qS 2 = 4 ∧
    qQ 0 = 10 ∧ qQ 1 = 14 ∧ qQ 2 = 9 ∧
    qU 0 = 1 ∧ qU 1 = 6 ∧ qU 2 = 4 ∧ qU 3 = 13 ∧ 9 ≤ qU 3 ∧
    qV 0 = 2 ∧ qV 1 = 12 ∧ qV 2 = 9 ∧
    qR 0 = 5 ∧ qR 1 = 4 ∧ qR 2 = 9 ∧
    qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧ qG 3 = 10 ∧
    carry qS 29 = 1 ∧ carry qQ 29 = 0 ∧
    carry qU 30 = 1 ∧ carry qV 30 = 0 ∧ carry qR 30 = 1 ∧
    carry qG 30 = 1 ∧ carry qG 31 = 1 ∧ carry qG 32 = 1 ∧
    qE 0 = 1 ∧ qE 1 = 1 ∧ qE 2 = 0 ∧
    qB 0 = 2 ∧ qB 1 = 2 ∧ qB 2 = 0 ∧
    qD 0 = 4 ∧ qD 1 = 4 ∧ qD 2 = 0 ∧ qD 2 ≤ 9 := by
  decide

theorem arithmetic_profile_ages108_117 :
    (10024700000000000000000000599474 % 9 = 7 ∧ 10024700000000000000000000599474 % 11 = 0 ∧
     10024700000000000000000000599474 % 99 = 88 ∧
     108 + 11 ≤ 4 * 32 ∧ 2 * 32 ≤ 108 + 7) ∧
    (57524200000000000000000001341475 % 9 = 5 ∧ 57524200000000000000000001341475 % 11 = 0 ∧
     57524200000000000000000001341475 % 99 = 77 ∧
     109 + 11 ≤ 4 * 32 ∧ 2 * 32 ≤ 109 + 7) ∧
    (114938510000000000000000001584050 % 9 = 1 ∧ 114938510000000000000000001584050 % 11 = 0 ∧
     114938510000000000000000001584050 % 99 = 55 ∧
     110 + 11 ≤ 4 * 33 ∧ 2 * 33 ≤ 110 + 7) ∧
    (165423610000000000000000017423461 % 9 = 2 ∧ 165423610000000000000000017423461 % 11 = 0 ∧
     165423610000000000000000017423461 % 99 = 11 ∧
     111 + 11 ≤ 4 * 33 ∧ 2 * 33 ≤ 111 + 7) ∧
    (329748320000000000000000033748022 % 9 = 4 ∧ 329748320000000000000000033748022 % 11 = 0 ∧
     329748320000000000000000033748022 % 99 = 22 ∧
     112 + 11 ≤ 4 * 33 ∧ 2 * 33 ≤ 112 + 7) ∧
    (550595650000000000000000057595945 % 9 = 8 ∧ 550595650000000000000000057595945 % 11 = 0 ∧
     550595650000000000000000057595945 % 99 = 44 ∧
     113 + 11 ≤ 4 * 33 ∧ 2 * 33 ≤ 113 + 7) ∧
    (1100191400000000000000000114191000 % 9 = 7 ∧ 1100191400000000000000000114191000 % 11 = 0 ∧
     1100191400000000000000000114191000 % 99 = 88 ∧
     114 + 11 ≤ 4 * 34 ∧ 2 * 34 ≤ 114 + 7) ∧
    (1102105510000000000000000156101011 % 9 = 5 ∧ 1102105510000000000000000156101011 % 11 = 0 ∧
     1102105510000000000000000156101011 % 99 = 77 ∧
     115 + 11 ≤ 4 * 34 ∧ 2 * 34 ≤ 115 + 7) ∧
    (2203122020000000000000000311113022 % 9 = 1 ∧ 2203122020000000000000000311113022 % 11 = 0 ∧
     2203122020000000000000000311113022 % 99 = 55 ∧
     116 + 11 ≤ 4 * 34 ∧ 2 * 34 ≤ 116 + 7) ∧
    (4406233150000000000000000513326044 % 9 = 2 ∧ 4406233150000000000000000513326044 % 11 = 0 ∧
     4406233150000000000000000513326044 % 99 = 11 ∧
     117 + 11 ≤ 4 * 34 ∧ 2 * 34 ≤ 117 + 7) := by
  decide

theorem complete_iterate_maps :
    ((iterPairs qU 33 3).1 = 33 ∧
     (∀ i, i < 33 → (iterPairs qU 33 3).2 i = qG i)) ∧
    ((iterPairs qG 33 2).1 = 34 ∧
     (∀ i, i < 34 → (iterPairs qG 33 2).2 i = qB i)) ∧
    ((iterPairs qG 33 3).1 = 34 ∧
     (∀ i, i < 34 → (iterPairs qG 33 3).2 i = qD i)) ∧
    ((iterPairs qS 32 8).1 = 34 ∧
     (∀ i, i < 34 → (iterPairs qS 32 8).2 i = qD i)) ∧
    ((iterPairs qS 32 9).1 = 34 ∧
     (∀ i, i < 34 → (iterPairs qS 32 9).2 i = qP i)) := by
  obtain ⟨hS, _, hU, _, _, hG, _, hB, hD, hP⟩ := canonical_rows
  exact ⟨exact_iterate_map 114938510000000000000000001584050 550595650000000000000000057595945 dU dG 33 33 3 hU hG (by decide),
    exact_iterate_map 550595650000000000000000057595945 1102105510000000000000000156101011 dG dB 33 34 2 hG hB (by decide),
    exact_iterate_map 550595650000000000000000057595945 2203122020000000000000000311113022 dG dD 33 34 3 hG hD (by decide),
    exact_iterate_map 10024700000000000000000000599474 2203122020000000000000000311113022 dS dD 32 34 8 hS hD (by decide),
    exact_iterate_map 10024700000000000000000000599474 4406233150000000000000000513326044 dS dP 32 34 9 hS hP (by decide)⟩

theorem raw_terminal100_conditions :
    Admissible 33 qG ∧ 3 ≤ 33 ∧
    qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧
    carry qG 33 = 1 ∧
    carry (nextColumns qG 33) 34 = 0 ∧
    carry (nextColumns (nextColumns qG 33) 34) 34 = 0 ∧
    nextColumns (nextColumns (nextColumns qG 33) 34) 34 2 = 0 ∧
    nextColumns (nextColumns (nextColumns qG 33) 34) 34 2 ≤ 9 := by
  obtain ⟨_, _, _, _, _, hGCan, _, _, _, _⟩ := canonical_rows
  have hMaps := complete_transition_maps
  have hG : carry qG 33 = 1 := by decide
  have hE : carry (nextColumns qG 33) 34 = 0 :=
    (FoldedDecimal.carry_congr_upto (nextColumns qG 33) qE 34
      hMaps.2.2.2.2.2.1 34 (Nat.le_refl 34)).trans (by decide : carry qE 34 = 0)
  have hTwo : iterPairs qG 33 2 =
      (34, nextColumns (nextColumns qG 33) 34) := by
    simp only [iterPairs, nextWidth, hG, Nat.one_ne_zero, if_false, hE, if_true]
  have hTwoMap : ∀ i, i < 34 →
      nextColumns (nextColumns qG 33) 34 i = qB i := by
    simpa only [hTwo] using complete_iterate_maps.2.1.2
  have hB : carry (nextColumns (nextColumns qG 33) 34) 34 = 0 :=
    (FoldedDecimal.carry_congr_upto
      (nextColumns (nextColumns qG 33) 34) qB 34 hTwoMap 34 (Nat.le_refl 34)).trans
      (by decide : carry qB 34 = 0)
  have hThree : iterPairs qG 33 3 =
      (34, nextColumns (nextColumns (nextColumns qG 33) 34) 34) := by
    simp only [iterPairs, nextWidth, hG, Nat.one_ne_zero, if_false, hE, hB, if_true]
  have hThreeMap : ∀ i, i < 34 →
      nextColumns (nextColumns (nextColumns qG 33) 34) 34 i = qD i := by
    simpa only [hThree] using complete_iterate_maps.2.2.1.2
  have hD : nextColumns (nextColumns (nextColumns qG 33) 34) 34 2 = 0 :=
    (hThreeMap 2 (by decide)).trans (by decide : qD 2 = 0)
  exact ⟨NormalizationBridge.canonical_admissible 550595650000000000000000057595945 dG 33 hGCan,
    by decide, by decide, by decide, by decide, hG, hE, hB, hD,
    hD.symm ▸ (by decide : 0 ≤ 9)⟩

theorem all_terminal_columns_low :
    (∀ i, i < 34 → qD i ≤ 6) ∧
    (∀ i, i < 34 → qD i ≤ 9) ∧
    BadWord 34 qD ∧
    (∀ i, i < 34 → (iterPairs qG 33 3).2 i ≤ 9) := by
  have h6 : ∀ i, i < 34 → qD i ≤ 6 := by
    have h : ∀ j : Fin 34, qD j.val ≤ 6 := by decide
    exact fun i hi => h ⟨i, hi⟩
  have h9 : ∀ i, i < 34 → qD i ≤ 9 :=
    fun i hi => Nat.le_trans (h6 i hi) (by decide)
  refine ⟨h6, h9, Or.inl h9, ?_⟩
  intro i hi
  rw [complete_iterate_maps.2.2.1.2 i hi]
  exact h9 i hi

theorem literal_later_nongrowth :
    ∀ s, 0 < s → s ≤ 3 → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 550595650000000000000000057595945 s) f K →
      carry (columnSum f K) K = 0 := by
  intro s hs hmax f K hf
  obtain ⟨_, _, _, _, _, _, hE, hB, hD, _⟩ := canonical_rows
  rcases three_times s hs hmax with h1 | h2 | h3
  · have hn : orbit 550595650000000000000000057595945 1 = 1100191400000000000000000114191000 := by decide
    rw [h1, hn] at hf
    exact (canonical_carry_matches 1100191400000000000000000114191000 f dE K 34 hf hE).trans
      (by decide : carry qE 34 = 0)
  · have hn : orbit 550595650000000000000000057595945 2 = 1102105510000000000000000156101011 := by decide
    rw [h2, hn] at hf
    exact (canonical_carry_matches 1102105510000000000000000156101011 f dB K 34 hf hB).trans
      (by decide : carry qB 34 = 0)
  · have hn : orbit 550595650000000000000000057595945 3 = 2203122020000000000000000311113022 := by decide
    rw [h3, hn] at hf
    exact (canonical_carry_matches 2203122020000000000000000311113022 f dD K 34 hf hD).trans
      (by decide : carry qD 34 = 0)

theorem matching_mod9_ages108_117 :
    10024700000000000000000000599474 % 9 = orbit 196 108 % 9 ∧
    57524200000000000000000001341475 % 9 = orbit 196 109 % 9 ∧
    114938510000000000000000001584050 % 9 = orbit 196 110 % 9 ∧
    165423610000000000000000017423461 % 9 = orbit 196 111 % 9 ∧
    329748320000000000000000033748022 % 9 = orbit 196 112 % 9 ∧
    550595650000000000000000057595945 % 9 = orbit 196 113 % 9 ∧
    1100191400000000000000000114191000 % 9 = orbit 196 114 % 9 ∧
    1102105510000000000000000156101011 % 9 = orbit 196 115 % 9 ∧
    2203122020000000000000000311113022 % 9 = orbit 196 116 % 9 ∧
    4406233150000000000000000513326044 % 9 = orbit 196 117 % 9 := by
  exact ⟨(by decide : 10024700000000000000000000599474 % 9 = mod9Phase 196 108).trans
      (orbit_mod9_phase 196 108).symm,
    (by decide : 57524200000000000000000001341475 % 9 = mod9Phase 196 109).trans
      (orbit_mod9_phase 196 109).symm,
    (by decide : 114938510000000000000000001584050 % 9 = mod9Phase 196 110).trans
      (orbit_mod9_phase 196 110).symm,
    (by decide : 165423610000000000000000017423461 % 9 = mod9Phase 196 111).trans
      (orbit_mod9_phase 196 111).symm,
    (by decide : 329748320000000000000000033748022 % 9 = mod9Phase 196 112).trans
      (orbit_mod9_phase 196 112).symm,
    (by decide : 550595650000000000000000057595945 % 9 = mod9Phase 196 113).trans
      (orbit_mod9_phase 196 113).symm,
    (by decide : 1100191400000000000000000114191000 % 9 = mod9Phase 196 114).trans
      (orbit_mod9_phase 196 114).symm,
    (by decide : 1102105510000000000000000156101011 % 9 = mod9Phase 196 115).trans
      (orbit_mod9_phase 196 115).symm,
    (by decide : 2203122020000000000000000311113022 % 9 = mod9Phase 196 116).trans
      (orbit_mod9_phase 196 116).symm,
    (by decide : 4406233150000000000000000513326044 % 9 = mod9Phase 196 117).trans
      (orbit_mod9_phase 196 117).symm⟩

theorem matching_mod99_ages108_117 :
    10024700000000000000000000599474 % 99 = orbit 196 108 % 99 ∧
    57524200000000000000000001341475 % 99 = orbit 196 109 % 99 ∧
    114938510000000000000000001584050 % 99 = orbit 196 110 % 99 ∧
    165423610000000000000000017423461 % 99 = orbit 196 111 % 99 ∧
    329748320000000000000000033748022 % 99 = orbit 196 112 % 99 ∧
    550595650000000000000000057595945 % 99 = orbit 196 113 % 99 ∧
    1100191400000000000000000114191000 % 99 = orbit 196 114 % 99 ∧
    1102105510000000000000000156101011 % 99 = orbit 196 115 % 99 ∧
    2203122020000000000000000311113022 % 99 = orbit 196 116 % 99 ∧
    4406233150000000000000000513326044 % 99 = orbit 196 117 % 99 := by
  obtain ⟨h108, h109, h110, h111, h112, h113, h114, h115, h116, h117⟩ := matching_mod9_ages108_117
  exact ⟨same_mod99 10024700000000000000000000599474 (orbit 196 108) h108 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 108 (by decide) (by decide)),
    same_mod99 57524200000000000000000001341475 (orbit 196 109) h109 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 109 (by decide) (by decide)),
    same_mod99 114938510000000000000000001584050 (orbit 196 110) h110 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 110 (by decide) (by decide)),
    same_mod99 165423610000000000000000017423461 (orbit 196 111) h111 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 111 (by decide) (by decide)),
    same_mod99 329748320000000000000000033748022 (orbit 196 112) h112 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 112 (by decide) (by decide)),
    same_mod99 550595650000000000000000057595945 (orbit 196 113) h113 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 113 (by decide) (by decide)),
    same_mod99 1100191400000000000000000114191000 (orbit 196 114) h114 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 114 (by decide) (by decide)),
    same_mod99 1102105510000000000000000156101011 (orbit 196 115) h115 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 115 (by decide) (by decide)),
    same_mod99 2203122020000000000000000311113022 (orbit 196 116) h116 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 116 (by decide) (by decide)),
    same_mod99 4406233150000000000000000513326044 (orbit 196 117) h117 (by decide)
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 117 (by decide) (by decide))⟩

theorem first_palindrome_at_nine :
    (∀ k, k ≤ 8 → ¬ Palindrome (orbit 10024700000000000000000000599474 k)) ∧
    Palindrome (orbit 10024700000000000000000000599474 9) ∧
    orbit 10024700000000000000000000599474 8 = 2203122020000000000000000311113022 ∧
    orbit 10024700000000000000000000599474 9 = 4406233150000000000000000513326044 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro k hk
  have h : ∀ j : Fin 9, ¬ Palindrome (orbit 10024700000000000000000000599474 j.val) := by decide
  exact h ⟨k, Nat.lt_succ_of_le hk⟩

#print axioms canonical_rows
#print axioms numeric_steps
#print axioms folded_rows_and_carries
#print axioms complete_transition_maps
#print axioms growth_bits
#print axioms local000_and_terminal_ports
#print axioms arithmetic_profile_ages108_117
#print axioms complete_iterate_maps
#print axioms raw_terminal100_conditions
#print axioms all_terminal_columns_low
#print axioms literal_later_nongrowth
#print axioms matching_mod9_ages108_117
#print axioms matching_mod99_ages108_117
#print axioms first_palindrome_at_nine

end P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness
