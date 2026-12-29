import P196.Direct196Nongrowth.Earlier000ModularPhysicalWitness
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The literal 1003069474 history extends the saved [5,7,4] inverse family
through local000 and the full terminal100 raw conditions. Its terminal
third coefficient is 1. All nine rows are nonpalindromic, are divisible
by11, and have the same mod9 phases and numeric196 width inequalities
as ages18..26. No row is identified with the actual196 orbit.

The old 1449702034 fixture fails the new terminal third condition:
its terminal coefficient after the same three-step suffix is 18.

All closed arithmetic uses kernel-reduced decide. Reused modular phases,
numeric representation, and canonical uniqueness are explicit imports.
No actual196 branch is eliminated and P196 remains unresolved.
-/
namespace P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

abbrev digitsOf (n i : Nat) : Nat :=
  P196.Direct196Nongrowth.Earlier000ModularPhysicalWitness.digitsOf n i
abbrev dS : Nat → Nat := digitsOf 1003069474
abbrev qS : Nat → Nat := columnSum dS 10
abbrev dQ : Nat → Nat := digitsOf 5752672475
abbrev qQ : Nat → Nat := columnSum dQ 10
abbrev dU : Nat → Nat := digitsOf 11495435050
abbrev qU : Nat → Nat := columnSum dU 11
abbrev dV : Nat → Nat := digitsOf 16548894461
abbrev qV : Nat → Nat := columnSum dV 11
abbrev dR : Nat → Nat := digitsOf 32998779022
abbrev qR : Nat → Nat := columnSum dR 11
abbrev dG : Nat → Nat := digitsOf 55096568945
abbrev qG : Nat → Nat := columnSum dG 11
abbrev dE : Nat → Nat := digitsOf 110083138000
abbrev qE : Nat → Nat := columnSum dE 12
abbrev dB : Nat → Nat := digitsOf 110914518011
abbrev qB : Nat → Nat := columnSum dB 12
abbrev dD : Nat → Nat := digitsOf 221729937022
abbrev qD : Nat → Nat := columnSum dD 12

private theorem phase_step (t : Nat) :
    orbit 196 (t + 1) % 9 = (2 * (orbit 196 t % 9)) % 9 := by
  change step (orbit 196 t) % 9 = (2 * (orbit 196 t % 9)) % 9
  simpa only [Nat.mul_mod, Nat.mod_mod] using step_mod9 (orbit 196 t)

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

theorem canonical_rows_1003069474 :
    Canonical 1003069474 dS 10 ∧
    Canonical 5752672475 dQ 10 ∧
    Canonical 11495435050 dU 11 ∧
    Canonical 16548894461 dV 11 ∧
    Canonical 32998779022 dR 11 ∧
    Canonical 55096568945 dG 11 ∧
    Canonical 110083138000 dE 12 ∧
    Canonical 110914518011 dB 12 ∧
    Canonical 221729937022 dD 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 12, dE j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 12, dB j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 12, dD j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩

theorem steps_1003069474 :
    step 1003069474 = 5752672475 ∧
    step 5752672475 = 11495435050 ∧
    step 11495435050 = 16548894461 ∧
    step 16548894461 = 32998779022 ∧
    step 32998779022 = 55096568945 ∧
    step 55096568945 = 110083138000 ∧
    step 110083138000 = 110914518011 ∧
    step 110914518011 = 221729937022 := by
  decide

theorem folded_rows_and_carries_1003069474 :
    List.ofFn (fun i : Fin 10 => qS i.val) = [5, 7, 4, 12, 6, 6, 12, 4, 7, 5] ∧
    List.ofFn (fun i : Fin 11 => carry qS i.val) = [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 10 => qQ i.val) = [10, 14, 9, 4, 13, 13, 4, 9, 14, 10] ∧
    List.ofFn (fun i : Fin 11 => carry qQ i.val) = [0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 11 => qU i.val) = [1, 6, 4, 14, 8, 8, 8, 14, 4, 6, 1] ∧
    List.ofFn (fun i : Fin 12 => carry qU i.val) = [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 11 => qV i.val) = [2, 12, 9, 8, 17, 16, 17, 8, 9, 12, 2] ∧
    List.ofFn (fun i : Fin 12 => carry qV i.val) = [0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0] ∧
    List.ofFn (fun i : Fin 11 => qR i.val) = [5, 4, 9, 18, 15, 14, 15, 18, 9, 4, 5] ∧
    List.ofFn (fun i : Fin 12 => carry qR i.val) = [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] ∧
    List.ofFn (fun i : Fin 11 => qG i.val) = [10, 9, 9, 17, 12, 10, 12, 17, 9, 9, 10] ∧
    List.ofFn (fun i : Fin 12 => carry qG i.val) = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    List.ofFn (fun i : Fin 12 => qE i.val) = [1, 1, 0, 8, 11, 4, 4, 11, 8, 0, 1, 1] ∧
    List.ofFn (fun i : Fin 13 => carry qE i.val) = [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 12 => qB i.val) = [2, 2, 0, 17, 2, 9, 9, 2, 17, 0, 2, 2] ∧
    List.ofFn (fun i : Fin 13 => carry qB i.val) = [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0] ∧
    List.ofFn (fun i : Fin 12 => qD i.val) = [4, 4, 1, 14, 5, 18, 18, 5, 14, 1, 4, 4] ∧
    List.ofFn (fun i : Fin 13 => carry qD i.val) = [0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0] := by
  decide

theorem transition_maps_1003069474 :
    (∀ i, i < 10 → nextColumns qS 10 i = qQ i) ∧
    (∀ i, i < 11 → nextColumns qQ 10 i = qU i) ∧
    (∀ i, i < 11 → nextColumns qU 11 i = qV i) ∧
    (∀ i, i < 11 → nextColumns qV 11 i = qR i) ∧
    (∀ i, i < 11 → nextColumns qR 11 i = qG i) ∧
    (∀ i, i < 12 → nextColumns qG 11 i = qE i) ∧
    (∀ i, i < 12 → nextColumns qE 12 i = qB i) ∧
    (∀ i, i < 12 → nextColumns qB 12 i = qD i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · have h : ∀ j : Fin 12,
        nextColumns qG 11 j.val = qE j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 12,
        nextColumns qE 12 j.val = qB j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 12,
        nextColumns qB 12 j.val = qD j.val := by decide
    exact fun i hi => h ⟨i, hi⟩

theorem growth_bits_1003069474 :
    (carry qS 10 = 0 ∧ nextWidth qS 10 = 10) ∧
    (carry qQ 10 = 1 ∧ nextWidth qQ 10 = 11) ∧
    (carry qU 11 = 0 ∧ nextWidth qU 11 = 11) ∧
    (carry qV 11 = 0 ∧ nextWidth qV 11 = 11) ∧
    (carry qR 11 = 0 ∧ nextWidth qR 11 = 11) ∧
    (carry qG 11 = 1 ∧ nextWidth qG 11 = 12) ∧
    (carry qE 12 = 0 ∧ nextWidth qE 12 = 12) ∧
    (carry qB 12 = 0 ∧ nextWidth qB 12 = 12) ∧
    (carry qD 12 = 0 ∧ nextWidth qD 12 = 12) := by
  decide

theorem local_and_terminal_ports_1003069474 :
    qS 0 = 5 ∧ qS 1 = 7 ∧ qS 2 = 4 ∧
    qQ 0 = 10 ∧ qQ 1 = 14 ∧ qQ 2 = 9 ∧
    qU 0 = 1 ∧ qU 1 = 6 ∧ qU 2 = 4 ∧ qU 3 = 14 ∧ 9 ≤ qU 3 ∧
    qV 0 = 2 ∧ qV 1 = 12 ∧ qV 2 = 9 ∧
    qR 0 = 5 ∧ qR 1 = 4 ∧ qR 2 = 9 ∧
    qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧ qG 3 = 17 ∧
    carry qS 7 = 1 ∧ carry qQ 7 = 0 ∧
    carry qU 8 = 1 ∧ carry qV 8 = 0 ∧ carry qR 8 = 1 ∧
    carry qG 8 = 1 ∧ carry qG 9 = 1 ∧ carry qG 10 = 1 ∧
    qE 0 = 1 ∧ qE 1 = 1 ∧ qE 2 = 0 ∧
    qB 0 = 2 ∧ qB 1 = 2 ∧ qB 2 = 0 ∧
    qD 0 = 4 ∧ qD 1 = 4 ∧ qD 2 = 1 ∧ qD 2 ≤ 9 := by
  decide

theorem arithmetic_profile_1003069474 :
    (1003069474 % 9 = 7 ∧ 1003069474 % 11 = 0 ∧
     18 + 11 ≤ 4 * 10 ∧ 2 * 10 ≤ 18 + 7) ∧
    (5752672475 % 9 = 5 ∧ 5752672475 % 11 = 0 ∧
     19 + 11 ≤ 4 * 10 ∧ 2 * 10 ≤ 19 + 7) ∧
    (11495435050 % 9 = 1 ∧ 11495435050 % 11 = 0 ∧
     20 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 20 + 7) ∧
    (16548894461 % 9 = 2 ∧ 16548894461 % 11 = 0 ∧
     21 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 21 + 7) ∧
    (32998779022 % 9 = 4 ∧ 32998779022 % 11 = 0 ∧
     22 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 22 + 7) ∧
    (55096568945 % 9 = 8 ∧ 55096568945 % 11 = 0 ∧
     23 + 11 ≤ 4 * 11 ∧ 2 * 11 ≤ 23 + 7) ∧
    (110083138000 % 9 = 7 ∧ 110083138000 % 11 = 0 ∧
     24 + 11 ≤ 4 * 12 ∧ 2 * 12 ≤ 24 + 7) ∧
    (110914518011 % 9 = 5 ∧ 110914518011 % 11 = 0 ∧
     25 + 11 ≤ 4 * 12 ∧ 2 * 12 ≤ 25 + 7) ∧
    (221729937022 % 9 = 1 ∧ 221729937022 % 11 = 0 ∧
     26 + 11 ≤ 4 * 12 ∧ 2 * 12 ≤ 26 + 7) := by
  decide

theorem complete_iterate_maps_1003069474 :
    ((iterPairs qU 11 3).1 = 11 ∧
     (∀ i, i < 11 → (iterPairs qU 11 3).2 i = qG i)) ∧
    ((iterPairs qG 11 2).1 = 12 ∧
     (∀ i, i < 12 → (iterPairs qG 11 2).2 i = qB i)) ∧
    ((iterPairs qG 11 3).1 = 12 ∧
     (∀ i, i < 12 → (iterPairs qG 11 3).2 i = qD i)) := by
  obtain ⟨_, _, hU, _, _, hG, _, hB, hD⟩ := canonical_rows_1003069474
  exact ⟨exact_iterate_map 11495435050 55096568945 dU dG 11 11 3 hU hG (by decide),
    exact_iterate_map 55096568945 110914518011 dG dB 11 12 2 hG hB (by decide),
    exact_iterate_map 55096568945 221729937022 dG dD 11 12 3 hG hD (by decide)⟩

theorem raw_terminal100_conditions_1003069474 :
    Admissible 11 qG ∧ 3 ≤ 11 ∧
    qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧
    carry qG 11 = 1 ∧
    carry (nextColumns qG 11) 12 = 0 ∧
    carry (nextColumns (nextColumns qG 11) 12) 12 = 0 ∧
    nextColumns (nextColumns (nextColumns qG 11) 12) 12 2 = 1 ∧
    nextColumns (nextColumns (nextColumns qG 11) 12) 12 2 ≤ 9 := by
  obtain ⟨_, _, _, _, _, hGCan, _, _, _⟩ := canonical_rows_1003069474
  have hMaps := transition_maps_1003069474
  have hG : carry qG 11 = 1 := by decide
  have hE : carry (nextColumns qG 11) 12 = 0 :=
    (FoldedDecimal.carry_congr_upto (nextColumns qG 11) qE 12
      hMaps.2.2.2.2.2.1 12 (Nat.le_refl 12)).trans (by decide : carry qE 12 = 0)
  have hTwo : iterPairs qG 11 2 =
      (12, nextColumns (nextColumns qG 11) 12) := by
    simp only [iterPairs, nextWidth, hG, Nat.one_ne_zero, if_false, hE, if_true]
  have hTwoMap : ∀ i, i < 12 →
      nextColumns (nextColumns qG 11) 12 i = qB i := by
    simpa only [hTwo] using complete_iterate_maps_1003069474.2.1.2
  have hB : carry (nextColumns (nextColumns qG 11) 12) 12 = 0 :=
    (FoldedDecimal.carry_congr_upto
      (nextColumns (nextColumns qG 11) 12) qB 12 hTwoMap 12 (Nat.le_refl 12)).trans
      (by decide : carry qB 12 = 0)
  have hThree : iterPairs qG 11 3 =
      (12, nextColumns (nextColumns (nextColumns qG 11) 12) 12) := by
    simp only [iterPairs, nextWidth, hG, Nat.one_ne_zero, if_false, hE, hB, if_true]
  have hThreeMap : ∀ i, i < 12 →
      nextColumns (nextColumns (nextColumns qG 11) 12) 12 i = qD i := by
    simpa only [hThree] using complete_iterate_maps_1003069474.2.2.2
  have hD : nextColumns (nextColumns (nextColumns qG 11) 12) 12 2 = 1 :=
    (hThreeMap 2 (by decide)).trans (by decide : qD 2 = 1)
  exact ⟨NormalizationBridge.canonical_admissible 55096568945 dG 11 hGCan,
    by decide, by decide, by decide, by decide, hG, hE, hB, hD,
    hD.symm ▸ (by decide : 1 ≤ 9)⟩

theorem literal_later_nongrowth_1003069474 :
    ∀ s, 0 < s → s ≤ 3 → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 55096568945 s) f K →
      carry (columnSum f K) K = 0 := by
  intro s hs hmax f K hf
  obtain ⟨_, _, _, _, _, _, hE, hB, hD⟩ := canonical_rows_1003069474
  rcases three_times s hs hmax with h1 | h2 | h3
  · have hn : orbit 55096568945 1 = 110083138000 := by decide
    rw [h1, hn] at hf
    exact (canonical_carry_matches 110083138000 f dE K 12 hf hE).trans
      (by decide : carry qE 12 = 0)
  · have hn : orbit 55096568945 2 = 110914518011 := by decide
    rw [h2, hn] at hf
    exact (canonical_carry_matches 110914518011 f dB K 12 hf hB).trans
      (by decide : carry qB 12 = 0)
  · have hn : orbit 55096568945 3 = 221729937022 := by decide
    rw [h3, hn] at hf
    exact (canonical_carry_matches 221729937022 f dD K 12 hf hD).trans
      (by decide : carry qD 12 = 0)

theorem matching_mod9_ages18_26_1003069474 :
    1003069474 % 9 = orbit 196 18 % 9 ∧
    5752672475 % 9 = orbit 196 19 % 9 ∧
    11495435050 % 9 = orbit 196 20 % 9 ∧
    16548894461 % 9 = orbit 196 21 % 9 ∧
    32998779022 % 9 = orbit 196 22 % 9 ∧
    55096568945 % 9 = orbit 196 23 % 9 ∧
    110083138000 % 9 = orbit 196 24 % 9 ∧
    110914518011 % 9 = orbit 196 25 % 9 ∧
    221729937022 % 9 = orbit 196 26 % 9 := by
  obtain ⟨h18, h19, h20, h21, h22, h23⟩ :=
    P196.Direct196Nongrowth.Earlier000ModularPhysicalWitness.matching_mod9_ages18_23_1449702034
  have h23' : orbit 196 23 % 9 = 8 :=
    h23.symm.trans (by decide : 55017170945 % 9 = 8)
  have h24 : orbit 196 24 % 9 = 7 := by
    simpa only [h23'] using phase_step 23
  have h25 : orbit 196 25 % 9 = 5 := by
    simpa only [h24] using phase_step 24
  have h26 : orbit 196 26 % 9 = 1 := by
    simpa only [h25] using phase_step 25
  exact ⟨(by decide : 1003069474 % 9 = 1449702034 % 9).trans h18,
    (by decide : 5752672475 % 9 = 5751781475 % 9).trans h19,
    (by decide : 11495435050 % 9 = 11493653050 % 9).trans h20,
    (by decide : 16548894461 % 9 = 16529292461 % 9).trans h21,
    (by decide : 32998779022 % 9 = 32958585022 % 9).trans h22,
    (by decide : 55096568945 % 9 = 55017170945 % 9).trans h23,
    (by decide : 110083138000 % 9 = 7).trans h24.symm,
    (by decide : 110914518011 % 9 = 5).trans h25.symm,
    (by decide : 221729937022 % 9 = 1).trans h26.symm⟩

theorem no_palindrome_through_eight_1003069474 :
    ∀ k, k ≤ 8 → ¬ Palindrome (orbit 1003069474 k) := by
  intro k hk
  have h : ∀ j : Fin 9, ¬ Palindrome (orbit 1003069474 j.val) := by decide
  have hk9 : k < 9 := Nat.lt_succ_of_le hk
  exact h ⟨k, hk9⟩

theorem old_seed_terminal_obstruction :
    step 109924342000 = 110167771901 ∧
    step 110167771901 = 219345532912 ∧
    carry (columnSum (digitsOf 109924342000) 12) 12 = 0 ∧
    carry (columnSum (digitsOf 110167771901) 12) 12 = 0 ∧
    columnSum (digitsOf 219345532912) 12 2 = 18 ∧
    ¬ columnSum (digitsOf 219345532912) 12 2 ≤ 9 := by
  decide

#print axioms canonical_rows_1003069474
#print axioms steps_1003069474
#print axioms folded_rows_and_carries_1003069474
#print axioms transition_maps_1003069474
#print axioms growth_bits_1003069474
#print axioms local_and_terminal_ports_1003069474
#print axioms arithmetic_profile_1003069474
#print axioms complete_iterate_maps_1003069474
#print axioms raw_terminal100_conditions_1003069474
#print axioms literal_later_nongrowth_1003069474
#print axioms matching_mod9_ages18_26_1003069474
#print axioms no_palindrome_through_eight_1003069474
#print axioms old_seed_terminal_obstruction

end P196.Direct196Nongrowth.Earlier000Terminal100ModularPhysicalWitness
