import P196.Boundaries.UniformCaps.UniformCapAccounting.AutomaticWidth
import P196.Boundaries.UniformCaps.UniformCapGluing.RightTerminalSuffix

set_option warningAsError true

/-!
A three-cell obstruction for the original uniform-six right cap at rotation0.
The charge and terminal classifications are imported. The three resulting
literal words are tested only through their actual first five full windows;
no prefix-graph certificate, new graph, or shorter-period premise is used.
This file is a source proposal until strict compilation and replay succeed.
-/
namespace N76RightWidthThree

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76RightTerminalSuffix
open N76LiteralBridge Agent2Exterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Identify the existing charge interface with the original 228 cap edges. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep, value_eq, carry_eq, digit_eq,
    Nat.mod_eq_of_lt ht, sixValue_mod228] using h t ht

private theorem list_of_length_three (W : List Nat) (hw : W.length = 3) :
    ∃ a b c, W = [a,b,c] := by
  cases W with
  | nil => simp at hw
  | cons a A =>
    cases A with
    | nil => simp at hw
    | cons b B =>
      cases B with
      | nil => simp at hw
      | cons c C =>
        have hc : C.length = 0 := by
          simp only [List.length_cons] at hw
          omega
        have hC : C = [] := List.length_eq_zero_iff.mp hc
        subst C
        exact ⟨a,b,c,rfl⟩

/-- Root charge3 and the imported suffix alphabet leave three exact words. -/
private theorem root_options (R : Nat → List Nat) (h : Right228 R 0)
    (hw : (R 0).length = 3) :
    R 0 = [0,1,4] ∨ R 0 = [11,1,4] ∨ R 0 = [9,10,4] := by
  obtain ⟨a,b,c,hr⟩ := list_of_length_three (R 0) hw
  have hc := (right228_root_terminal_four R 0 h [a,b] c hr).1
  subst c
  have hb := right228_root_penultimate_options R 0 h [a] b 4 hr
  have ha : a ≤ 18 := (h 0 (by decide)).1 a (by simp [hr])
  have hreturn := returning_right R h
  have hwidth := returning_right_constant_width 0 R hreturn
  have hcharge := returning_right_root_charge (0 : Fin 6) R hwidth hreturn
  rw [hr] at hcharge
  simp [alternatingSum,rightRootResidue] at hcharge
  rcases hb with hb | hb
  · subst b
    have ha0 : a = 0 ∨ a = 11 := by omega
    rcases ha0 with ha0 | ha11
    · subst a
      exact Or.inl hr
    · subst a
      exact Or.inr (Or.inl hr)
  · subst b
    have ha9 : a = 9 := by omega
    subst a
    exact Or.inr (Or.inr hr)

private def phaseFrame (t : Nat) : CapFrame :=
  rightFrame (tableFrame (t%76)) (sixCarry 0 t) (sixDigit 0 t)
    (sixValue 0 ((t+1)%228))

private def collar (t : Nat) : List Nat :=
  [sixValue 0 t,sixValue 0 t]

/-- Cancel only the literal stationary target borders after a full window. -/
private theorem force_next (R : Nat → List Nat) (h : Right228 R 0)
    (t : Nat) (ht : t < 228) (A B : List Nat) (hA : R t = A)
    (hleft : (phaseFrame t).targetLeft = [])
    (hwindow : frameWindow (phaseFrame t) (collar t ++ A) =
      (collar ((t+1)%228) ++ B) ++ (phaseFrame t).targetRight) :
    R ((t+1)%228) = B := by
  have hw : frameWindow (phaseFrame t) (collar t ++ R t) =
      (phaseFrame t).targetLeft ++
        ((collar ((t+1)%228) ++ R ((t+1)%228)) ++
          (phaseFrame t).targetRight) := by
    simpa only [phaseFrame,collar,List.append_assoc] using (h t ht).2.2.1
  rw [hA,hleft,List.nil_append] at hw
  have he := hw.symm.trans hwindow
  exact (List.append_right_inj (collar ((t+1)%228))).mp
    ((List.append_left_inj (phaseFrame t).targetRight).mp he)

/-- The actual phase4 right border is5. A full raw last cell10 contradicts it. -/
private theorem phase4_last_conflict (R : Nat → List Nat) (h : Right228 R 0)
    (A : List Nat) (hA : R 4 = A)
    (hraw : (frameWindow (phaseFrame 4) (collar 4 ++ A)).getLastD 0 = 10) :
    False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change (frameWindow (phaseFrame 4) (collar 4 ++ A)).getLastD 0 =
    (([10,10] ++ R 5) ++ [5]).getLastD 0 at he
  rw [hraw,List.getLastD_concat] at he
  omega

private theorem root014_conflict (R : Nat → List Nat) (h : Right228 R 0)
    (h0 : R 0 = [0,1,4]) : False := by
  have h1 : R 1 = [2,1,5] :=
    force_next R h 0 (by decide) [0,1,4] [2,1,5] h0 (by rfl) (by rfl)
  have h2 : R 2 = [4,2,10] :=
    force_next R h 1 (by decide) [2,1,5] [4,2,10] h1 (by rfl) (by rfl)
  have h3 : R 3 = [12,6,3] :=
    force_next R h 2 (by decide) [4,2,10] [12,6,3] h2 (by rfl) (by rfl)
  have h4 : R 4 = [5,13,6] :=
    force_next R h 3 (by decide) [12,6,3] [5,13,6] h3 (by rfl) (by rfl)
  exact phase4_last_conflict R h [5,13,6] h4 (by rfl)

private theorem root1114_conflict (R : Nat → List Nat) (h : Right228 R 0)
    (h0 : R 0 = [11,1,4]) : False := by
  have h1 : R 1 = [4,3,5] :=
    force_next R h 0 (by decide) [11,1,4] [4,3,5] h0 (by rfl) (by rfl)
  have h2 : R 2 = [8,6,10] :=
    force_next R h 1 (by decide) [4,3,5] [8,6,10] h1 (by rfl) (by rfl)
  have h3 : R 3 = [16,14,7] :=
    force_next R h 2 (by decide) [8,6,10] [16,14,7] h2 (by rfl) (by rfl)
  have h4 : R 4 = [14,9,15] :=
    force_next R h 3 (by decide) [16,14,7] [14,9,15] h3 (by rfl) (by rfl)
  exact phase4_last_conflict R h [14,9,15] h4 (by rfl)

private theorem root9104_conflict (R : Nat → List Nat) (h : Right228 R 0)
    (h0 : R 0 = [9,10,4]) : False := by
  have h1 : R 1 = [12,0,5] :=
    force_next R h 0 (by decide) [9,10,4] [12,0,5] h0 (by rfl) (by rfl)
  have hw := (h 1 (by decide)).2.2.1
  rw [h1] at hw
  have he := congrArg (fun W : List Nat => W.getD 1 0) hw
  change 9 = 8 at he
  omega

/-- No actual rotation0 right cap has three free cells at the root. -/
theorem right228_root_width_ne_three (R : Nat → List Nat) (h : Right228 R 0) :
    (R 0).length ≠ 3 := by
  intro hw
  rcases root_options R h hw with h0 | h0 | h0
  · exact root014_conflict R h h0
  · exact root1114_conflict R h h0
  · exact root9104_conflict R h h0

/-- A width3 assumption at any one original phase also contradicts acceptance.
The all-phase width equality is imported from the full actual edges. -/
theorem right228_phase_width_ne_three (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) : (R t).length ≠ 3 := by
  intro hw
  have hwidth := returning_right_constant_width 0 R (returning_right R h)
  exact right228_root_width_ne_three R h
    ((hwidth t.val t.isLt).symm.trans hw)

/-- The empty root has charge0 rather than10; a singleton is[4], with
charge4 rather than3; the terminal pairs[1,4] and[10,4] have charges8 and6
rather than10. Together with the width3 obstruction this forces width4. -/
theorem right228_root_width_ge_four (R : Nat → List Nat) (h : Right228 R 0) :
    4 ≤ (R 0).length := by
  by_cases hsmall : 4 ≤ (R 0).length
  · exact hsmall
  apply False.elim
  have hne := right228_root_width_ne_three R h
  have hle : (R 0).length ≤ 2 := by omega
  have hreturn := returning_right R h
  have hwidth := returning_right_constant_width 0 R hreturn
  have hcharge := returning_right_root_charge (0 : Fin 6) R hwidth hreturn
  cases hr : R 0 with
  | nil =>
    rw [hr] at hcharge
    simp [alternatingSum,rightRootResidue] at hcharge
  | cons a A =>
    cases A with
    | nil =>
      have ha := (right228_root_terminal_four R 0 h [] a hr).1
      subst a
      rw [hr] at hcharge
      simp [alternatingSum,rightRootResidue] at hcharge
    | cons b B =>
      have hBlen : B.length = 0 := by
        simp only [hr,List.length_cons] at hle
        omega
      have hB : B = [] := List.length_eq_zero_iff.mp hBlen
      subst B
      have hb := (right228_root_terminal_four R 0 h [a] b hr).1
      subst b
      have ha := right228_root_penultimate_options R 0 h [] a 4 hr
      rcases ha with ha | ha
      · subst a
        rw [hr] at hcharge
        simp [alternatingSum,rightRootResidue] at hcharge
      · subst a
        rw [hr] at hcharge
        simp [alternatingSum,rightRootResidue] at hcharge

/-- Every original phase has at least four free cells. No uniform-width
premise or global prefix-rank certificate is added. -/
theorem right228_phase_width_ge_four (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) : 4 ≤ (R t).length := by
  have hwidth := returning_right_constant_width 0 R (returning_right R h)
  rw [hwidth t.val t.isLt]
  exact right228_root_width_ge_four R h

#print axioms right228_root_width_ne_three
#print axioms right228_phase_width_ne_three
#print axioms right228_root_width_ge_four
#print axioms right228_phase_width_ge_four

end N76RightWidthThree
