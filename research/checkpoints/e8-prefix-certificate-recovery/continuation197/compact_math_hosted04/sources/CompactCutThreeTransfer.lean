import CompactCutRotation
import CompactThreeCheck

/-! Pending three-lap transfer through the original donor cuts.
No compiler or kernel has run on this source. No positive witness is supplied. -/
namespace Rec0Rotation.CompactCutThreeTransfer
open Rec0Rotation.CompactCutRotation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem threeCheck_iff (u : Nat) (C : List Nat) :
    compactThreeCheck u C = true ↔
      flaggedRun u 80 (flaggedRun u 80 (flaggedRun u 80 (C, true))) =
        (C, true) := by
  let r0 := compactRun u C 80
  let r1 := compactRun u r0.1 80
  let r2 := compactRun u r1.1 80
  change
    (r0.2 && r1.2 && r2.2 && decide (r2.1 = C)) = true ↔
      (r2.1, ((true && r0.2) && r1.2) && r2.2) = (C, true)
  simp only [Bool.true_and, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2, he⟩
    exact ⟨he, h0, h1, h2⟩
  · rintro ⟨he, h0, h1, h2⟩
    exact ⟨h0, h1, h2, he⟩

private theorem transfer (u v n : Nat) (hn : n ≤ 80)
    (he : ∀ x : List Nat × Bool,
      flaggedRun v 80 (flaggedRun u n x) =
        flaggedRun u n (flaggedRun u 80 x))
    (C : List Nat) (h : compactThreeCheck u C = true) :
    compactThreeCheck v (compactRun u C n).1 = true := by
  let D := (compactRun u C n).1
  have h80 : (compactRun u C 80).2 = true := by
    have hh := h
    unfold compactThreeCheck at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
    exact hh.1
  have hntrue : (compactRun u C n).2 = true :=
    (compactRun_snd u C n).mpr
      (fun j hj => (compactRun_snd u C 80).mp h80 j (by omega))
  have hp : flaggedRun u n (C, true) = (D, true) := by
    simp only [flaggedRun, Bool.true_and, hntrue, D]
  have hc := (threeCheck_iff u C).mp h
  apply (threeCheck_iff v D).mpr
  calc
    flaggedRun v 80 (flaggedRun v 80 (flaggedRun v 80 (D, true))) =
        flaggedRun v 80 (flaggedRun v 80
          (flaggedRun v 80 (flaggedRun u n (C, true)))) := by rw [hp]
    _ = flaggedRun u n
        (flaggedRun u 80 (flaggedRun u 80 (flaggedRun u 80 (C, true)))) := by
      rw [he (C, true), he (flaggedRun u 80 (C, true)),
        he (flaggedRun u 80 (flaggedRun u 80 (C, true)))]
    _ = flaggedRun u n (C, true) := congrArg (flaggedRun u n) hc
    _ = (D, true) := hp

/-- Transfer through the actual s(u)-step intermediate core. -/
theorem compactThreeCheck_zero_to_cut (u : Fin 20) (C : List Nat)
    (h : compactThreeCheck 0 C = true) :
    compactThreeCheck u.val (compactRun 0 C (cutShift u)).1 = true := by
  exact transfer 0 u.val (cutShift u)
    (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    (forward_intertwines u) C h

/-- Reverse transfer uses the complementary prefix, including at u=0. -/
theorem compactThreeCheck_cut_to_zero (u : Fin 20) (C : List Nat)
    (h : compactThreeCheck u.val C = true) :
    compactThreeCheck 0 (compactRun u.val C (80-cutShift u)).1 = true := by
  exact transfer u.val 0 (80-cutShift u)
    (Nat.sub_le _ _) (backward_intertwines u) C h

/-- Existence is independent of the cut. Closure remains after three laps. -/
theorem compactThreeCheck_zero_exists_iff_cut (u : Fin 20) :
    (∃ C : List Nat, compactThreeCheck 0 C = true) ↔
      ∃ D : List Nat, compactThreeCheck u.val D = true := by
  constructor
  · rintro ⟨C, h⟩
    exact ⟨(compactRun 0 C (cutShift u)).1, compactThreeCheck_zero_to_cut u C h⟩
  · rintro ⟨C, h⟩
    exact ⟨(compactRun u.val C (80-cutShift u)).1, compactThreeCheck_cut_to_zero u C h⟩

end Rec0Rotation.CompactCutThreeTransfer
