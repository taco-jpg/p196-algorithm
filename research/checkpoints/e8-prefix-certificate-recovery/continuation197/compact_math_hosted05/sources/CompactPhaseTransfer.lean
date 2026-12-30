import CompactHalfShift
import CompactThreeCheck

/-!
Source-only phase-transfer draft. No Lean compiler or kernel has run on this
module. It consumes the original compact checker and the separately pending
two half-lap identities. There is no positive witness or original196 entry.
-/
namespace Rec0Rotation.CompactPhaseTransfer

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private def half (u : Nat) (s : List Nat × Bool) : List Nat × Bool :=
  let r := compactRun u s.1 40
  (r.1, s.2 && r.2)

private def lap (u : Nat) (s : List Nat × Bool) : List Nat × Bool :=
  let r := compactRun u s.1 80
  (r.1, s.2 && r.2)

private theorem lap_zero (s : List Nat × Bool) :
    lap 0 s = half 10 (half 0 s) := by
  rcases s with ⟨C, b⟩
  cases b <;>
    simp only [lap, half, compactRun_zero_eighty_split,
      Bool.false_and, Bool.true_and]

private theorem lap_ten (s : List Nat × Bool) :
    lap 10 s = half 0 (half 10 s) := by
  rcases s with ⟨C, b⟩
  cases b <;>
    simp only [lap, half, compactRun_ten_eighty_split,
      Bool.false_and, Bool.true_and]

private theorem opaque_cube_iff (f : List Nat → List Nat × Bool)
    (C : List Nat) :
    (let r0 := f C
     let r1 := f r0.1
     let r2 := f r1.1
     r0.2 && r1.2 && r2.2 && decide (r2.1 = C)) = true ↔
      (let F : List Nat × Bool → List Nat × Bool :=
         fun s => let r := f s.1; (r.1, s.2 && r.2)
       F (F (F (C, true)))) = (C, true) := by
  simp only [Bool.true_and, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2, he⟩
    exact ⟨he, h0, h1, h2⟩
  · rintro ⟨he, h0, h1, h2⟩
    exact ⟨h0, h1, h2, he⟩

private theorem check_iff_cube (u : Nat) (C : List Nat) :
    compactThreeCheck u C = true ↔
      lap u (lap u (lap u (C, true))) = (C, true) := by
  simpa only [compactThreeCheck, lap] using
    (opaque_cube_iff (fun D : List Nat => compactRun u D 80) C)

private theorem transfer_of_split (u v : Nat)
    (hu : ∀ s : List Nat × Bool, lap u s = half v (half u s))
    (hv : ∀ s : List Nat × Bool, lap v s = half u (half v s))
    (C : List Nat) (h : compactThreeCheck u C = true) :
    compactThreeCheck v (compactRun u C 40).1 = true := by
  let D := (compactRun u C 40).1
  have h80 : (compactRun u C 80).2 = true := by
    have hh := h
    unfold compactThreeCheck at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hh
    exact hh.1
  have h40 : (compactRun u C 40).2 = true :=
    (compactRun_snd u C 40).mpr
      (fun j hj => (compactRun_snd u C 80).mp h80 j (by omega))
  have hhalf : half u (C, true) = (D, true) := by
    simp only [half, Bool.true_and, h40, D]
  have hcycle : lap u (lap u (lap u (C, true))) = (C, true) :=
    (check_iff_cube u C).mp h
  have hshifted : lap v (lap v (lap v (D, true))) = (D, true) := by
    calc
      lap v (lap v (lap v (D, true))) =
          lap v (lap v (lap v (half u (C, true)))) := by rw [hhalf]
      _ = half u (lap u (lap u (lap u (C, true)))) := by
        simp only [hu, hv]
      _ = half u (C, true) := congrArg (half u) hcycle
      _ = (D, true) := hhalf
  exact (check_iff_cube v D).mpr hshifted

/-- Any original u0 three-lap certificate transfers to u10 at its actual
forty-step intermediate core, with no bound on core width or coefficients. -/
theorem compactThreeCheck_zero_to_ten (C : List Nat)
    (h : compactThreeCheck 0 C = true) :
    compactThreeCheck 10 (compactRun 0 C 40).1 = true :=
  transfer_of_split 0 10 lap_zero lap_ten C h

/-- The converse uses the actual u10 forty-step intermediate core. -/
theorem compactThreeCheck_ten_to_zero (C : List Nat)
    (h : compactThreeCheck 10 C = true) :
    compactThreeCheck 0 (compactRun 10 C 40).1 = true :=
  transfer_of_split 10 0 lap_ten lap_zero C h

/-- Existence is equivalent at the two donor cuts. This does not assert
that either side has a witness. -/
theorem compactThreeCheck_zero_exists_iff_ten :
    (∃ C : List Nat, compactThreeCheck 0 C = true) ↔
      ∃ D : List Nat, compactThreeCheck 10 D = true := by
  constructor
  · rintro ⟨C, h⟩
    exact ⟨(compactRun 0 C 40).1, compactThreeCheck_zero_to_ten C h⟩
  · rintro ⟨C, h⟩
    exact ⟨(compactRun 10 C 40).1, compactThreeCheck_ten_to_zero C h⟩

#print axioms compactThreeCheck_zero_to_ten
#print axioms compactThreeCheck_ten_to_zero
#print axioms compactThreeCheck_zero_exists_iff_ten

end Rec0Rotation.CompactPhaseTransfer
