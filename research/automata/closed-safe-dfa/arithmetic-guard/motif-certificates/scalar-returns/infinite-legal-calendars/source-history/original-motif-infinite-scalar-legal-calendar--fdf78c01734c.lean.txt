import P196.OriginalMotifInfiniteScalarCoreReturn
import P196.OriginalMotifReturnedScalarGrowthCalendar

/-!
An infinite original scalar6/12 MotifEdge path supplies arbitrarily late
canonical closed legal scalar-cap calendars. The original time offset
stays outside the cyclic next-edge index. The total gain belongs to the
projected core edges: growth times the presence of the original center.
It is not replaced by the original edges' added fields.
No original full-Frame return, safety, or196 ancestry is asserted.
Both immediate theorem suppliers remain pending actual qualification.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifInfiniteScalarLegalCalendar

open DecimalQuantitativeMass
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifCalendarGrowthBudget
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifReturnedScalarGrowthCalendar
open P196.OriginalMotifInfiniteScalarCoreReturn

set_option autoImplicit false
set_option Elab.async false

private theorem scalarCore_idempotent (a : Frame) :
    scalarCore (scalarCore a) = scalarCore a := by
  rcases a with ⟨l,m,r,c⟩
  cases c <;> rfl

/-- Exact returned core calendar with its original tail growth clock
and the explicit synthetic terminal-gain budget. -/
theorem infinite_scalar_legal_calendar
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (U : Nat) :
    ∃ a p : Nat, U ≤ a ∧ 0 < p ∧
      scalarCore (f (a+p)) = scalarCore (f a) ∧
      let S := (f a).left.length+1
      let n := fun j => V ((scalarCore (f (a+j))).word 1)
      let x := fun j => n j % 10^S
      let y := fun j => n j / 10^(decimalLength (n j)-S)
      let d := fun j =>
        (f (a+j)).motif.getD 0 0-9*((f (a+j)).motif.getD 0 0/10)
      let terminalGain : Nat → Nat := fun j =>
        if j < p then
          (if (e (a+j)).overflow = 0 then 0
            else (f (a+j)).center.toList.length)
        else 0
      0 < S ∧
        x p = x 0 ∧ y p = y 0 ∧ d p = d 0 ∧
        ∃ grow : Nat → Nat,
          (∀ j, j < p →
            grow j = (e (a+((j+1) % p))).overflow) ∧
          (∀ j, j < p →
            LegalScalarBoundary S (x j) (y j) (d j)
              (x (j+1)) (y (j+1)) (d (j+1)) (grow j)) ∧
          budgetSum grow p = 2 * budgetSum terminalGain p := by
  obtain ⟨a,p,g,v,hUa,hp,hreturn,heq,hinitial',hdata⟩ :=
    infinite_scalar_core_return f e hinitial U
  have hret : scalarCore (f (a+p)) = scalarCore (f a) := by
    calc
      scalarCore (f (a+p)) = g p := (heq p).symm
      _ = g 0 := hreturn
      _ = scalarCore (f a) := by
        simpa only [Nat.add_zero] using heq 0
  have hcore (j : Nat) :
      scalarCore (g j) = scalarCore (f (a+j)) := by
    rw [heq j, scalarCore_idempotent]
  have hleft : (g 0).left = (f a).left := by
    rw [heq 0] <;> rfl
  have hmotif (j : Nat) : (g j).motif = (f (a+j)).motif := by
    rw [heq j] <;> rfl
  have hcal := returned_scalar_core_legal_calendar_budget
    p hp g v hreturn hinitial'
  dsimp only at hcal
  rw [hleft] at hcal
  simp only [hcore, hmotif] at hcal
  obtain ⟨hS,hx,hy,hd,grow,hGrow,hLegal,hBudget⟩ := hcal
  have hGain :
      (fun j : Nat => if hj : j < p then (v j hj).added else 0) =
      (fun j : Nat => if j < p then
        (if (e (a+j)).overflow = 0 then 0
          else (f (a+j)).center.toList.length)
        else 0) := by
    funext j
    by_cases hj : j < p
    · simp only [dif_pos hj, if_pos hj, (hdata j hj).2.2]
    · simp only [dif_neg hj, if_neg hj]
  refine ⟨a,p,hUa,hp,hret,?_⟩
  dsimp only
  refine ⟨hS,hx,hy,hd,grow,?_,hLegal,?_⟩
  · intro j hj
    exact (hGrow j hj).trans
      (hdata ((j+1) % p) (Nat.mod_lt (j+1) hp)).1
  · rw [hGain] at hBudget
    exact hBudget

#print axioms P196.OriginalMotifInfiniteScalarLegalCalendar.infinite_scalar_legal_calendar
end P196.OriginalMotifInfiniteScalarLegalCalendar
