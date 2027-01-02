import P196.OriginalMotifScalarFiniteReturn
import P196.OriginalMotifScalarBoundarySixClock
import P196.OriginalMotifReturnedScalarGrowthCalendar

/-!
Compose the existing exact six-divisible cap-return budget with the
existing full-Frame growth budget. At period twelve the former forces
three growth clocks. A returned scalar6/12 Frame has twice its original
copy gain in growth clocks. The finite endpoint seam and the finite
growth prefix are transported explicitly by ScalarFiniteReturn.

This excludes a twelve-clock full scalar Frame return, not every
twelve-clock legal cap return. No actual196 ancestry or safety transfer.
SOURCE_ONLY_UNCOMPILED; several exact suppliers remain native pending.
-/
namespace P196.OriginalMotifScalarTwelveReturnObstruction

open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarFiniteReturn
open P196.OriginalMotifScalarBoundarySixClock
open P196.OriginalMotifReturnedScalarGrowthCalendar

set_option autoImplicit false
set_option Elab.async false

private theorem grownMiddle_budgetSum (g : Nat → Nat) (L t : Nat) :
    grownMiddle g L t = L + budgetSum g t := by
  induction t with
  | zero => simp only [grownMiddle, budgetSum, Nat.add_zero]
  | succ t ih =>
      simp only [grownMiddle, budgetSum, ih, Nat.add_assoc]

/-- A finite legal return with an even total number of growth clocks
cannot have period twelve. The supplied finite clock is unchanged. -/
theorem scalar_legal_finite_even_growth_ne_twelve
    (S p A : Nat) (x y d g : Nat → Nat)
    (hS : 0 < S) (hp : 0 < p)
    (h : ∀ j, j < p →
      LegalScalarBoundary S (x j) (y j) (d j)
        (x (j+1)) (y (j+1)) (d (j+1)) (g j))
    (hx : x p = x 0) (hy : y p = y 0) (hd : d p = d 0)
    (hEven : budgetSum g p = 2*A) : p ≠ 12 := by
  have he := scalar_legal_finite_return_periodic S p x y d g hp h hx hy hd
  have hb := scalar_legal_six_multiple_short_budget S p
    (fun j => x (j%p)) (fun j => y (j%p))
    (fun j => d (j%p)) (fun j => g (j%p)) hS he
    (by simp only [Nat.mod_self, Nat.zero_mod])
    (by simp only [Nat.mod_self, Nat.zero_mod])
    (by simp only [Nat.mod_self, Nat.zero_mod])
  intro hp12
  have hthree := hb.2.1 hp12
  rw [grownMiddle_periodic_prefix g 3 p p (Nat.le_refl p),
    grownMiddle_budgetSum, hEven] at hthree
  omega

/-- Any positive full scalar6/12 Frame return has period different
from twelve, with arbitrary finite left/right caps and true center. -/
theorem returned_scalar_core_period_ne_twelve
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    p ≠ 12 := by
  have hcal := returned_scalar_core_legal_calendar_budget
    p hp f e hreturn hinitial
  dsimp only at hcal
  obtain ⟨hS,hx,hy,hd,grow,_,hLegal,hBudget⟩ := hcal
  exact scalar_legal_finite_even_growth_ne_twelve
    ((f 0).left.length+1) p
    (budgetSum (fun j => if hj : j < p then (e j hj).added else 0) p)
    _ _ _ grow hS hp hLegal hx hy hd hBudget

#print axioms P196.OriginalMotifScalarTwelveReturnObstruction.scalar_legal_finite_even_growth_ne_twelve
#print axioms P196.OriginalMotifScalarTwelveReturnObstruction.returned_scalar_core_period_ne_twelve
end P196.OriginalMotifScalarTwelveReturnObstruction
