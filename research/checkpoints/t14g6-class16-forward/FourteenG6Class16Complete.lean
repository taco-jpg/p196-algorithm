import Class16ForwardComplete
import FourteenG6Class3Complete
namespace Fusion196.FourteenG6Class16Complete
open Fusion196.Class16OneSeed (class16_one_seed_iff)
open Fusion196.Class16ForwardComplete (no_back1)
open Fusion196.FourteenG6Class16Tables (w)
open Fusion196.FourteenG6ScalarData (representatives rotate)
open Fusion196.FourteenG6Class16Candidates (reanchor_class16)
open Fusion196.FourteenG6Class3Complete (actual_remaining_two remainingTwo)
open Fusion196.OpposedOuterFusion (Left LeftCondition)
open Fusion196.OpposedFusionCharge (growthStock)
open Fusion196.OpposedT8Scalar (clockPath)
set_option autoImplicit false
set_option Elab.async false

/-- Exact all-width exclusion for original legal returning left
on representative clock class16. -/
theorem no_left (q : Left) (h : LeftCondition q 14) (hc : clockPath q 0 14=w) : False := by
  rcases class16_one_seed_iff.mp ⟨q,h,hc⟩ with ha|ha
  · exact no_back1 6 (Or.inl rfl) ha
  · exact no_back1 12 (Or.inr rfl) ha

theorem no_class16 (q : Left) (h : LeftCondition q 14) (r : Nat)
    (hc : clockPath q 0 14=rotate representatives[16]! r) : False := by
  have he : representatives[16]! = w := by decide +kernel
  rw [he] at hc
  obtain ⟨ha,hclock⟩ := reanchor_class16 q h r hc
  exact no_left _ ha hclock

def remainingOne : List Nat := [18]
theorem actual_remaining_one (q : Left) (h : LeftCondition q 14) (hg : growthStock q 14=6) :
    ∃ i∈remainingOne,∃ r<14,clockPath q 0 14=rotate representatives[i]! r := by
  obtain ⟨i,hi,r,hr,hc⟩ := actual_remaining_two q h hg
  by_cases hm : i∈remainingOne
  · exact ⟨i,hm,r,hr,hc⟩
  have he : i=16 := by simp [remainingTwo] at hi; simp [remainingOne] at hm; omega
  subst i
  exact False.elim (no_class16 q h r hc)
#print axioms no_left
#print axioms no_class16
#print axioms actual_remaining_one
end Fusion196.FourteenG6Class16Complete
