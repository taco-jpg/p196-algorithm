import Class18ForwardComplete
namespace Fusion196.FourteenG6Class18Complete
open Fusion196.Class18SeedValidation (class18_exact_ten_seed_iff)
open Fusion196.Class18ForwardComplete (no_back)
open Fusion196.Class18BackInitialData (s4 target)
open Fusion196.FourteenG6Class18Tables (p4 four_count w)
open Fusion196.FourteenG6ScalarData (representatives rotate)
open Fusion196.FourteenG6Class18Candidates (reanchor_class18)
open Fusion196.FourteenG6Class16Complete (actual_remaining_one remainingOne)
open Fusion196.OpposedOuterFusion (Left LeftCondition)
open Fusion196.OpposedFusionCharge (growthStock)
open Fusion196.OpposedT8Scalar (clockPath)
set_option autoImplicit false
set_option Elab.async false

theorem no_left (q : Left) (h : LeftCondition q 14) (hc : clockPath q 0 14=w) : False := by
  obtain ⟨p,hp,x,hx,hb⟩ := class18_exact_ten_seed_iff.mp ⟨q,h,hc⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
  have hi' : i<10 := by rwa [four_count.1] at hi
  have hp' : p4[i]! = p := (getElem!_pos p4 i hi).trans he
  rw [←hp'] at hb
  exact no_back ⟨i,hi'⟩ x hx hb

theorem no_class18 (q : Left) (h : LeftCondition q 14) (r : Nat)
    (hc : clockPath q 0 14=rotate representatives[18]! r) : False := by
  have he : representatives[18]! = w := by decide +kernel
  rw [he] at hc
  obtain ⟨ha,hclock⟩ := reanchor_class18 q h r hc
  exact no_left _ ha hclock

/-- All original normalized legal returning LEFT traces of T14 with
exactly six growth steps are impossible, regardless of physical width.
No assumption on the actual 196 orbit. -/
theorem no_fourteen_six (q : Left) (h : LeftCondition q 14) (hg : growthStock q 14=6) : False := by
  obtain ⟨i,hi,r,_hr,hc⟩ := actual_remaining_one q h hg
  have he : i=18 := by simpa [remainingOne] using hi
  subst i
  exact no_class18 q h r hc
#print axioms no_left
#print axioms no_class18
#print axioms no_fourteen_six
end Fusion196.FourteenG6Class18Complete
