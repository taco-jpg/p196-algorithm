import P196.OriginalMotifCalendarGrowthBudget

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifCalendarGrowthBudget

set_option autoImplicit false
set_option Elab.async false

example : ∀ (h : Nat → Nat) (p : Nat) (hp : 0 < p),
    budgetSum (fun j => h ((j+1) % p)) p = budgetSum h p :=
  @P196.OriginalMotifCalendarGrowthBudget.budgetSum_cyclic_next

#print axioms P196.OriginalMotifCalendarGrowthBudget.budgetSum_cyclic_next

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (grow gain : Nat → Nat)
    (hgrow : ∀ j (hj : j < p),
      grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow)
    (hgain : ∀ j (hj : j < p), gain j = (e j hj).added),
    budgetSum grow p = 2 * ((f 0).motif.length * budgetSum gain p) :=
  @P196.OriginalMotifCalendarGrowthBudget.returned_calendar_growth_budget

#print axioms P196.OriginalMotifCalendarGrowthBudget.returned_calendar_growth_budget

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0) (hsingleton : (f 0).motif.length = 1)
    (next : ∀ j, j < p → Σ b : Frame, MotifEdge (f (j+1)) b)
    (grow gain : Nat → Nat)
    (hgrow : ∀ j (hj : j < p), grow j = (next j hj).2.overflow)
    (hgain : ∀ j (hj : j < p), gain j = (e j hj).added),
    budgetSum grow p = 2 * budgetSum gain p :=
  @P196.OriginalMotifCalendarGrowthBudget.returned_next_edges_singleton_growth

#print axioms P196.OriginalMotifCalendarGrowthBudget.returned_next_edges_singleton_growth
