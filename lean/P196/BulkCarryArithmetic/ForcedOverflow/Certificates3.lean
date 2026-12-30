import P196.BulkCarryArithmetic.ForcedOverflow.Codes

/-! Complete base-nine period-three certificates. The time bounds are full
orders of the residue map, and are lifted to all-time claims separately. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace PaperForcedOverflow

open PaperAffineDynamics

theorem order3_certificate : ∀ x : State3, iter next3 x 18 = x := by decide +kernel

theorem class3_certificate : ∀ x : State3,
    Class3 x ↔ ∀ t : Fin 18, Safe3 (iter next3 x t.val) := by decide +kernel

theorem period3_certificate : ∀ x : State3,
    Class3 x → MinimalCheck next3 x (period3 x) := by decide +kernel

theorem spatial3_certificate : ∀ x : State3,
    Class3 x → (Spatial3 x ↔ ¬ Constant3 x) := by decide +kernel

theorem census3_certificate :
    [count3 (fun x => decide (Class3 x)),
      count3 (fun x => decide (Class3 x ∧ total3 x = 0)),
      count3 (fun x => decide (Class3 x ∧ total3 x = 3)),
      count3 (fun x => decide (Class3 x ∧ total3 x = 6)),
      count3 (fun x => decide (Class3 x ∧ period3 x = 2)),
      count3 (fun x => decide (Class3 x ∧ period3 x = 6)),
      count3 (fun x => decide (Class3 x ∧ Constant3 x)),
      count3 (fun x => decide (Class3 x ∧ Spatial3 x ∧ period3 x = 2)),
      count3 (fun x => decide (Class3 x ∧ Spatial3 x ∧ period3 x = 6)),
      count3 (fun x => decide (Class3 x ∧ Canon3 x ∧ period3 x = 2)),
      count3 (fun x => decide (Class3 x ∧ Canon3 x ∧ period3 x = 6)),
      count3 (fun x => decide (Class3 x ∧ Canon3 x ∧ Spatial3 x ∧ period3 x = 2)),
      count3 (fun x => decide (Class3 x ∧ Canon3 x ∧ Spatial3 x ∧ period3 x = 6))] =
    [92, 56, 18, 18, 8, 84, 8, 6, 78, 4, 14, 3, 13] := by decide +kernel

end PaperForcedOverflow
