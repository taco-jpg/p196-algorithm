import P196.BulkCarryArithmetic.ForcedOverflow.Codes

/-! Each period-four certificate row has only 729 base-nine states. -/

namespace PaperForcedOverflow

open PaperAffineDynamics

def Check4 (x : State4) : Prop :=
  AlternatingZero (next4 x) ∧
    (AlternatingZero x → iter next4 x 24 = x) ∧
    (Class4 x ↔ AlternatingZero x ∧ ∀ t : Fin 24, Safe4 (iter next4 x t.val)) ∧
    (Class4 x → MinimalCheck next4 x (period4 x) ∧ (Spatial4 x ↔ ¬ Constant4 x))

instance (x : State4) : Decidable (Check4 x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def census4Predicates : List (State4 → Bool) :=
  [fun x => decide (Class4 x),
   fun x => decide (AlternatingZero x ∧ Case41 x),
   fun x => decide (AlternatingZero x ∧ Case42 x),
   fun x => decide (AlternatingZero x ∧ Case43 x),
   fun x => decide (AlternatingZero x ∧ Case44 x),
   fun x => decide (Class4 x ∧ period4 x = 2),
   fun x => decide (Class4 x ∧ period4 x = 6),
   fun x => decide (Class4 x ∧ period4 x = 24),
   fun x => decide (Class4 x ∧ Constant4 x),
   fun x => decide (Class4 x ∧ Spatial4 x),
   fun x => decide (Class4 x ∧ Canon4 x ∧ period4 x = 2),
   fun x => decide (Class4 x ∧ Canon4 x ∧ period4 x = 6),
   fun x => decide (Class4 x ∧ Canon4 x ∧ period4 x = 24),
   fun x => decide (Class4 x ∧ Canon4 x ∧ Spatial4 x ∧ period4 x = 24)]

def census4Row (d : Fin 9) : List Nat := census4Predicates.map (fun P => rowCount4 P d)

end PaperForcedOverflow
