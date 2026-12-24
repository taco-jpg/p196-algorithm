import P196.FoldedDFAMonitor.Native22Refutation.SavedTraceAssembly

namespace Agent104.DFASafety.Native22Refutation.SavedHintOrder
open SavedTraceAssembly
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Checks only the actual saved hint indices on one bounded interval. -/
def checkHintRange (lo count : Nat) : Bool :=
  (List.range' lo count).all fun j =>
    if h : j < 11649 then hintsPriorAt ⟨j, h⟩ else false

theorem checkHintRange_sound (lo count : Nat)
    (hc : checkHintRange lo count = true) (j : Fin 11649)
    (hl : lo ≤ j.val) (hu : j.val < lo + count) :
    hintsPriorAt j = true := by
  have hm : j.val ∈ List.range' lo count :=
    List.mem_range'.mpr ⟨j.val - lo, by omega, by omega⟩
  have hb := List.all_eq_true.mp hc j.val hm
  simpa only [dif_pos j.isLt] using hb

theorem hint_indices_prior_of_range (lo count : Nat)
    (hc : checkHintRange lo count = true) (j : Fin 11649)
    (hl : lo ≤ j.val) (hu : j.val < lo + count) :
    ∀ k ∈ savedHintIndices j, k < 19462 + j.val :=
  hintsPriorAt_sound j (checkHintRange_sound lo count hc j hl hu)

#print axioms checkHintRange_sound
#print axioms hint_indices_prior_of_range
end Agent104.DFASafety.Native22Refutation.SavedHintOrder
