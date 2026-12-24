import P196.FoldedDFAMonitor.Native22Refutation.SavedGlobalBindings19912_19975

/-! SOURCE-ONLY CONSUMER, outside the frozen twelve-module verification scope.
All3239 hints of actions19912..19975 are initial clauses of the original compact core.
The range-restricted consequence reuses the original semantic composition API.
This module and its pending local/global prerequisites require native verification.
No full saved-trace refutation or P196 verdict is asserted. -/
namespace Agent104.DFASafety.Native22Refutation.SavedCoreConsequences19912_19975
open Std.Sat
open Agent104.DFASafety.Native22Refutation.RupComposition

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Every hint in this selected interval is an original initial clause. -/
theorem selected_hints_initial (j : Fin 11649)
    (hl : 449 ≤ j.val) (hu : j.val < 513) :
    ∀ k ∈ SavedTraceAssembly.savedHintIndices j, k < 19462 := by
  have hcheck :
      (SavedTraceAssembly.savedHintIndices j).all (fun k => decide (k < 19462)) = true := by
    have hjcases : j.val = 449 ∨ j.val = 450 ∨ j.val = 451 ∨ j.val = 452 ∨ j.val = 453 ∨ j.val = 454 ∨ j.val = 455 ∨ j.val = 456 ∨ j.val = 457 ∨ j.val = 458 ∨ j.val = 459 ∨ j.val = 460 ∨ j.val = 461 ∨ j.val = 462 ∨ j.val = 463 ∨ j.val = 464 ∨ j.val = 465 ∨ j.val = 466 ∨ j.val = 467 ∨ j.val = 468 ∨ j.val = 469 ∨ j.val = 470 ∨ j.val = 471 ∨ j.val = 472 ∨ j.val = 473 ∨ j.val = 474 ∨ j.val = 475 ∨ j.val = 476 ∨ j.val = 477 ∨ j.val = 478 ∨ j.val = 479 ∨ j.val = 480 ∨ j.val = 481 ∨ j.val = 482 ∨ j.val = 483 ∨ j.val = 484 ∨ j.val = 485 ∨ j.val = 486 ∨ j.val = 487 ∨ j.val = 488 ∨ j.val = 489 ∨ j.val = 490 ∨ j.val = 491 ∨ j.val = 492 ∨ j.val = 493 ∨ j.val = 494 ∨ j.val = 495 ∨ j.val = 496 ∨ j.val = 497 ∨ j.val = 498 ∨ j.val = 499 ∨ j.val = 500 ∨ j.val = 501 ∨ j.val = 502 ∨ j.val = 503 ∨ j.val = 504 ∨ j.val = 505 ∨ j.val = 506 ∨ j.val = 507 ∨ j.val = 508 ∨ j.val = 509 ∨ j.val = 510 ∨ j.val = 511 ∨ j.val = 512 := by omega
    rcases hjcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have hj : j = (⟨449, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19912_binding]
      decide +kernel
    · have hj : j = (⟨450, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19913_binding]
      decide +kernel
    · have hj : j = (⟨451, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19914_binding]
      decide +kernel
    · have hj : j = (⟨452, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19915_binding]
      decide +kernel
    · have hj : j = (⟨453, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19916_binding]
      decide +kernel
    · have hj : j = (⟨454, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19917_binding]
      decide +kernel
    · have hj : j = (⟨455, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19918_binding]
      decide +kernel
    · have hj : j = (⟨456, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19919_binding]
      decide +kernel
    · have hj : j = (⟨457, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19920_binding]
      decide +kernel
    · have hj : j = (⟨458, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19921_binding]
      decide +kernel
    · have hj : j = (⟨459, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19922_binding]
      decide +kernel
    · have hj : j = (⟨460, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19923_binding]
      decide +kernel
    · have hj : j = (⟨461, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19924_binding]
      decide +kernel
    · have hj : j = (⟨462, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19925_binding]
      decide +kernel
    · have hj : j = (⟨463, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19926_binding]
      decide +kernel
    · have hj : j = (⟨464, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19927_binding]
      decide +kernel
    · have hj : j = (⟨465, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19928_binding]
      decide +kernel
    · have hj : j = (⟨466, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19929_binding]
      decide +kernel
    · have hj : j = (⟨467, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19930_binding]
      decide +kernel
    · have hj : j = (⟨468, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19931_binding]
      decide +kernel
    · have hj : j = (⟨469, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19932_binding]
      decide +kernel
    · have hj : j = (⟨470, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19933_binding]
      decide +kernel
    · have hj : j = (⟨471, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19934_binding]
      decide +kernel
    · have hj : j = (⟨472, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19935_binding]
      decide +kernel
    · have hj : j = (⟨473, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19936_binding]
      decide +kernel
    · have hj : j = (⟨474, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19937_binding]
      decide +kernel
    · have hj : j = (⟨475, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19938_binding]
      decide +kernel
    · have hj : j = (⟨476, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19939_binding]
      decide +kernel
    · have hj : j = (⟨477, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19940_binding]
      decide +kernel
    · have hj : j = (⟨478, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19941_binding]
      decide +kernel
    · have hj : j = (⟨479, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19942_binding]
      decide +kernel
    · have hj : j = (⟨480, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19943_binding]
      decide +kernel
    · have hj : j = (⟨481, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19944_binding]
      decide +kernel
    · have hj : j = (⟨482, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19945_binding]
      decide +kernel
    · have hj : j = (⟨483, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19946_binding]
      decide +kernel
    · have hj : j = (⟨484, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19947_binding]
      decide +kernel
    · have hj : j = (⟨485, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19948_binding]
      decide +kernel
    · have hj : j = (⟨486, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19949_binding]
      decide +kernel
    · have hj : j = (⟨487, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19950_binding]
      decide +kernel
    · have hj : j = (⟨488, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19951_binding]
      decide +kernel
    · have hj : j = (⟨489, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19952_binding]
      decide +kernel
    · have hj : j = (⟨490, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19953_binding]
      decide +kernel
    · have hj : j = (⟨491, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19954_binding]
      decide +kernel
    · have hj : j = (⟨492, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19955_binding]
      decide +kernel
    · have hj : j = (⟨493, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19956_binding]
      decide +kernel
    · have hj : j = (⟨494, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19957_binding]
      decide +kernel
    · have hj : j = (⟨495, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19958_binding]
      decide +kernel
    · have hj : j = (⟨496, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19959_binding]
      decide +kernel
    · have hj : j = (⟨497, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19960_binding]
      decide +kernel
    · have hj : j = (⟨498, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19961_binding]
      decide +kernel
    · have hj : j = (⟨499, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19962_binding]
      decide +kernel
    · have hj : j = (⟨500, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19963_binding]
      decide +kernel
    · have hj : j = (⟨501, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19964_binding]
      decide +kernel
    · have hj : j = (⟨502, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19965_binding]
      decide +kernel
    · have hj : j = (⟨503, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19966_binding]
      decide +kernel
    · have hj : j = (⟨504, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19967_binding]
      decide +kernel
    · have hj : j = (⟨505, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19968_binding]
      decide +kernel
    · have hj : j = (⟨506, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19969_binding]
      decide +kernel
    · have hj : j = (⟨507, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19970_binding]
      decide +kernel
    · have hj : j = (⟨508, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19971_binding]
      decide +kernel
    · have hj : j = (⟨509, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19972_binding]
      decide +kernel
    · have hj : j = (⟨510, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19973_binding]
      decide +kernel
    · have hj : j = (⟨511, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19974_binding]
      decide +kernel
    · have hj : j = (⟨512, by decide⟩ : Fin 11649) := Fin.ext h
      subst j
      unfold SavedTraceAssembly.savedHintIndices
      rw [SavedGlobalBindings19912_19975.learnedHints19975_binding]
      decide +kernel
  intro k hk
  exact of_decide_eq_true (List.all_eq_true.mp hcheck k hk)

/-- Each selected learned clause follows from the original compact core alone. -/
theorem selected_compactCore_entails_learned (j : Fin 11649)
    (hl : 449 ≤ j.val) (hu : j.val < 513) :
    EntailsClause compactCore (SavedTraceAccess.learnedClause j) := by
  apply entails_of_local_unsat
    (hints := (SavedTraceAssembly.savedHintIndices j).map SavedTraceAssembly.savedClause)
  · intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    exact SavedTraceAssembly.savedClause_initial_entailed
      ⟨k, selected_hints_initial j hl hu k hk⟩
  · exact SavedGlobalBindings19912_19975.selected_local_claims j hl hu

#print axioms selected_hints_initial
#print axioms selected_compactCore_entails_learned

end Agent104.DFASafety.Native22Refutation.SavedCoreConsequences19912_19975
