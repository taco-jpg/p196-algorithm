import CompactProjection
import SelectorMeaning
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem compact_decode_run (a : Fin 82) (xs : List Nat) :
    decodeCompact (compact82.run a xs) =
      (learner54.run (decodeCompact a).1 xs,min2.run (decodeCompact a).2 xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons q qs ih =>
    rw [DFA.run_cons,DFA.run_cons,DFA.run_cons,ih,compact_step_all]
theorem compact_profile (xs : List Nat) :
    decodeCompact (compact82.run compact82.start xs) =
      (learner54.run learner54.start xs,min2.run min2.start xs) := by
  rw [compact_decode_run,compact_init]
theorem compact_image_safe : Safe (image compact82) := by
  intro L q ha hw
  exact learner_image_safe L q ha (image_mono (fun w h => (compact_language w).1 h) _ hw)
theorem compact_seed : compact82.accepts ⟨[7],some 18⟩ := (compact_language _).2 learner_seed
theorem compact_split_first : compact82.run compact82.start [5,0] ≠ compact82.run compact82.start [7] := by decide +kernel
theorem compact_split_second : compact82.run compact82.start [6,7] ≠ compact82.run compact82.start [7] := by decide +kernel
theorem compact_next_alias : compact82.run compact82.start [7,5] = compact82.run compact82.start [7] := by decide +kernel
theorem compact_clash_path : checkCounter compact82 compact82 ⟨[14,11],some 16⟩ [.row 1 5,.row 12 5] = true := by decide +kernel
theorem compact_not_closed : ¬ Closed compact82 := by
  intro h
  have hn := checkCounter_sound compact82 compact82 _ _ compact_clash_path
  exact hn.2 ((image_inclusion compact82).2 ⟨h,compact_seed⟩ _ hn.1)
theorem compact_no_relabel (M : DFA 82) (hstep : ∀ a q, M.step a q = compact82.step a q) :
    checkSparseRepair M = false := by
  have hrun (a : Fin 82) (xs : List Nat) : M.run a xs = compact82.run a xs := by
    induction xs generalizing a with
    | nil => rfl
    | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,hstep,ih]
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hn := family_repair_conflict M h.1 h.2.2 h.2.1 0
    change M.run M.start [7,5] ≠ M.run M.start [7] at hn
    have hz : M.start = compact82.start := Fin.ext rfl
    rw [hrun,hrun,hz] at hn
    exact False.elim (hn compact_next_alias)
theorem compact_greatest_seed_excluded : ¬ (greatestRepair compact82).accepts ⟨[7],some 18⟩ := by
  intro h
  have hn := family_repair_conflict (greatestRepair compact82) (greatestRepair_closed compact82)
    (greatestRepair_image_safe compact82 compact_image_safe) h 0
  exact hn compact_next_alias
#print axioms compact_decode_run
#print axioms compact_profile
#print axioms compact_image_safe
#print axioms compact_seed
#print axioms compact_split_first
#print axioms compact_split_second
#print axioms compact_next_alias
#print axioms compact_clash_path
#print axioms compact_not_closed
#print axioms compact_no_relabel
#print axioms compact_greatest_seed_excluded
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
