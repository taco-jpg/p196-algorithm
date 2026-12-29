import CoarseSelectorData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer FinitePrefixCertificate Fusion196.Forward ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
theorem head13_sink (a : Fin 3) (ha : a.val ≠ 0) (xs : List Nat) : head13.run a xs = a := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [DFA.run_cons]
    have he : head13.step a q = a := by simp [head13,ha]
    rwa [he]
theorem head13_iff (w : Word) :
    head13.accepts w ↔ w.pairs.head? ≠ some 1 ∧ w.pairs.head? ≠ some 3 := by
  rcases w with ⟨xs,c⟩
  cases xs with
  | nil => simp [DFA.accepts,head13,DFA.start,DFA.run_nil]
  | cons q qs =>
    unfold DFA.accepts
    rw [DFA.run_cons]
    have h0 : head13.step head13.start q = if q=1 ∨ q=3 then 1 else 2 := by simp [head13,DFA.start]
    rw [h0]
    by_cases h : q=1 ∨ q=3
    · simp only [if_pos h]
      rw [head13_sink 1 (by decide)]
      rcases h with rfl|rfl <;> simp [head13]
    · simp only [if_neg h]
      rw [head13_sink 2 (by decide)]
      have h1 : q≠1 := fun he => h (Or.inl he)
      have h3 : q≠3 := fun he => h (Or.inr he)
      simp [head13,h1,h3]
theorem selector2_meaning (w : Word) : min2.accepts w ↔ ∀ v, Link w v → ∀ z, Link v z →
    z.pairs.head? ≠ some 1 ∧ z.pairs.head? ≠ some 3 := by
  rw [second_selector_exact]
  constructor
  · exact fun h v hv z hz => (head13_iff z).1 (h v hv z hz)
  · exact fun h v hv z hz => (head13_iff z).2 (h v hv z hz)
theorem selector_seed : min2.accepts ⟨[7],some 18⟩ := rfl
theorem selector_first_excluded : ¬ min2.accepts ⟨[5,0],some 18⟩ := by
  intro h
  have hn : min2.final (min2.run min2.start [5,0]) (some 18) = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)
theorem selector_second_excluded : ¬ min2.accepts ⟨[6,7],some 18⟩ := by
  intro h
  have hn : min2.final (min2.run min2.start [6,7]) (some 18) = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)
theorem selector_split_first : min2.run min2.start [5,0] ≠ min2.run min2.start [7] := by decide +kernel
theorem selector_split_second : min2.run min2.start [6,7] ≠ min2.run min2.start [7] := by decide +kernel
theorem selector_escapes_first_layer : ¬ (∀ xs ys : List Nat,
    learner54.run learner54.start xs = learner54.run learner54.start ys →
    (∀ P : DFA 54, (∀ a q, P.step a q = learner54.step a q) →
      (maskFilter P).run (maskFilter P).start xs = (maskFilter P).run (maskFilter P).start ys) →
    min2.run min2.start xs = min2.run min2.start ys) := by
  intro h
  exact selector_split_second (h _ _ seed_base_alias seed_mask_alias)
def full486 : DFA (54*9) := join learner54 min2
theorem full486_language (w : Word) : full486.accepts w ↔ learner54.accepts w :=
  join_accepts learner54 min2 w
theorem full486_image_safe : Safe (image full486) := join_safe_image _ _ learner_image_safe
theorem full486_split_first : full486.run full486.start [5,0] ≠ full486.run full486.start [7] :=
  join_distinguishes _ _ _ _ selector_split_first
theorem full486_split_second : full486.run full486.start [6,7] ≠ full486.run full486.start [7] :=
  join_distinguishes _ _ _ _ selector_split_second
theorem full486_next_alias : full486.run full486.start [7,5] = full486.run full486.start [7] := by
  unfold full486
  rw [join_start,join_run,join_run]
  have h1 : learner54.run learner54.start [7,5] = learner54.run learner54.start [7] := family_input_state 0
  have h2 : min2.run min2.start [7,5] = min2.run min2.start [7] := by decide +kernel
  rw [h1,h2]
theorem full486_clash_path : checkCounter full486 full486 ⟨[14,11],some 16⟩ [.row 1 37,.row 12 37] = true := by decide +kernel
theorem full486_greatest_seed_excluded : ¬ (TerminalGraph.greatestRepair full486).accepts ⟨[7],some 18⟩ := by
  intro h
  have hn := family_repair_conflict (TerminalGraph.greatestRepair full486)
    (TerminalGraph.greatestRepair_closed full486)
    (TerminalGraph.greatestRepair_image_safe full486 full486_image_safe) h 0
  exact hn full486_next_alias
#print axioms head13_iff
#print axioms selector2_meaning
#print axioms selector_seed
#print axioms selector_first_excluded
#print axioms selector_second_excluded
#print axioms selector_split_first
#print axioms selector_split_second
#print axioms selector_escapes_first_layer
#print axioms full486_language
#print axioms full486_image_safe
#print axioms full486_split_first
#print axioms full486_split_second
#print axioms full486_next_alias
#print axioms full486_clash_path
#print axioms full486_greatest_seed_excluded
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
