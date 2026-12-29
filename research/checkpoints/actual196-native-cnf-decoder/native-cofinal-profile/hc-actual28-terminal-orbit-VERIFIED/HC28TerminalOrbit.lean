import HC28TerminalFamilies
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- The whole (empty-or-positive) four-block reachable state set from
    the ACTUAL t28 preserved prefix. No assumed return to its root. -/
def gc28BlockOrbit (M : DFA J) (s : Fin J) : Prop :=
  ∃ bs : List (Fin 4), M.run M.start (gc28Prefix bs)=s

theorem gc28BlockOrbit_start (M : DFA J) : gc28BlockOrbit M (gc28Start M) :=
  ⟨[],rfl⟩

theorem gc28BlockOrbit_closed (M : DFA J) {s : Fin J} (h : gc28BlockOrbit M s) (b : Fin 4) :
    gc28BlockOrbit M (M.run s [14+b.val,10]) := by
  obtain ⟨bs,he⟩ := h
  refine ⟨bs++[b],?_⟩
  unfold gc28Prefix at he ⊢
  rw [gc28Body_append]
  change M.run M.start ([6,14,14,10]++(gc28Body bs++[14+b.val,10]))=
    M.run s [14+b.val,10]
  rw [←List.append_assoc,DFA.run_append,he]

/-- All four literal final tests reject on EVERY member of the
    positively generated block orbit, independent of state count. -/
theorem gc28BlockOrbit_reject_terminal (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    {s : Fin J} (hmem : gc28BlockOrbit M s) (k : GC28Terminal) :
    M.final (M.run s (gc28TermIn k)) (slotCenter (gc28TermSlot k).val)=false := by
  obtain ⟨bs,he⟩ := hmem
  cases hf : M.final (M.run s (gc28TermIn k)) (slotCenter (gc28TermSlot k).val)
  · rfl
  · apply False.elim (gc28Terminal_rejected M hc hsafe hs k bs ?_)
    change M.final (M.run M.start (gc28Prefix bs++gc28TermIn k)) (slotCenter (gc28TermSlot k).val)=true
    rw [DFA.run_append,he,hf]

/-- Every actual time whose literal terminal tests match one of
    the four forbidden continuations forces its exact prefix state
    OUTSIDE the entire generated block orbit. Parameter-uniform in
    actual time and all block words, not inference from finite tests. -/
theorem gc28Actual_terminal_outside (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (t : Nat) (p : List Nat) (k : GC28Terminal)
    (he : actualWord t=⟨p++gc28TermIn k,slotCenter (gc28TermSlot k).val⟩) :
    ¬gc28BlockOrbit M (M.run M.start p) := by
  intro hmem
  have hr := gc28BlockOrbit_reject_terminal M hc hsafe hs hmem k
  have ha := actual_accepts_every M hc hs t
  rw [he] at ha
  change M.final (M.run M.start (p++gc28TermIn k)) (slotCenter (gc28TermSlot k).val)=true at ha
  rw [DFA.run_append,hr] at ha
  contradiction

theorem gcActual1_word : actualWord 1=⟨[15],some 16⟩ := by decide +kernel

/-- Actual t1 accepts the terminal continuation from original start,
    so original M.start is outside the entire block orbit. -/
theorem gc28Orbit_start_outside (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ¬gc28BlockOrbit M M.start :=
  gc28Actual_terminal_outside M hc hsafe hs 1 [] .tail15 gcActual1_word

/-- Actual t8 prefix [10,6] is incompatible with EVERY reachable
    four-block state, by same literal suffix14 center14. -/
theorem gc28Orbit_actual8_outside (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ¬gc28BlockOrbit M (M.run M.start [10,6]) :=
  gc28Actual_terminal_outside M hc hsafe hs 8 [10,6] .tail14 gc_actual8_word

/-- The ACTUAL t28 prefix state after the adjacent letters 11,16
    is outside the whole block orbit. Thus this actual two-letter
    action cannot equal ANY positive or empty generated block action
    on the original t28 prefix state. -/
theorem gc28Orbit_actual28_image_outside (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ¬gc28BlockOrbit M (M.run (gc28Start M) [11,16]) := by
  have h := gc28Actual_terminal_outside M hc hsafe hs 28 [6,14,14,10,11,16] .tail16 gcActual28_word
  exact h

theorem gc28Orbit_actual28_final_outside (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ¬gc28BlockOrbit M (M.run M.start [6,14,14,10,11,16,16]) :=
  gc28Actual_terminal_outside M hc hsafe hs 28 [6,14,14,10,11,16,16] .bare gcActual28_word

theorem gc28_block_action_nonalias (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (bs : List (Fin 4)) :
    M.run (gc28Start M) [11,16]≠M.run (gc28Start M) (gc28Body bs) := by
  intro he
  apply gc28Orbit_actual28_image_outside M hc hsafe hs
  rw [he]
  refine ⟨bs,?_⟩
  unfold gc28Prefix gc28Start
  rw [DFA.run_append]

/-- Exact all-size necessary invariant subset and three independently
    actual-compatible states outside it, plus its actual final state.
    This is a structural set-system restriction; it does not turn the
    finite return of some recurrent state into a return at the root. -/
theorem original_gc28_orbit_constraints (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    (∃ s, gc28BlockOrbit M s) ∧
    (∀ (s : Fin J) (b : Fin 4), gc28BlockOrbit M s → gc28BlockOrbit M (M.run s [14+b.val,10])) ∧
    (∀ s k, gc28BlockOrbit M s → M.final (M.run s (gc28TermIn k))
      (slotCenter (gc28TermSlot k).val)=false) ∧
    ¬gc28BlockOrbit M M.start ∧
    ¬gc28BlockOrbit M (M.run M.start [10,6]) ∧
    ¬gc28BlockOrbit M (M.run (gc28Start M) [11,16]) ∧
    ¬gc28BlockOrbit M (M.run M.start [6,14,14,10,11,16,16]) :=
  ⟨⟨_,gc28BlockOrbit_start M⟩,
    fun _ b h => gc28BlockOrbit_closed M h b,
    fun _ k h => gc28BlockOrbit_reject_terminal M hc hsafe hs h k,
    gc28Orbit_start_outside M hc hsafe hs,
    gc28Orbit_actual8_outside M hc hsafe hs,
    gc28Orbit_actual28_image_outside M hc hsafe hs,
    gc28Orbit_actual28_final_outside M hc hsafe hs⟩

#print axioms gc28BlockOrbit
#print axioms gc28BlockOrbit_start
#print axioms gc28BlockOrbit_closed
#print axioms gc28BlockOrbit_reject_terminal
#print axioms gc28Actual_terminal_outside
#print axioms gcActual1_word
#print axioms gc28Orbit_start_outside
#print axioms gc28Orbit_actual8_outside
#print axioms gc28Orbit_actual28_image_outside
#print axioms gc28Orbit_actual28_final_outside
#print axioms gc28_block_action_nonalias
#print axioms original_gc28_orbit_constraints
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
