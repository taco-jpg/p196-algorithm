import HCFreeBlockOrbit
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Uniform actual-orbit restriction for every time and literal prefix,
    rather than only the isolated actual t8 occurrence. -/
theorem gcActual_suffix14_outside (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (t : Nat) (xs : List Nat) (he : actualWord t=⟨xs++[14],some 14⟩) :
    ¬gcBlockOrbit M (M.run M.start xs) := by
  intro hmem
  have hr := (gcBlockOrbit_reject_suffix M hc hsafe hs hmem).1
  have ha := actual_accepts_every M hc hs t
  rw [he] at ha
  change M.final (M.run M.start (xs++[14])) (some 14)=true at ha
  rw [DFA.run_append,hr] at ha
  contradiction

theorem gcActual_suffix1414_outside (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (t : Nat) (xs : List Nat) (he : actualWord t=⟨xs++[14,14],some 4⟩) :
    ¬gcBlockOrbit M (M.run M.start xs) := by
  intro hmem
  have hr := (gcBlockOrbit_reject_suffix M hc hsafe hs hmem).2
  have ha := actual_accepts_every M hc hs t
  rw [he] at ha
  change M.final (M.run M.start (xs++[14,14])) (some 4)=true at ha
  rw [DFA.run_append,hr] at ha
  contradiction

/-- An actual occurrence premise of either forbidden terminal
    suffix is incompatible with a forced block-orbit alias. The
    premise is explicitly not established by finite observations. -/
theorem no_original_if_actual_block_alias (M : DFA J)
    (halias : ∃ t : Nat, ∃ xs : List Nat, gcBlockOrbit M (M.run M.start xs) ∧
      (actualWord t=⟨xs++[14],some 14⟩ ∨ actualWord t=⟨xs++[14,14],some 4⟩)) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  obtain ⟨t,xs,hmem,he|he⟩ := halias
  · exact gcActual_suffix14_outside M hc hsafe hs t xs he hmem
  · exact gcActual_suffix1414_outside M hc hsafe hs t xs he hmem

/-- Exact forcing criterion: it suffices for the actual prefix
    action to coincide at the state after 4 with the positive
    block-generated action, regardless of all other DFA behavior. -/
theorem gcActual_block_action_alias_rejected (M : DFA J)
    (t : Nat) (xs : List Nat) (bs : List Bool)
    (he : M.run M.start xs=M.run (M.run M.start [4]) (gcFreeBody bs))
    (ht : actualWord t=⟨xs++[14],some 14⟩ ∨ actualWord t=⟨xs++[14,14],some 4⟩) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  apply no_original_if_actual_block_alias M
  refine ⟨t,xs,⟨bs,?_⟩,ht⟩
  rw [DFA.run_append,←he]

#print axioms gcActual_suffix14_outside
#print axioms gcActual_suffix1414_outside
#print axioms no_original_if_actual_block_alias
#print axioms gcActual_block_action_alias_rejected
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
