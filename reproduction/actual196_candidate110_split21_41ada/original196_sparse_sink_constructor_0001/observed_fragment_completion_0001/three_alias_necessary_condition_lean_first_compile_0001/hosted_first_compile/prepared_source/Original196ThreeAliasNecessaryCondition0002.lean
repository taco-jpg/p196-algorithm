import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
Necessary three-word distinction for every state count in the original
sparse safety-sink checker. The previously verified canonical Horn and
safety paths are retained byte-for-byte. The new theorem abstracts away
all 42 fixed candidate transitions and the fixed 17496 state count.
It does not exclude every finite DFA and does not resolve P196.
-/
namespace Agent104.DFASafety.Original196ThreeAliasNecessaryCondition0002
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The exact three state collisions from the saved continuation witness. -/
def ThreeAliases {N : Nat} (M : DFA N) : Prop :=
  M.run M.start [5, 10, 7, 4] = M.run M.start [7, 1, 13] ∧
  M.run M.start [14, 3, 7] = M.run M.start [5, 17, 5] ∧
  M.run M.start [11, 14, 11] = M.run M.start [11, 11, 0, 11]

/-- The first eleven actual canonical Horn steps; the first nine-path
body is reused verbatim from the accepted run-alias source. -/
private theorem forced_word {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.accepts ⟨[5, 10, 7, 4], none⟩ := by
  have h1 : M.accepts ⟨[15], (some 16)⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 7, 15, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p0
    exact cert.terminals
      (⟨Table.state3, (some 18), none, (some 16)⟩ : Table.TerminalRow)
      (by decide) _ _ p1 seed
  have h2 : M.accepts ⟨[6, 13], none⟩ := by
    have p0 := cert.starts 1 (by decide)
    have p1 := cert.edges
      (⟨Table.state1, 15, 6, Table.state16⟩ : Table.Edge)
      (by decide) _ _ p0
    exact cert.terminals
      (⟨Table.state16, (some 16), (some 13), none⟩ : Table.TerminalRow)
      (by decide) _ _ p1 h1
  have h3 : M.accepts ⟨[13, 7], none⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 6, 13, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state3, 13, 7, Table.state24⟩ : Table.Edge)
      (by decide) _ _ p1
    exact cert.terminals
      (⟨Table.state24, none, none, none⟩ : Table.TerminalRow)
      (by decide) _ _ p2 h2
  have h4 : M.accepts ⟨[4, 11], (some 14)⟩ := by
    have p0 := cert.starts 1 (by decide)
    have p1 := cert.edges
      (⟨Table.state1, 13, 4, Table.state11⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state11, 7, 11, Table.state39⟩ : Table.Edge)
      (by decide) _ _ p1
    exact cert.terminals
      (⟨Table.state39, none, none, (some 14)⟩ : Table.TerminalRow)
      (by decide) _ _ p2 h3
  have h5 : M.accepts ⟨[9, 3], (some 10)⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 4, 9, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state3, 11, 3, Table.state24⟩ : Table.Edge)
      (by decide) _ _ p1
    exact cert.terminals
      (⟨Table.state24, (some 14), none, (some 10)⟩ : Table.TerminalRow)
      (by decide) _ _ p2 h4
  have h6 : M.accepts ⟨[18, 7], (some 0)⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 9, 18, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state2, 3, 7, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p1
    exact cert.terminals
      (⟨Table.state3, (some 10), none, (some 0)⟩ : Table.TerminalRow)
      (by decide) _ _ p2 h5
  have h7 : M.accepts ⟨[9, 16, 7], none⟩ := by
    have p0 := cert.starts 1 (by decide)
    have p1 := cert.edges
      (⟨Table.state1, 18, 9, Table.state21⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state21, 7, 16, Table.state39⟩ : Table.Edge)
      (by decide) _ _ p1
    exact cert.terminals
      (⟨Table.state39, (some 0), (some 7), none⟩ : Table.TerminalRow)
      (by decide) _ _ p2 h6
  have h8 : M.accepts ⟨[10, 6, 14], (some 14)⟩ := by
    have p0 := cert.starts 1 (by decide)
    have p1 := cert.edges
      (⟨Table.state1, 9, 10, Table.state4⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state4, 16, 6, Table.state17⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state17, 7, 14, Table.state39⟩ : Table.Edge)
      (by decide) _ _ p2
    exact cert.terminals
      (⟨Table.state39, none, none, (some 14)⟩ : Table.TerminalRow)
      (by decide) _ _ p3 h7
  have h9 : M.accepts ⟨[1, 7, 11, 10], none⟩ := by
    have p0 := cert.starts 1 (by decide)
    have p1 := cert.edges
      (⟨Table.state1, 10, 1, Table.state5⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state5, 6, 7, Table.state38⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state38, 14, 11, Table.state14⟩ : Table.Edge)
      (by decide) _ _ p2
    exact cert.terminals
      (⟨Table.state14, (some 14), (some 10), none⟩ : Table.TerminalRow)
      (by decide) _ _ p3 h8
  have h10 : M.accepts ⟨[2, 15, 3, 2], none⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 1, 2, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state2, 7, 15, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state3, 11, 3, Table.state24⟩ : Table.Edge)
      (by decide) _ _ p2
    have p4 := cert.edges
      (⟨Table.state24, 10, 2, Table.state24⟩ : Table.Edge)
      (by decide) _ _ p3
    exact cert.terminals
      (⟨Table.state24, none, none, none⟩ : Table.TerminalRow)
      (by decide) _ _ p4 h9
  have h11 : M.accepts ⟨[5, 10, 7, 4], none⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 2, 5, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state3, 15, 10, Table.state23⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state23, 3, 7, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p2
    have p4 := cert.edges
      (⟨Table.state2, 2, 4, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p3
    exact cert.terminals
      (⟨Table.state2, none, none, none⟩ : Table.TerminalRow)
      (by decide) _ _ p4 h10
  exact h11

/-- Canonical physical edges 12, 39, 63 and terminal 129. -/
private theorem first_alias_output {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (cert : Horn M R)
    (accepted : M.accepts ⟨[7, 1, 13], none⟩) :
    M.accepts ⟨[14, 3, 7], none⟩ := by
  have p0 := cert.starts 0 (by decide)
  have p1 := cert.edges
    (⟨Table.state0, 7, 14, Table.state2⟩ : Table.Edge)
    (by decide) _ _ p0
  have p2 := cert.edges
    (⟨Table.state2, 1, 3, Table.state3⟩ : Table.Edge)
    (by decide) _ _ p1
  have p3 := cert.edges
    (⟨Table.state3, 13, 7, Table.state24⟩ : Table.Edge)
    (by decide) _ _ p2
  exact cert.terminals
    (⟨Table.state24, none, none, none⟩ : Table.TerminalRow)
    (by decide) _ _ p3 accepted

/-- Canonical physical edges 9, 70, 445 and terminal 9. -/
private theorem second_alias_output {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (cert : Horn M R)
    (accepted : M.accepts ⟨[5, 17, 5], none⟩) :
    M.accepts ⟨[11, 14, 11], none⟩ := by
  have p0 := cert.starts 0 (by decide)
  have p1 := cert.edges
    (⟨Table.state0, 5, 11, Table.state3⟩ : Table.Edge)
    (by decide) _ _ p0
  have p2 := cert.edges
    (⟨Table.state3, 17, 14, Table.state23⟩ : Table.Edge)
    (by decide) _ _ p1
  have p3 := cert.edges
    (⟨Table.state23, 5, 11, Table.state2⟩ : Table.Edge)
    (by decide) _ _ p2
  exact cert.terminals
    (⟨Table.state2, none, none, none⟩ : Table.TerminalRow)
    (by decide) _ _ p3 accepted

/-- The saved four-step exceptional safety path, at arbitrary DFA size. -/
private theorem safety_rejects_saved_word {N : Nat} (M : DFA N)
    (rows : List (SafetyRow N)) (hcheck : checkSparseSafety M rows = true) :
    ¬ M.accepts ⟨[11, 11, 0, 11], none⟩ := by
  simp only [checkSparseSafety, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hstart, hsteps⟩, hterminals⟩
  have start_mem : (M.start, MonitorState.m0) ∈ rows :=
    of_decide_eq_true hstart
  have step_mem :
      ∀ (a : Fin N) (m : MonitorState) (q : Fin 19),
        (a, m) ∈ rows →
        pairAllowed (m == .m0) q.val = true →
        (M.step a q.val, monitorStep m q.val) ∈ rows := by
    intro a m q hrow hallowed
    have hq : q ∈ pairSymbols := List.mem_ofFn.mpr ⟨q, rfl⟩
    have hlocal := List.all_eq_true.mp
      (List.all_eq_true.mp hsteps (a, m) hrow) q hq
    have hnext : decide ((M.step a q.val, monitorStep m q.val) ∈ rows) = true := by
      simpa only [hallowed, if_true] using hlocal
    exact of_decide_eq_true hnext
  have s1 : (M.step M.start 11, MonitorState.m2) ∈ rows :=
    step_mem M.start .m0 ⟨11, by decide⟩ start_mem (by
      change pairAllowed true 11 = true
      decide)
  have s2 : (M.step (M.step M.start 11) 11, MonitorState.m2) ∈ rows :=
    step_mem (M.step M.start 11) .m2 ⟨11, by decide⟩ s1 (by
      change pairAllowed false 11 = true
      decide)
  have s3 : (M.step (M.step (M.step M.start 11) 11) 0, MonitorState.m2) ∈ rows :=
    step_mem (M.step (M.step M.start 11) 11) .m2 ⟨0, by decide⟩ s2 (by
      change pairAllowed false 0 = true
      decide)
  have s4 : (M.run M.start [11, 11, 0, 11], MonitorState.m2) ∈ rows :=
    step_mem (M.step (M.step (M.step M.start 11) 11) 0) .m2
      ⟨11, by decide⟩ s3 (by
        change pairAllowed false 11 = true
        decide)
  have hterminal := List.all_eq_true.mp
    (List.all_eq_true.mp hterminals
      (M.run M.start [11, 11, 0, 11], MonitorState.m2) s4)
    none (by simp [centerSymbols])
  have hnot : (!(M.final (M.run M.start [11, 11, 0, 11]) none)) = true :=
    (boolImplies_iff _ _).mp hterminal (by
      change badTerminal MonitorState.m2 none = true
      decide)
  intro haccept
  change M.final (M.run M.start [11, 11, 0, 11]) none = true at haccept
  simp only [haccept, Bool.not_true] at hnot
  cases hnot

theorem no_sink_from_three_aliases {N : Nat} (M : DFA N)
    (haliases : ThreeAliases M)
    (productRows : List (ProductRow N))
    (safetyRows : List (SafetyRow N)) :
    checkCertificate196WithSink M productRows safetyRows ≠ true := by
  intro hcheck
  have aliases := haliases
  simp only [checkCertificate196WithSink, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hhorn, hsafety⟩, hseed⟩
  let K := alphabetDFA M
  have cert : Horn K (fun s a b => productBit productRows s a b = true) :=
    (checkHorn_iff K (productBit productRows)).mp
      (sparse_horn_to_checkHorn K productRows hhorn)
  have h1 : K.run K.start [5, 10, 7, 4] = K.run K.start [7, 1, 13] := by
    change M.run M.start [5, 10, 7, 4] = M.run M.start [7, 1, 13]
    exact aliases.1
  have h2 : K.run K.start [14, 3, 7] = K.run K.start [5, 17, 5] := by
    change M.run M.start [14, 3, 7] = M.run M.start [5, 17, 5]
    exact aliases.2.1
  have h3 : K.run K.start [11, 14, 11] = K.run K.start [11, 11, 0, 11] := by
    change M.run M.start [11, 14, 11] = M.run M.start [11, 11, 0, 11]
    exact aliases.2.2
  have forced := forced_word K _ cert hseed
  have first_alias : K.accepts ⟨[7, 1, 13], none⟩ := by
    change K.final (K.run K.start [5, 10, 7, 4]) none = true at forced
    change K.final (K.run K.start [7, 1, 13]) none = true
    rw [h1] at forced
    exact forced
  have first_output := first_alias_output K _ cert first_alias
  have second_alias : K.accepts ⟨[5, 17, 5], none⟩ := by
    change K.final (K.run K.start [14, 3, 7]) none = true at first_output
    change K.final (K.run K.start [5, 17, 5]) none = true
    rw [h2] at first_output
    exact first_output
  have second_output := second_alias_output K _ cert second_alias
  have bad_accept : K.accepts ⟨[11, 11, 0, 11], none⟩ := by
    change K.final (K.run K.start [11, 14, 11]) none = true at second_output
    change K.final (K.run K.start [11, 11, 0, 11]) none = true
    rw [h3] at second_output
    exact second_output
  exact safety_rejects_saved_word K (completeRows safetyRows)
    (checkSparseSafetyWithSink_sound K safetyRows hsafety) bad_accept


/-- Every successful original seed certificate must distinguish at least
one of the three word pairs, independently of its number of states. -/
theorem necessary_distinction {N : Nat} (M : DFA N)
    (productRows : List (ProductRow N))
    (safetyRows : List (SafetyRow N))
    (hcheck : checkCertificate196WithSink M productRows safetyRows = true) :
    ¬ ThreeAliases M := by
  intro h
  exact no_sink_from_three_aliases M h productRows safetyRows hcheck

#print axioms necessary_distinction
end Agent104.DFASafety.Original196ThreeAliasNecessaryCondition0002
