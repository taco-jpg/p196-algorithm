import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
Candidate-specific obstruction for finite-completion trial 0001.
The 24 transition cells and the nine physical paths are copied from the
saved witness d6f6cf92b77c546de177ffb15de3c16ee46174e8. This module does
not assert a counterexample to the original 196 conjecture. It excludes
only final labelings and Sink certificates for the fixed transition fragment.
The source is uncompiled until a separately reserved actual compilation.
-/
namespace Agent104.DFASafety.Original196ObservedCompletionConflict0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- No behavior outside these 24 cells is constrained. In particular, the
completion state 2873 is a DFA state, not the monitor state m3. -/
structure FixedTransitionCells (M : DFA 2874) : Prop where
  c00 : M.step (0 : Fin 2874) 1 = (18 : Fin 2874)
  c01 : M.step (0 : Fin 2874) 4 = (7 : Fin 2874)
  c02 : M.step (0 : Fin 2874) 6 = (3 : Fin 2874)
  c03 : M.step (0 : Fin 2874) 7 = (1 : Fin 2874)
  c04 : M.step (0 : Fin 2874) 9 = (9 : Fin 2874)
  c05 : M.step (0 : Fin 2874) 10 = (15 : Fin 2874)
  c06 : M.step (0 : Fin 2874) 13 = (5 : Fin 2874)
  c07 : M.step (0 : Fin 2874) 15 = (2 : Fin 2874)
  c08 : M.step (0 : Fin 2874) 18 = (11 : Fin 2874)
  c09 : M.step (3 : Fin 2874) 13 = (4 : Fin 2874)
  c10 : M.step (5 : Fin 2874) 7 = (6 : Fin 2874)
  c11 : M.step (7 : Fin 2874) 11 = (8 : Fin 2874)
  c12 : M.step (9 : Fin 2874) 3 = (10 : Fin 2874)
  c13 : M.step (9 : Fin 2874) 16 = (13 : Fin 2874)
  c14 : M.step (11 : Fin 2874) 7 = (12 : Fin 2874)
  c15 : M.step (13 : Fin 2874) 7 = (14 : Fin 2874)
  c16 : M.step (15 : Fin 2874) 6 = (16 : Fin 2874)
  c17 : M.step (16 : Fin 2874) 14 = (17 : Fin 2874)
  c18 : M.step (18 : Fin 2874) 0 = (224 : Fin 2874)
  c19 : M.step (18 : Fin 2874) 7 = (19 : Fin 2874)
  c20 : M.step (19 : Fin 2874) 11 = (20 : Fin 2874)
  c21 : M.step (20 : Fin 2874) 10 = (2873 : Fin 2874)
  c22 : M.step (224 : Fin 2874) 1 = (618 : Fin 2874)
  c23 : M.step (618 : Fin 2874) 7 = (2873 : Fin 2874)

/-- The two distinct saved words meet at the same finite DFA state. -/
theorem fixed_fragment_runs (M : DFA 2874) (h : FixedTransitionCells M) :
    M.run M.start [1, 7, 11, 10] = (2873 : Fin 2874) ∧
    M.run M.start [1, 0, 1, 7] = (2873 : Fin 2874) := by
  constructor
  · change M.step (M.step (M.step (M.step (0 : Fin 2874) 1) 7) 11) 10 =
      (2873 : Fin 2874)
    rw [h.c00, h.c19, h.c20, h.c21]
  · change M.step (M.step (M.step (M.step (0 : Fin 2874) 1) 0) 1) 7 =
      (2873 : Fin 2874)
    rw [h.c00, h.c18, h.c22, h.c23]

/-- Compose only the nine witnessed physical paths, using the existing
canonical Horn edge and terminal clauses. The optional extra is consumed
once on the output side by Horn.terminals. -/
private theorem forced_word {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.accepts ⟨[1, 7, 11, 10], none⟩ := by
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
  exact h9

/-- For any final labeling, the original seed and canonical Horn clauses
force the saved completion-state None slot to be true. -/
theorem horn_forces_completion_final (M : DFA 2874)
    (h : FixedTransitionCells M)
    (R : State → Fin 2874 → Fin 2874 → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.final (2873 : Fin 2874) none = true := by
  have forced := forced_word M R cert seed
  change M.final (M.run M.start [1, 7, 11, 10]) none = true at forced
  rw [(fixed_fragment_runs M h).1] at forced
  exact forced

/-- Alphabet totalization preserves every recorded legal-symbol cell. -/
private theorem alphabet_cells (M : DFA 2874) (h : FixedTransitionCells M) :
    FixedTransitionCells (alphabetDFA M) := by
  constructor
  · simpa [alphabetDFA] using h.c00
  · simpa [alphabetDFA] using h.c01
  · simpa [alphabetDFA] using h.c02
  · simpa [alphabetDFA] using h.c03
  · simpa [alphabetDFA] using h.c04
  · simpa [alphabetDFA] using h.c05
  · simpa [alphabetDFA] using h.c06
  · simpa [alphabetDFA] using h.c07
  · simpa [alphabetDFA] using h.c08
  · simpa [alphabetDFA] using h.c09
  · simpa [alphabetDFA] using h.c10
  · simpa [alphabetDFA] using h.c11
  · simpa [alphabetDFA] using h.c12
  · simpa [alphabetDFA] using h.c13
  · simpa [alphabetDFA] using h.c14
  · simpa [alphabetDFA] using h.c15
  · simpa [alphabetDFA] using h.c16
  · simpa [alphabetDFA] using h.c17
  · simpa [alphabetDFA] using h.c18
  · simpa [alphabetDFA] using h.c19
  · simpa [alphabetDFA] using h.c20
  · simpa [alphabetDFA] using h.c21
  · simpa [alphabetDFA] using h.c22
  · simpa [alphabetDFA] using h.c23

/-- The exact saved low-symbol safety path is rejected by the existing
sparse checker. This is a four-step local extraction, not a new monitor
soundness theorem or a dense Fin-state enumeration. -/
private theorem safety_rejects_saved_word {N : Nat} (M : DFA N)
    (rows : List (SafetyRow N)) (hcheck : checkSparseSafety M rows = true) :
    ¬ M.accepts ⟨[1, 0, 1, 7], none⟩ := by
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
  have s1 : (M.step M.start 1, MonitorState.m1) ∈ rows :=
    step_mem M.start .m0 ⟨1, by decide⟩ start_mem (by decide)
  have s2 : (M.step (M.step M.start 1) 0, MonitorState.m1) ∈ rows :=
    step_mem (M.step M.start 1) .m1 ⟨0, by decide⟩ s1 (by decide)
  have s3 : (M.step (M.step (M.step M.start 1) 0) 1, MonitorState.m1) ∈ rows :=
    step_mem (M.step (M.step M.start 1) 0) .m1 ⟨1, by decide⟩ s2 (by decide)
  have s4 : (M.run M.start [1, 0, 1, 7], MonitorState.m1) ∈ rows :=
    step_mem (M.step (M.step (M.step M.start 1) 0) 1) .m1
      ⟨7, by decide⟩ s3 (by decide)
  have hterminal := List.all_eq_true.mp
    (List.all_eq_true.mp hterminals
      (M.run M.start [1, 0, 1, 7], MonitorState.m1) s4)
    none (by simp [centerSymbols])
  have hnot : (!(M.final (M.run M.start [1, 0, 1, 7]) none)) = true :=
    (boolImplies_iff _ _).mp hterminal (by
      change badTerminal MonitorState.m1 none = true
      decide)
  intro haccept
  change M.final (M.run M.start [1, 0, 1, 7]) none = true at haccept
  simp only [haccept, Bool.not_true] at hnot
  cases hnot

/-- No choice of final labels or stored product/safety supports can make
the original Sink certificate pass for a DFA satisfying these fixed cells.
This says nothing about any other transition completion or the conjecture. -/
theorem fixed_fragment_no_sink_certificate (M : DFA 2874)
    (h : FixedTransitionCells M)
    (productRows : List (ProductRow 2874))
    (safetyRows : List (SafetyRow 2874)) :
    checkCertificate196WithSink M productRows safetyRows ≠ true := by
  intro hcheck
  simp only [checkCertificate196WithSink, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hhorn, hsafety⟩, hseed⟩
  let K := alphabetDFA M
  have cells : FixedTransitionCells K := alphabet_cells M h
  have cert : Horn K (fun s a b => productBit productRows s a b = true) :=
    (checkHorn_iff K (productBit productRows)).mp
      (sparse_horn_to_checkHorn K productRows hhorn)
  have forced : K.final (2873 : Fin 2874) none = true :=
    horn_forces_completion_final K cells _ cert hseed
  have bad_accept : K.accepts ⟨[1, 0, 1, 7], none⟩ := by
    change K.final (K.run K.start [1, 0, 1, 7]) none = true
    rw [(fixed_fragment_runs K cells).2]
    exact forced
  exact safety_rejects_saved_word K (completeRows safetyRows)
    (checkSparseSafetyWithSink_sound K safetyRows hsafety) bad_accept

#print axioms fixed_fragment_runs
#print axioms horn_forces_completion_final
#print axioms fixed_fragment_no_sink_certificate
end Agent104.DFASafety.Original196ObservedCompletionConflict0001
