import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
Thirteen-cell obstruction for the saved reachable-filter36 product trial.
The exact saved diagnosis is fa30f87269b099999083c6dff1195036386265af.
Seven cells identify the first Horn-forced word with [5,12,5]/None at
state 1026. Six additional cells identify [11,4,11]/None and the
bad-monitor word [11,0,0,11]/None at state 2773. The first nine physical
Horn paths are copied literally from the repaired trial0001 source.
A tenth witnessed path follows the alias; no complete trial is evaluated.
Only these 13 of the 30 recorded cells are hypotheses. All other
transitions, final labels, and sparse supports remain arbitrary.
This is a candidate-fragment obstruction, not a resolution of P196.
The source remains uncompiled pending genuine kernel verification.
-/
namespace Agent104.DFASafety.Original196ReachableFilter36Conflict0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Thirteen sufficient cells. No other transition or final label is
constrained. The finite states 1026 and 2773 are DFA coordinates, distinct
from the canonical safety-monitor sink m3. -/
structure FixedTransitionCells (M : DFA 2907) : Prop where
  c00 : M.step (0 : Fin 2907) 1 = (2 : Fin 2907)
  c01 : M.step (2 : Fin 2907) 7 = (27 : Fin 2907)
  c02 : M.step (27 : Fin 2907) 11 = (506 : Fin 2907)
  c03 : M.step (506 : Fin 2907) 10 = (1026 : Fin 2907)
  c04 : M.step (0 : Fin 2907) 5 = (6 : Fin 2907)
  c05 : M.step (6 : Fin 2907) 12 = (108 : Fin 2907)
  c06 : M.step (108 : Fin 2907) 5 = (1026 : Fin 2907)
  c07 : M.step (0 : Fin 2907) 11 = (12 : Fin 2907)
  c08 : M.step (12 : Fin 2907) 4 = (214 : Fin 2907)
  c09 : M.step (214 : Fin 2907) 11 = (2773 : Fin 2907)
  c10 : M.step (12 : Fin 2907) 0 = (210 : Fin 2907)
  c11 : M.step (210 : Fin 2907) 0 = (2876 : Fin 2907)
  c12 : M.step (2876 : Fin 2907) 11 = (2773 : Fin 2907)

/-- The intermediate alias and the final forced/rejected pair are exact. -/
theorem fixed_fragment_runs (M : DFA 2907) (h : FixedTransitionCells M) :
    M.run M.start [1, 7, 11, 10] = (1026 : Fin 2907) ∧
    M.run M.start [5, 12, 5] = (1026 : Fin 2907) ∧
    M.run M.start [11, 4, 11] = (2773 : Fin 2907) ∧
    M.run M.start [11, 0, 0, 11] = (2773 : Fin 2907) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change M.step (M.step (M.step (M.step (0 : Fin 2907) 1) 7) 11) 10 =
      (1026 : Fin 2907)
    rw [h.c00, h.c01, h.c02, h.c03]
  · change M.step (M.step (M.step (0 : Fin 2907) 5) 12) 5 =
      (1026 : Fin 2907)
    rw [h.c04, h.c05, h.c06]
  · change M.step (M.step (M.step (0 : Fin 2907) 11) 4) 11 =
      (2773 : Fin 2907)
    rw [h.c07, h.c08, h.c09]
  · change M.step (M.step (M.step (M.step (0 : Fin 2907) 11) 0) 0) 11 =
      (2773 : Fin 2907)
    rw [h.c07, h.c10, h.c11, h.c12]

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

/-- The nine canonical Horn paths force the first word. Its fixed alias
supplies the input of the saved root-0 path with edges 9, 60, and 445 and
terminal 9. This forces the final None slot for any final labeling. -/
theorem horn_forces_completion_final (M : DFA 2907)
    (h : FixedTransitionCells M)
    (R : State → Fin 2907 → Fin 2907 → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.final (2773 : Fin 2907) none = true := by
  have runs := fixed_fragment_runs M h
  have first_forced := forced_word M R cert seed
  have aliased : M.accepts ⟨[5, 12, 5], none⟩ := by
    change M.final (M.run M.start [1, 7, 11, 10]) none = true at first_forced
    rw [runs.1] at first_forced
    change M.final (M.run M.start [5, 12, 5]) none = true
    rw [runs.2.1]
    exact first_forced
  have next_forced : M.accepts ⟨[11, 4, 11], none⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 5, 11, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state3, 12, 4, Table.state23⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state23, 5, 11, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p2
    exact cert.terminals
      (⟨Table.state2, none, none, none⟩ : Table.TerminalRow)
      (by decide) _ _ p3 aliased
  change M.final (M.run M.start [11, 4, 11]) none = true at next_forced
  rw [runs.2.2.1] at next_forced
  exact next_forced

/-- Alphabet totalization preserves all 13 legal-symbol cells. -/
private theorem alphabet_cells (M : DFA 2907) (h : FixedTransitionCells M) :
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

/-- The exact saved exceptional-symbol safety path is rejected by the existing
sparse checker. This is a four-step local extraction, not a new monitor
soundness theorem or a dense Fin-state enumeration. -/
private theorem safety_rejects_saved_word {N : Nat} (M : DFA N)
    (rows : List (SafetyRow N)) (hcheck : checkSparseSafety M rows = true) :
    ¬ M.accepts ⟨[11, 0, 0, 11], none⟩ := by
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
  have s2 : (M.step (M.step M.start 11) 0, MonitorState.m2) ∈ rows :=
    step_mem (M.step M.start 11) .m2 ⟨0, by decide⟩ s1 (by
      change pairAllowed false 0 = true
      decide)
  have s3 : (M.step (M.step (M.step M.start 11) 0) 0, MonitorState.m2) ∈ rows :=
    step_mem (M.step (M.step M.start 11) 0) .m2 ⟨0, by decide⟩ s2 (by
      change pairAllowed false 0 = true
      decide)
  have s4 : (M.run M.start [11, 0, 0, 11], MonitorState.m2) ∈ rows :=
    step_mem (M.step (M.step (M.step M.start 11) 0) 0) .m2
      ⟨11, by decide⟩ s3 (by
        change pairAllowed false 11 = true
        decide)
  have hterminal := List.all_eq_true.mp
    (List.all_eq_true.mp hterminals
      (M.run M.start [11, 0, 0, 11], MonitorState.m2) s4)
    none (by simp [centerSymbols])
  have hnot : (!(M.final (M.run M.start [11, 0, 0, 11]) none)) = true :=
    (boolImplies_iff _ _).mp hterminal (by
      change badTerminal MonitorState.m2 none = true
      decide)
  intro haccept
  change M.final (M.run M.start [11, 0, 0, 11]) none = true at haccept
  simp only [haccept, Bool.not_true] at hnot
  cases hnot

/-- No choice of final labels or stored product/safety supports can make
the original Sink certificate pass for a DFA satisfying these fixed cells.
This says nothing about any other transition completion or the conjecture. -/
theorem fixed_fragment_no_sink_certificate (M : DFA 2907)
    (h : FixedTransitionCells M)
    (productRows : List (ProductRow 2907))
    (safetyRows : List (SafetyRow 2907)) :
    checkCertificate196WithSink M productRows safetyRows ≠ true := by
  intro hcheck
  simp only [checkCertificate196WithSink, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hhorn, hsafety⟩, hseed⟩
  let K := alphabetDFA M
  have cells : FixedTransitionCells K := alphabet_cells M h
  have cert : Horn K (fun s a b => productBit productRows s a b = true) :=
    (checkHorn_iff K (productBit productRows)).mp
      (sparse_horn_to_checkHorn K productRows hhorn)
  have forced : K.final (2773 : Fin 2907) none = true :=
    horn_forces_completion_final K cells _ cert hseed
  have bad_accept : K.accepts ⟨[11, 0, 0, 11], none⟩ := by
    change K.final (K.run K.start [11, 0, 0, 11]) none = true
    rw [(fixed_fragment_runs K cells).2.2.2]
    exact forced
  exact safety_rejects_saved_word K (completeRows safetyRows)
    (checkSparseSafetyWithSink_sound K safetyRows hsafety) bad_accept

#print axioms fixed_fragment_runs
#print axioms horn_forces_completion_final
#print axioms fixed_fragment_no_sink_certificate
end Agent104.DFASafety.Original196ReachableFilter36Conflict0001
