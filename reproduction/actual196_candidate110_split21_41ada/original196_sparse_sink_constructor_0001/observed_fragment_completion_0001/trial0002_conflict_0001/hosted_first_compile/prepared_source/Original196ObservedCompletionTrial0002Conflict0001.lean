import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
Eight-cell obstruction for finite-completion trial 0002.
The saved conflict is f59e42daa1fe1c5beba8b79b036003b492129c46.
Only eight of its 28 recorded transition cells are needed: the four cells
of the forced [2,15,3,2]/None word and the four cells of the rejected
[1,0,1,8]/None word. The nine initial Horn paths are reused literally from
the repaired trial0001 source, followed by the saved tenth physical path.
The result is conditional on these cells and excludes arbitrary final labels
and sparse Sink supports for this fragment. It does not resolve P196.
This source requires genuine compilation, kernel verification and axiom audit.
-/
namespace Agent104.DFASafety.Original196ObservedCompletionTrial0002Conflict0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Eight sufficient transition assumptions. Other cells and all final
labels are arbitrary; the other 20 saved cells are not hypotheses. -/
structure FixedTransitionCells (M : DFA 8495) : Prop where
  c00 : M.step (0 : Fin 8495) 2 = (22 : Fin 8495)
  c01 : M.step (22 : Fin 8495) 15 = (23 : Fin 8495)
  c02 : M.step (23 : Fin 8495) 3 = (24 : Fin 8495)
  c03 : M.step (24 : Fin 8495) 2 = (8494 : Fin 8495)
  c04 : M.step (0 : Fin 8495) 1 = (18 : Fin 8495)
  c05 : M.step (18 : Fin 8495) 0 = (545 : Fin 8495)
  c06 : M.step (545 : Fin 8495) 1 = (2389 : Fin 8495)
  c07 : M.step (2389 : Fin 8495) 8 = (8494 : Fin 8495)

/-- The forced and rejected words meet at the same finite DFA state. -/
theorem fixed_fragment_runs (M : DFA 8495) (h : FixedTransitionCells M) :
    M.run M.start [2, 15, 3, 2] = (8494 : Fin 8495) ∧
    M.run M.start [1, 0, 1, 8] = (8494 : Fin 8495) := by
  constructor
  · change M.step (M.step (M.step (M.step (0 : Fin 8495) 2) 15) 3) 2 =
      (8494 : Fin 8495)
    rw [h.c00, h.c01, h.c02, h.c03]
  · change M.step (M.step (M.step (M.step (0 : Fin 8495) 1) 0) 1) 8 =
      (8494 : Fin 8495)
    rw [h.c04, h.c05, h.c06, h.c07]

/-- Compose only the ten witnessed physical paths, using the existing
canonical Horn edge and terminal clauses. The optional extra is consumed
once on the output side by Horn.terminals. -/
private theorem forced_word {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.accepts ⟨[2, 15, 3, 2], none⟩ := by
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
  exact h10

/-- For any final labeling, the original seed and canonical Horn clauses
force the saved completion-state None slot to be true. -/
theorem horn_forces_completion_final (M : DFA 8495)
    (h : FixedTransitionCells M)
    (R : State → Fin 8495 → Fin 8495 → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.final (8494 : Fin 8495) none = true := by
  have forced := forced_word M R cert seed
  change M.final (M.run M.start [2, 15, 3, 2]) none = true at forced
  rw [(fixed_fragment_runs M h).1] at forced
  exact forced

/-- Alphabet totalization preserves each of the eight legal-symbol cells. -/
private theorem alphabet_cells (M : DFA 8495) (h : FixedTransitionCells M) :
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

/-- The exact saved low-symbol safety path is rejected by the existing
sparse checker. This is a four-step local extraction, not a new monitor
soundness theorem or a dense Fin-state enumeration. -/
private theorem safety_rejects_saved_word {N : Nat} (M : DFA N)
    (rows : List (SafetyRow N)) (hcheck : checkSparseSafety M rows = true) :
    ¬ M.accepts ⟨[1, 0, 1, 8], none⟩ := by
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
  have s4 : (M.run M.start [1, 0, 1, 8], MonitorState.m1) ∈ rows :=
    step_mem (M.step (M.step (M.step M.start 1) 0) 1) .m1
      ⟨8, by decide⟩ s3 (by decide)
  have hterminal := List.all_eq_true.mp
    (List.all_eq_true.mp hterminals
      (M.run M.start [1, 0, 1, 8], MonitorState.m1) s4)
    none (by simp [centerSymbols])
  have hnot : (!(M.final (M.run M.start [1, 0, 1, 8]) none)) = true :=
    (boolImplies_iff _ _).mp hterminal (by
      change badTerminal MonitorState.m1 none = true
      decide)
  intro haccept
  change M.final (M.run M.start [1, 0, 1, 8]) none = true at haccept
  simp only [haccept, Bool.not_true] at hnot
  cases hnot

/-- No choice of final labels or stored product/safety supports can make
the original Sink certificate pass for a DFA satisfying these fixed cells.
This says nothing about any other transition completion or the conjecture. -/
theorem fixed_fragment_no_sink_certificate (M : DFA 8495)
    (h : FixedTransitionCells M)
    (productRows : List (ProductRow 8495))
    (safetyRows : List (SafetyRow 8495)) :
    checkCertificate196WithSink M productRows safetyRows ≠ true := by
  intro hcheck
  simp only [checkCertificate196WithSink, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hhorn, hsafety⟩, hseed⟩
  let K := alphabetDFA M
  have cells : FixedTransitionCells K := alphabet_cells M h
  have cert : Horn K (fun s a b => productBit productRows s a b = true) :=
    (checkHorn_iff K (productBit productRows)).mp
      (sparse_horn_to_checkHorn K productRows hhorn)
  have forced : K.final (8494 : Fin 8495) none = true :=
    horn_forces_completion_final K cells _ cert hseed
  have bad_accept : K.accepts ⟨[1, 0, 1, 8], none⟩ := by
    change K.final (K.run K.start [1, 0, 1, 8]) none = true
    rw [(fixed_fragment_runs K cells).2]
    exact forced
  exact safety_rejects_saved_word K (completeRows safetyRows)
    (checkSparseSafetyWithSink_sound K safetyRows hsafety) bad_accept

#print axioms fixed_fragment_runs
#print axioms horn_forces_completion_final
#print axioms fixed_fragment_no_sink_certificate
end Agent104.DFASafety.Original196ObservedCompletionTrial0002Conflict0001
