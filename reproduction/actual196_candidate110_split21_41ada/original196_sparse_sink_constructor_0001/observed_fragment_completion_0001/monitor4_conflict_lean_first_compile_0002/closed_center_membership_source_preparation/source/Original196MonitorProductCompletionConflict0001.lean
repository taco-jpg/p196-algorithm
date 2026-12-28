import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
Candidate-specific obstruction for the unexecuted canonical-monitor product
of finite-completion trial 0001. The nine lifted transition cells and the
three additional physical edges come from the saved minimal witness
658cbc0d87751640590110f94da2e975e6dd7ef7.
The original seed forces [1,7,11,10]/None. This candidate identifies its
terminal state with [10,0,0]/None; one canonical physical path then forces
[1,1,0]/Some0, which the existing safety checker rejects.
This excludes only the stated transition fragment and arbitrary final labels.
It is not a disproof of the original 196 conjecture or every monitor product.
Source-only; a separately reserved compiler/kernel/audit remains required.
-/
namespace Agent104.DFASafety.Original196MonitorProductCompletionConflict0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Nine cells of the fixed 4*q+m candidate. Other transitions and all final
labels remain arbitrary. The relevant states are (K,m3)=11495 and (616,m1)=2465. -/
structure FixedTransitionCells (M : DFA 11496) : Prop where
  c00 : M.step (0 : Fin 11496) 1 = (73 : Fin 11496)
  c01 : M.step (73 : Fin 11496) 7 = (77 : Fin 11496)
  c02 : M.step (77 : Fin 11496) 11 = (83 : Fin 11496)
  c03 : M.step (83 : Fin 11496) 10 = (11495 : Fin 11496)
  c04 : M.step (0 : Fin 11496) 10 = (63 : Fin 11496)
  c05 : M.step (63 : Fin 11496) 0 = (1979 : Fin 11496)
  c06 : M.step (1979 : Fin 11496) 0 = (11495 : Fin 11496)
  c07 : M.step (73 : Fin 11496) 1 = (909 : Fin 11496)
  c08 : M.step (909 : Fin 11496) 0 = (2465 : Fin 11496)

/-- The exact forced word, alias input and rejected output runs. -/
theorem fixed_fragment_runs (M : DFA 11496) (h : FixedTransitionCells M) :
    M.run M.start [1, 7, 11, 10] = (11495 : Fin 11496) ∧
    M.run M.start [10, 0, 0] = (11495 : Fin 11496) ∧
    M.run M.start [1, 1, 0] = (2465 : Fin 11496) := by
  refine ⟨?_, ?_, ?_⟩
  · change M.step (M.step (M.step (M.step (0 : Fin 11496) 1) 7) 11) 10 =
      (11495 : Fin 11496)
    rw [h.c00, h.c01, h.c02, h.c03]
  · change M.step (M.step (M.step (0 : Fin 11496) 10) 0) 0 =
      (11495 : Fin 11496)
    rw [h.c04, h.c05, h.c06]
  · change M.step (M.step (M.step (0 : Fin 11496) 1) 1) 0 =
      (2465 : Fin 11496)
    rw [h.c00, h.c07, h.c08]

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


/-- Reuse the nine saved Horn paths, transport the None label across the
fixed alias, then apply only edges 18, 93, 473 and terminal row 135.
The terminal extra is None; the output center is Some0. -/
theorem horn_forces_rejected_final (M : DFA 11496)
    (h : FixedTransitionCells M)
    (R : State → Fin 11496 → Fin 11496 → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.final (2465 : Fin 11496) (some 0) = true := by
  have runs := fixed_fragment_runs M h
  have forced := forced_word M R cert seed
  change M.final (M.run M.start [1, 7, 11, 10]) none = true at forced
  rw [runs.1] at forced
  have substitute : M.accepts ⟨[10, 0, 0], none⟩ := by
    change M.final (M.run M.start [10, 0, 0]) none = true
    rw [runs.2.1]
    exact forced
  have p0 := cert.starts 1 (by decide)
  have p1 := cert.edges
    (⟨Table.state1, 10, 1, Table.state5⟩ : Table.Edge)
    (by decide) _ _ p0
  have p2 := cert.edges
    (⟨Table.state5, 0, 1, Table.state25⟩ : Table.Edge)
    (by decide) _ _ p1
  have p3 := cert.edges
    (⟨Table.state25, 0, 0, Table.state25⟩ : Table.Edge)
    (by decide) _ _ p2
  have rejected_accept := cert.terminals
    (⟨Table.state25, none, none, (some 0)⟩ : Table.TerminalRow)
    (by decide) _ _ p3 substitute
  change M.final (M.run M.start [1, 1, 0]) (some 0) = true at rejected_accept
  rw [runs.2.2] at rejected_accept
  exact rejected_accept

/-- Every fixed cell uses a legal pair symbol. -/
private theorem alphabet_cells (M : DFA 11496) (h : FixedTransitionCells M) :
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

/-- Extract just the three-edge low-symbol path from the existing sparse
safety checker. This does not introduce another monitor soundness theorem. -/
private theorem safety_rejects_saved_word {N : Nat} (M : DFA N)
    (rows : List (SafetyRow N)) (hcheck : checkSparseSafety M rows = true) :
    ¬ M.accepts ⟨[1, 1, 0], some 0⟩ := by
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
  have s2 : (M.step (M.step M.start 1) 1, MonitorState.m1) ∈ rows :=
    step_mem (M.step M.start 1) .m1 ⟨1, by decide⟩ s1 (by decide)
  have s3 : (M.run M.start [1, 1, 0], MonitorState.m1) ∈ rows :=
    step_mem (M.step (M.step M.start 1) 1) .m1 ⟨0, by decide⟩ s2 (by decide)
  have hterminal := List.all_eq_true.mp
    (List.all_eq_true.mp hterminals
      (M.run M.start [1, 1, 0], MonitorState.m1) s3)
    (some 0) (by
      change (some 0 : Option Nat) ∈ centerSymbols
      decide)
  have hnot : (!(M.final (M.run M.start [1, 1, 0]) (some 0))) = true :=
    (boolImplies_iff _ _).mp hterminal (by
      change badTerminal MonitorState.m1 (some 0) = true
      decide)
  intro haccept
  change M.final (M.run M.start [1, 1, 0]) (some 0) = true at haccept
  simp only [haccept, Bool.not_true] at hnot
  cases hnot

/-- No arbitrary final labeling or stored sparse supports can certify
this fixed lifted fragment for the original seed. Other candidates remain open. -/
theorem fixed_fragment_no_sink_certificate (M : DFA 11496)
    (h : FixedTransitionCells M)
    (productRows : List (ProductRow 11496))
    (safetyRows : List (SafetyRow 11496)) :
    checkCertificate196WithSink M productRows safetyRows ≠ true := by
  intro hcheck
  simp only [checkCertificate196WithSink, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hhorn, hsafety⟩, hseed⟩
  let K := alphabetDFA M
  have cells : FixedTransitionCells K := alphabet_cells M h
  have cert : Horn K (fun s a b => productBit productRows s a b = true) :=
    (checkHorn_iff K (productBit productRows)).mp
      (sparse_horn_to_checkHorn K productRows hhorn)
  have forced : K.final (2465 : Fin 11496) (some 0) = true :=
    horn_forces_rejected_final K cells _ cert hseed
  have bad_accept : K.accepts ⟨[1, 1, 0], some 0⟩ := by
    change K.final (K.run K.start [1, 1, 0]) (some 0) = true
    rw [(fixed_fragment_runs K cells).2.2]
    exact forced
  exact safety_rejects_saved_word K (completeRows safetyRows)
    (checkSparseSafetyWithSink_sound K safetyRows hsafety) bad_accept

#print axioms fixed_fragment_runs
#print axioms horn_forces_rejected_final
#print axioms fixed_fragment_no_sink_certificate
end Agent104.DFASafety.Original196MonitorProductCompletionConflict0001
