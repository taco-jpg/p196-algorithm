import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
The complete saved continuation conflict forced112/forbidden6228 fixes
42 used transition cells of a 17496-state candidate. Eleven canonical Horn
steps reach [5,10,7,4]/None, then two canonical paths transport acceptance
across exact candidate aliases to [11,14,11]/None. The latter shares its
DFA state with the rejected monitor word [11,11,0,11]/None.
All final labels and unlisted transition cells remain arbitrary.
This is a candidate-specific obstruction, not a disproof of P196.
Source only until separate actual compiler, kernel and fresh axiom audit.
-/
namespace Agent104.DFASafety.Original196RecurrentProductContinuationConflict0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every transition cell used by the complete saved witness. The six
completion edges are retained alongside all 36 observed edges. Final labels,
all other transitions, and the sparse supports remain arbitrary. -/
structure FixedFragment (M : DFA 17496) : Prop where
  step_0_1 : M.step (0 : Fin 17496) 1 = (13 : Fin 17496)
  step_0_2 : M.step (0 : Fin 17496) 2 = (18 : Fin 17496)
  step_0_4 : M.step (0 : Fin 17496) 4 = (32 : Fin 17496)
  step_0_5 : M.step (0 : Fin 17496) 5 = (36 : Fin 17496)
  step_0_6 : M.step (0 : Fin 17496) 6 = (44 : Fin 17496)
  step_0_7 : M.step (0 : Fin 17496) 7 = (48 : Fin 17496)
  step_0_9 : M.step (0 : Fin 17496) 9 = (60 : Fin 17496)
  step_0_10 : M.step (0 : Fin 17496) 10 = (67 : Fin 17496)
  step_0_11 : M.step (0 : Fin 17496) 11 = (72 : Fin 17496)
  step_0_13 : M.step (0 : Fin 17496) 13 = (86 : Fin 17496)
  step_0_14 : M.step (0 : Fin 17496) 14 = (90 : Fin 17496)
  step_0_15 : M.step (0 : Fin 17496) 15 = (96 : Fin 17496)
  step_0_18 : M.step (0 : Fin 17496) 18 = (114 : Fin 17496)
  step_13_7 : M.step (13 : Fin 17496) 7 = (163 : Fin 17496)
  step_18_15 : M.step (18 : Fin 17496) 15 = (324 : Fin 17496)
  step_32_11 : M.step (32 : Fin 17496) 11 = (530 : Fin 17496)
  step_36_10 : M.step (36 : Fin 17496) 10 = (637 : Fin 17496)
  step_36_17 : M.step (36 : Fin 17496) 17 = (678 : Fin 17496)
  step_44_13 : M.step (44 : Fin 17496) 13 = (768 : Fin 17496)
  step_48_1 : M.step (48 : Fin 17496) 1 = (811 : Fin 17496)
  step_60_3 : M.step (60 : Fin 17496) 3 = (1050 : Fin 17496)
  step_60_16 : M.step (60 : Fin 17496) 16 = (1128 : Fin 17496)
  step_67_6 : M.step (67 : Fin 17496) 6 = (1186 : Fin 17496)
  step_72_11 : M.step (72 : Fin 17496) 11 = (1326 : Fin 17496)
  step_72_14 : M.step (72 : Fin 17496) 14 = (1344 : Fin 17496)
  step_86_7 : M.step (86 : Fin 17496) 7 = (1532 : Fin 17496)
  step_90_3 : M.step (90 : Fin 17496) 3 = (1620 : Fin 17496)
  step_114_7 : M.step (114 : Fin 17496) 7 = (2100 : Fin 17496)
  step_163_11 : M.step (163 : Fin 17496) 11 = (3037 : Fin 17496)
  step_324_3 : M.step (324 : Fin 17496) 3 = (6066 : Fin 17496)
  step_637_7 : M.step (637 : Fin 17496) 7 = (11833 : Fin 17496)
  step_678_5 : M.step (678 : Fin 17496) 5 = (6156 : Fin 17496)
  step_811_13 : M.step (811 : Fin 17496) 13 = (6160 : Fin 17496)
  step_1128_7 : M.step (1128 : Fin 17496) 7 = (16404 : Fin 17496)
  step_1186_14 : M.step (1186 : Fin 17496) 14 = (17068 : Fin 17496)
  step_1326_0 : M.step (1326 : Fin 17496) 0 = (17298 : Fin 17496)
  step_1344_11 : M.step (1344 : Fin 17496) 11 = (16650 : Fin 17496)
  step_1620_7 : M.step (1620 : Fin 17496) 7 = (6156 : Fin 17496)
  step_3037_10 : M.step (3037 : Fin 17496) 10 = (17448 : Fin 17496)
  step_6066_2 : M.step (6066 : Fin 17496) 2 = (17466 : Fin 17496)
  step_11833_4 : M.step (11833 : Fin 17496) 4 = (6160 : Fin 17496)
  step_17298_11 : M.step (17298 : Fin 17496) 11 = (16650 : Fin 17496)

/-- The three state aliases used by the actual forced/safety ancestry. -/
private theorem fragment_aliases (M : DFA 17496) (h : FixedFragment M) :
    M.run M.start [5, 10, 7, 4] = M.run M.start [7, 1, 13] ∧
    M.run M.start [14, 3, 7] = M.run M.start [5, 17, 5] ∧
    M.run M.start [11, 14, 11] = M.run M.start [11, 11, 0, 11] := by
  have forced_run : M.run M.start [5, 10, 7, 4] = (6160 : Fin 17496) := by
    change (M.step (M.step (M.step (M.step (0 : Fin 17496) 5) 10) 7) 4) = _
    rw [h.step_0_5, h.step_36_10, h.step_637_7, h.step_11833_4]
  have first_alias_run : M.run M.start [7, 1, 13] = (6160 : Fin 17496) := by
    change (M.step (M.step (M.step (0 : Fin 17496) 7) 1) 13) = _
    rw [h.step_0_7, h.step_48_1, h.step_811_13]
  have first_output_run : M.run M.start [14, 3, 7] = (6156 : Fin 17496) := by
    change (M.step (M.step (M.step (0 : Fin 17496) 14) 3) 7) = _
    rw [h.step_0_14, h.step_90_3, h.step_1620_7]
  have second_alias_run : M.run M.start [5, 17, 5] = (6156 : Fin 17496) := by
    change (M.step (M.step (M.step (0 : Fin 17496) 5) 17) 5) = _
    rw [h.step_0_5, h.step_36_17, h.step_678_5]
  have second_output_run : M.run M.start [11, 14, 11] = (16650 : Fin 17496) := by
    change (M.step (M.step (M.step (0 : Fin 17496) 11) 14) 11) = _
    rw [h.step_0_11, h.step_72_14, h.step_1344_11]
  have bad_run : M.run M.start [11, 11, 0, 11] = (16650 : Fin 17496) := by
    change (M.step (M.step (M.step (M.step (0 : Fin 17496) 11) 11) 0) 11) = _
    rw [h.step_0_11, h.step_72_11, h.step_1326_0, h.step_17298_11]
  exact ⟨forced_run.trans first_alias_run.symm,
    first_output_run.trans second_alias_run.symm,
    second_output_run.trans bad_run.symm⟩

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

/-- No choice of final labels or sparse supports can make the existing
Sink checker succeed for this fixed 42-cell fragment. This is the actual
17496-state candidate obstruction, not a claim about the integer orbit. -/
theorem fixed_fragment_no_sink_certificate (M : DFA 17496)
    (hfragment : FixedFragment M)
    (productRows : List (ProductRow 17496))
    (safetyRows : List (SafetyRow 17496)) :
    checkCertificate196WithSink M productRows safetyRows ≠ true := by
  intro hcheck
  have aliases := fragment_aliases M hfragment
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

#print axioms fixed_fragment_no_sink_certificate
end Agent104.DFASafety.Original196RecurrentProductContinuationConflict0001
