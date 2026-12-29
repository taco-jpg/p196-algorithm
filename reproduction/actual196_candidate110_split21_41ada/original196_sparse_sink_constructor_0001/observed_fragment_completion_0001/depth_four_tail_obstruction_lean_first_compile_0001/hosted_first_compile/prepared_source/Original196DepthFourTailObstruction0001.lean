import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
A state-number-independent same-length obstruction for the unchanged
original196 Sink checker. The first eleven canonical seed consequences
are copied exactly; six further exact physical paths force a length-five
word. A second five-edge path and the canonical m2 safety rejection give
a necessary disjunction between two pairs of length-five runs.
No previous alias, finite candidate, depth bound or filter premise occurs.
The separate bounded-tail bridge is not imported or assumed here.
All source remains uncompiled until genuine independent Lean verification.
-/
namespace Agent104.DFASafety.Original196SameLengthFiveRunAliasSeparation0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Exact generic nine-path proof copied from the accepted first obstruction. -/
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

/-- The next saved canonical path 0,51,59,456 with terminal129.
This exact tenth-path proof is copied from the earlier trial0002 obstruction;
it transports the already forced word without any candidate-state premise. -/
private theorem forced_next_word {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.accepts ⟨[2, 15, 3, 2], none⟩ := by
  have h9 := forced_word M R cert seed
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

/-- The next canonical path 3,66,441,40 with terminal9 transports
[2,15,3,2] to [5,10,7,4]. The statement has no candidate-state premise. -/
private theorem forced_third_word {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.accepts ⟨[5, 10, 7, 4], none⟩ := by
  have h10 := forced_next_word M R cert seed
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

/-- Six further canonical physical paths extend the unchanged first eleven
seed consequences. Terminal147 consumes the output extra symbol 1 exactly
once, turning the last four-edge path into the five-symbol conclusion. -/
private theorem forced_length_five_word {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (cert : Horn M R)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.accepts ⟨[7, 16, 14, 6, 1], none⟩ := by
  have h11 := forced_third_word M R cert seed
  have h12 : M.accepts ⟨[11, 0, 15, 8], none⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 5, 11, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state3, 10, 0, Table.state23⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state23, 7, 15, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p2
    have p4 := cert.edges
      (⟨Table.state2, 4, 8, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p3
    exact cert.terminals
      (⟨Table.state2, none, none, none⟩ : Table.TerminalRow)
      (by decide) _ _ p4 h11
  have h13 : M.accepts ⟨[2, 2, 6, 14], some 16⟩ := by
    have p0 := cert.starts 1 (by decide)
    have p1 := cert.edges
      (⟨Table.state1, 11, 2, Table.state7⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state7, 0, 2, Table.state26⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state26, 15, 6, Table.state15⟩ : Table.Edge)
      (by decide) _ _ p2
    have p4 := cert.edges
      (⟨Table.state15, 8, 14, Table.state41⟩ : Table.Edge)
      (by decide) _ _ p3
    exact cert.terminals
      (⟨Table.state41, none, none, some 16⟩ : Table.TerminalRow)
      (by decide) _ _ p4 h12
  have h14 : M.accepts ⟨[4, 4, 13, 9], some 14⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 2, 4, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state2, 2, 4, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state2, 6, 13, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p2
    have p4 := cert.edges
      (⟨Table.state3, 14, 9, Table.state24⟩ : Table.Edge)
      (by decide) _ _ p3
    exact cert.terminals
      (⟨Table.state24, some 16, none, some 14⟩ : Table.TerminalRow)
      (by decide) _ _ p4 h13
  have h15 : M.accepts ⟨[8, 9, 7, 0], some 10⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 4, 8, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state2, 4, 9, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state3, 13, 7, Table.state24⟩ : Table.Edge)
      (by decide) _ _ p2
    have p4 := cert.edges
      (⟨Table.state24, 9, 0, Table.state24⟩ : Table.Edge)
      (by decide) _ _ p3
    exact cert.terminals
      (⟨Table.state24, some 14, none, some 10⟩ : Table.TerminalRow)
      (by decide) _ _ p4 h14
  have h16 : M.accepts ⟨[16, 18, 14, 1], some 0⟩ := by
    have p0 := cert.starts 0 (by decide)
    have p1 := cert.edges
      (⟨Table.state0, 8, 16, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state2, 9, 18, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state2, 7, 14, Table.state2⟩ : Table.Edge)
      (by decide) _ _ p2
    have p4 := cert.edges
      (⟨Table.state2, 0, 1, Table.state3⟩ : Table.Edge)
      (by decide) _ _ p3
    exact cert.terminals
      (⟨Table.state3, some 10, none, some 0⟩ : Table.TerminalRow)
      (by decide) _ _ p4 h15
  have h17 : M.accepts ⟨[7, 16, 14, 6, 1], none⟩ := by
    have p0 := cert.starts 1 (by decide)
    have p1 := cert.edges
      (⟨Table.state1, 16, 7, Table.state18⟩ : Table.Edge)
      (by decide) _ _ p0
    have p2 := cert.edges
      (⟨Table.state18, 18, 16, Table.state22⟩ : Table.Edge)
      (by decide) _ _ p1
    have p3 := cert.edges
      (⟨Table.state22, 14, 14, Table.state13⟩ : Table.Edge)
      (by decide) _ _ p2
    have p4 := cert.edges
      (⟨Table.state13, 1, 6, Table.state27⟩ : Table.Edge)
      (by decide) _ _ p3
    exact cert.terminals
      (⟨Table.state27, some 0, some 1, none⟩ : Table.TerminalRow)
      (by decide) _ _ p4 h16
  exact h17

/-- The five-edge canonical root-0 path 9,67,466,465,445 with terminal9.
No candidate coordinate, filter state, length-only factor, or prior-alias
hypothesis is used in this transport of acceptance. -/
private theorem alias_word_output {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (cert : Horn M R)
    (accepted : M.accepts ⟨[5, 15, 15, 15, 5], none⟩) :
    M.accepts ⟨[11, 11, 12, 11, 11], none⟩ := by
  have p0 := cert.starts 0 (by decide)
  have p1 := cert.edges
    (⟨Table.state0, 5, 11, Table.state3⟩ : Table.Edge)
    (by decide) _ _ p0
  have p2 := cert.edges
    (⟨Table.state3, 15, 11, Table.state24⟩ : Table.Edge)
    (by decide) _ _ p1
  have p3 := cert.edges
    (⟨Table.state24, 15, 12, Table.state24⟩ : Table.Edge)
    (by decide) _ _ p2
  have p4 := cert.edges
    (⟨Table.state24, 15, 11, Table.state23⟩ : Table.Edge)
    (by decide) _ _ p3
  have p5 := cert.edges
    (⟨Table.state23, 5, 11, Table.state2⟩ : Table.Edge)
    (by decide) _ _ p4
  exact cert.terminals
    (⟨Table.state2, none, none, none⟩ : Table.TerminalRow)
    (by decide) _ _ p5 accepted

/-- The five-step exceptional safety path, at arbitrary DFA size. -/
private theorem safety_rejects_saved_word {N : Nat} (M : DFA N)
    (rows : List (SafetyRow N)) (hcheck : checkSparseSafety M rows = true) :
    ¬ M.accepts ⟨[11, 0, 0, 0, 11], none⟩ := by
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
  have s4 : (M.step (M.step (M.step (M.step M.start 11) 0) 0) 0,
      MonitorState.m2) ∈ rows :=
    step_mem (M.step (M.step (M.step M.start 11) 0) 0) .m2
      ⟨0, by decide⟩ s3 (by
        change pairAllowed false 0 = true
        decide)
  have s5 : (M.run M.start [11, 0, 0, 0, 11], MonitorState.m2) ∈ rows :=
    step_mem (M.step (M.step (M.step (M.step M.start 11) 0) 0) 0) .m2
      ⟨11, by decide⟩ s4 (by
        change pairAllowed false 11 = true
        decide)
  have hterminal := List.all_eq_true.mp
    (List.all_eq_true.mp hterminals
      (M.run M.start [11, 0, 0, 0, 11], MonitorState.m2) s5)
    none (by simp [centerSymbols])
  have hnot : (!(M.final (M.run M.start [11, 0, 0, 0, 11]) none)) = true :=
    (boolImplies_iff _ _).mp hterminal (by
      change badTerminal MonitorState.m2 none = true
      decide)
  intro haccept
  change M.final (M.run M.start [11, 0, 0, 0, 11]) none = true at haccept
  simp only [haccept, Bool.not_true] at hnot
  cases hnot

/-- Every successful original196 Sink certificate must separate at least
one of these two pairs of five-symbol runs. All four centers are None.
This statement has no candidate size, fixed transition, filter, depth,
length-factor, or earlier-alias hypothesis. The finite diagnostic explains
the choice of words; only canonical Horn and safety membership is used.

The unchanged checker applies alphabetDFA. Its runs on the four legal
literal words are definitionally the supplied DFA runs. This is a necessary
condition and supplies neither a positive invariant nor a P196 conclusion. -/
theorem certificate_requires_run_separation {N : Nat} (M : DFA N)
    (productRows : List (ProductRow N))
    (safetyRows : List (SafetyRow N))
    (hcheck : checkCertificate196WithSink M productRows safetyRows = true) :
    M.run M.start [7, 16, 14, 6, 1] ≠ M.run M.start [5, 15, 15, 15, 5] ∨
      M.run M.start [11, 11, 12, 11, 11] ≠ M.run M.start [11, 0, 0, 0, 11] := by
  by_cases hwu : M.run M.start [7, 16, 14, 6, 1] =
      M.run M.start [5, 15, 15, 15, 5]
  · apply Or.inr
    intro hvb
    simp only [checkCertificate196WithSink, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨hhorn, hsafety⟩, hseed⟩
    let K := alphabetDFA M
    have cert : Horn K (fun s a b => productBit productRows s a b = true) :=
      (checkHorn_iff K (productBit productRows)).mp
        (sparse_horn_to_checkHorn K productRows hhorn)
    have hwuK : K.run K.start [7, 16, 14, 6, 1] =
        K.run K.start [5, 15, 15, 15, 5] := by
      change M.run M.start [7, 16, 14, 6, 1] =
        M.run M.start [5, 15, 15, 15, 5]
      exact hwu
    have hvbK : K.run K.start [11, 11, 12, 11, 11] =
        K.run K.start [11, 0, 0, 0, 11] := by
      change M.run M.start [11, 11, 12, 11, 11] =
        M.run M.start [11, 0, 0, 0, 11]
      exact hvb
    have forced := forced_length_five_word K _ cert hseed
    have aliased : K.accepts ⟨[5, 15, 15, 15, 5], none⟩ := by
      change K.final (K.run K.start [7, 16, 14, 6, 1]) none = true at forced
      change K.final (K.run K.start [5, 15, 15, 15, 5]) none = true
      rw [hwuK] at forced
      exact forced
    have next_forced := alias_word_output K _ cert aliased
    have bad_accept : K.accepts ⟨[11, 0, 0, 0, 11], none⟩ := by
      change K.final (K.run K.start [11, 11, 12, 11, 11]) none = true at next_forced
      change K.final (K.run K.start [11, 0, 0, 0, 11]) none = true
      rw [hvbK] at next_forced
      exact next_forced
    exact safety_rejects_saved_word K (completeRows safetyRows)
      (checkSparseSafetyWithSink_sound K safetyRows hsafety) bad_accept
  · exact Or.inl hwu

#print axioms certificate_requires_run_separation
end Agent104.DFASafety.Original196SameLengthFiveRunAliasSeparation0001


/-!
# Bounded completion tails and equal-length aliases

Every hypothesis below is an explicit obligation. No particular transition
table, rank table, filter computation, or Horn provenance is certified here.
The length coordinate is arbitrary; it need not be parity or a residue.
Only legal folded pair symbols 0 through 18 are used; total-step defaults
outside that alphabet need not satisfy the rank or reconstruction hypotheses.
-/

namespace Agent104.DFASafety.BoundedCompletionTail0001

open Agent107.FoldedDFA

/-- Legal folded pair words; no assumption is made about other Nat symbols. -/
def LegalPairWord (xs : List Nat) : Prop :=
  ∀ q : Nat, q ∈ xs → q ≤ 18

/-- The base coordinate of a finite completion. Other coordinates may continue
to change after the base coordinate reaches its absorbing bottom. -/
structure BoundedDepthCoordinate {N : Nat} (M : DFA N) (B depth : Nat) where
  base : Fin N → Fin B
  bottom : Fin B
  rank : Fin B → Nat
  bottom_step : ∀ (a : Fin N) (q : Nat),
    q ≤ 18 → base a = bottom → base (M.step a q) = bottom
  rank_bounded : ∀ b : Fin B, b ≠ bottom → rank b ≤ depth
  step_rank : ∀ (a : Fin N) (q : Nat),
    q ≤ 18 → base a ≠ bottom → base (M.step a q) ≠ bottom →
      rank (base (M.step a q)) = rank (base a) + 1

private theorem base_bottom_run {N B depth : Nat} (M : DFA N)
    (C : BoundedDepthCoordinate M B depth) (xs : List Nat) :
    ∀ a : Fin N, LegalPairWord xs → C.base a = C.bottom →
      C.base (M.run a xs) = C.bottom := by
  induction xs with
  | nil =>
      intro a _ ha
      exact ha
  | cons q qs ih =>
      intro a hlegal ha
      have hq : q ≤ 18 := hlegal q (by simp)
      have hqs : LegalPairWord qs := by
        intro r hr
        exact hlegal r (by simp [hr])
      change C.base (M.run (M.step a q) qs) = C.bottom
      exact ih (M.step a q) hqs (C.bottom_step a q hq ha)

private theorem base_rank_of_run_nonbottom {N B depth : Nat} (M : DFA N)
    (C : BoundedDepthCoordinate M B depth) (xs : List Nat) :
    ∀ a : Fin N, LegalPairWord xs → C.base (M.run a xs) ≠ C.bottom →
      C.rank (C.base (M.run a xs)) = C.rank (C.base a) + xs.length := by
  induction xs with
  | nil =>
      intro a _ _
      rfl
  | cons q qs ih =>
      intro a hlegal hrun
      have hq : q ≤ 18 := hlegal q (by simp)
      have hqs : LegalPairWord qs := by
        intro r hr
        exact hlegal r (by simp [hr])
      have htail : C.base (M.run (M.step a q) qs) ≠ C.bottom := hrun
      have hstep : C.base (M.step a q) ≠ C.bottom := by
        intro h
        exact htail (base_bottom_run M C qs (M.step a q) hqs h)
      have ha : C.base a ≠ C.bottom := by
        intro h
        exact hstep (C.bottom_step a q hq h)
      change C.rank (C.base (M.run (M.step a q) qs)) =
        C.rank (C.base a) + (q :: qs).length
      rw [ih (M.step a q) hqs htail, C.step_rank a q hq ha hstep]
      simp only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A word longer than the nonbottom rank bound loses its base coordinate.
This does not collapse the other coordinates of the full DFA state. -/
theorem base_run_eq_bottom_of_length_gt_depth {N B depth : Nat} (M : DFA N)
    (C : BoundedDepthCoordinate M B depth) (xs : List Nat)
    (hlegal : LegalPairWord xs) (hlen : depth < xs.length) :
    C.base (M.run M.start xs) = C.bottom := by
  by_cases h : C.base (M.run M.start xs) = C.bottom
  · exact h
  · have hrank := base_rank_of_run_nonbottom M C xs M.start hlegal h
    have hbound := C.rank_bounded (C.base (M.run M.start xs)) h
    have hlength : xs.length ≤ depth := by
      calc
        xs.length ≤ C.rank (C.base M.start) + xs.length := by
          simpa only [Nat.zero_add] using
            Nat.add_le_add_right (Nat.zero_le (C.rank (C.base M.start))) xs.length
        _ = C.rank (C.base (M.run M.start xs)) := hrank.symm
        _ ≤ depth := hbound
    exact False.elim ((Nat.lt_irrefl depth) (Nat.lt_of_lt_of_le hlen hlength))

/-- An explicit run factorization makes equal filter outputs and equal lengths
indistinguishable after base collapse, for any length-only coordinate. -/
theorem tail_run_eq_of_filter_eq_of_length_eq
    {N B depth : Nat} {F L : Type} (M : DFA N)
    (C : BoundedDepthCoordinate M B depth)
    (filter : List Nat → F) (lengthCoordinate : Nat → L)
    (rebuild : Fin B → F → L → Fin N)
    (factor : ∀ xs : List Nat, LegalPairWord xs →
      M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter xs) (lengthCoordinate xs.length))
    (xs ys : List Nat) (hlegalx : LegalPairWord xs) (hlegaly : LegalPairWord ys)
    (hx : depth < xs.length) (hy : depth < ys.length)
    (hfilter : filter xs = filter ys) (hlength : xs.length = ys.length) :
    M.run M.start xs = M.run M.start ys := by
  calc
    M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter xs)
          (lengthCoordinate xs.length) := factor xs hlegalx
    _ = rebuild C.bottom (filter xs) (lengthCoordinate xs.length) := by
      rw [base_run_eq_bottom_of_length_gt_depth M C xs hlegalx hx]
    _ = rebuild C.bottom (filter ys) (lengthCoordinate ys.length) := by
      rw [hfilter, hlength]
    _ = rebuild (C.base (M.run M.start ys)) (filter ys)
          (lengthCoordinate ys.length) := by
      rw [base_run_eq_bottom_of_length_gt_depth M C ys hlegaly hy]
    _ = M.run M.start ys := (factor ys hlegaly).symm

/-- The two new aliases follow at depth four from two filter equalities.
The four concrete words all have length five. -/
theorem length_five_aliases {N B : Nat} {F L : Type} (M : DFA N)
    (C : BoundedDepthCoordinate M B 4)
    (filter : List Nat → F) (lengthCoordinate : Nat → L)
    (rebuild : Fin B → F → L → Fin N)
    (factor : ∀ xs : List Nat, LegalPairWord xs →
      M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter xs) (lengthCoordinate xs.length))
    (hAU : filter [7, 16, 14, 6, 1] = filter [5, 15, 15, 15, 5])
    (hVB : filter [11, 11, 12, 11, 11] = filter [11, 0, 0, 0, 11]) :
    M.run M.start [7, 16, 14, 6, 1] = M.run M.start [5, 15, 15, 15, 5] ∧
    M.run M.start [11, 11, 12, 11, 11] = M.run M.start [11, 0, 0, 0, 11] := by
  constructor
  · exact tail_run_eq_of_filter_eq_of_length_eq M C filter lengthCoordinate
      rebuild factor [7, 16, 14, 6, 1] [5, 15, 15, 15, 5]
      (by simp [LegalPairWord]) (by simp [LegalPairWord])
      (by decide) (by decide) hAU (by rfl)
  · exact tail_run_eq_of_filter_eq_of_length_eq M C filter lengthCoordinate
      rebuild factor [11, 11, 12, 11, 11] [11, 0, 0, 0, 11]
      (by simp [LegalPairWord]) (by simp [LegalPairWord])
      (by decide) (by decide) hVB (by rfl)

/-- The tail hypotheses contradict the independently supplied necessary
run-separation disjunction. This theorem supplies no Horn proof of that clause. -/
theorem length_five_tail_rejects_necessary_separation
    {N B : Nat} {F L : Type} (M : DFA N)
    (C : BoundedDepthCoordinate M B 4)
    (filter : List Nat → F) (lengthCoordinate : Nat → L)
    (rebuild : Fin B → F → L → Fin N)
    (factor : ∀ xs : List Nat, LegalPairWord xs →
      M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter xs) (lengthCoordinate xs.length))
    (hAU : filter [7, 16, 14, 6, 1] = filter [5, 15, 15, 15, 5])
    (hVB : filter [11, 11, 12, 11, 11] = filter [11, 0, 0, 0, 11]) :
    ¬ (M.run M.start [7, 16, 14, 6, 1] ≠ M.run M.start [5, 15, 15, 15, 5] ∨
       M.run M.start [11, 11, 12, 11, 11] ≠ M.run M.start [11, 0, 0, 0, 11]) := by
  intro hnecessary
  obtain ⟨hfirst, hsecond⟩ :=
    length_five_aliases M C filter lengthCoordinate rebuild factor hAU hVB
  rcases hnecessary with h | h
  · exact h hfirst
  · exact h hsecond

#print axioms base_run_eq_bottom_of_length_gt_depth
#print axioms tail_run_eq_of_filter_eq_of_length_eq
#print axioms length_five_aliases
#print axioms length_five_tail_rejects_necessary_separation

end Agent104.DFASafety.BoundedCompletionTail0001

namespace Agent104.DFASafety.Original196DepthFourTailObstruction0001

open Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001
open Agent104.DFASafety.BoundedCompletionTail0001

/-- A depth-four absorbing base combined only with a filter and an arbitrary
length-only coordinate cannot support a successful original196 Sink certificate
when the two displayed filter equalities hold. Every structural assumption is
explicit, and only legal pair words are constrained. This theorem certifies no
particular finite table or observed discovery graph. -/
theorem depth_four_tail_no_sink_certificate
    {N B : Nat} {F L : Type} (M : DFA N)
    (C : BoundedDepthCoordinate M B 4)
    (filter : List Nat → F) (lengthCoordinate : Nat → L)
    (rebuild : Fin B → F → L → Fin N)
    (factor : ∀ xs : List Nat, LegalPairWord xs →
      M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter xs) (lengthCoordinate xs.length))
    (hAU : filter [7, 16, 14, 6, 1] = filter [5, 15, 15, 15, 5])
    (hVB : filter [11, 11, 12, 11, 11] = filter [11, 0, 0, 0, 11])
    (productRows : List (ProductRow N))
    (safetyRows : List (SafetyRow N)) :
    checkCertificate196WithSink M productRows safetyRows ≠ true := by
  intro hcheck
  exact length_five_tail_rejects_necessary_separation
    M C filter lengthCoordinate rebuild factor hAU hVB
    (Original196SameLengthFiveRunAliasSeparation0001.certificate_requires_run_separation
      M productRows safetyRows hcheck)

#print axioms depth_four_tail_no_sink_certificate

end Agent104.DFASafety.Original196DepthFourTailObstruction0001
