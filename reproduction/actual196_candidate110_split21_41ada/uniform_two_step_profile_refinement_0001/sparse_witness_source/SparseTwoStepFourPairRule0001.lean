import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Exact finite obstruction from the new sparse 3433-state trial.
The ten physical rows remain explicit premises. The four intervening equalities
are quotient aliases, not physical transitions or original-seed reachability facts.
No saved physical predicate is re-evaluated in this source. -/
namespace Agent104.DFASafety.NativeRefinements.SparseTwoStepFourPairRule0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def physicalRows : List (Word × Word) := [
  (⟨[7], some 18⟩, ⟨[15], some 16⟩),
  (⟨[15], some 16⟩, ⟨[6, 13], none⟩),
  (⟨[18, 6], none⟩, ⟨[9, 15], some 12⟩),
  (⟨[9, 15], some 12⟩, ⟨[10, 5, 9], none⟩),
  (⟨[16, 4], none⟩, ⟨[7, 11], some 8⟩),
  (⟨[7, 11], some 8⟩, ⟨[15, 2], some 18⟩),
  (⟨[15, 2], some 18⟩, ⟨[6, 8, 11], none⟩),
  (⟨[16, 12], none⟩, ⟨[7, 10], some 6⟩),
  (⟨[7, 10], some 6⟩, ⟨[15, 0], some 14⟩),
  (⟨[14, 0], some 14⟩, ⟨[5, 5, 5], none⟩)
]

/-- A safe original-seed invariant must separate at least one of the four
concrete alias pairs in the saved finite Horn derivation. -/
theorem original_seed_four_pair_separation_required_of_physical_rows
    {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩)
    (hrows : ∀ e ∈ physicalRows, Ready e.1 ∧ stepWord e.1 = e.2)
    (hbad : Ready ⟨[5, 5, 5], none⟩ ∧ FiniteBad ⟨[5, 5, 5], none⟩) :
    M.run M.start [6, 13] ≠ M.run M.start [18, 6] ∨
    M.run M.start [10, 5, 9] ≠ M.run M.start [16, 4] ∨
    M.run M.start [6, 8, 11] ≠ M.run M.start [16, 12] ∨
    M.run M.start [15, 0] ≠ M.run M.start [14, 0] := by
  have step_respected {u v : Word} (hm : (u, v) ∈ physicalRows)
      (ha : M.accepts u) : M.accepts v := by
    have he := hrows (u, v) hm
    rw [← he.2]
    exact ready_step_accepted M hc he.1 ha
  by_cases he1 : M.run M.start [6, 13] = M.run M.start [18, 6]
  · right
    by_cases he2 : M.run M.start [10, 5, 9] = M.run M.start [16, 4]
    · right
      by_cases he3 : M.run M.start [6, 8, 11] = M.run M.start [16, 12]
      · right
        intro he4
        have h1 : M.accepts ⟨[15], some 16⟩ :=
          step_respected (by decide +kernel) hseed
        have h2 : M.accepts ⟨[6, 13], none⟩ :=
          step_respected (by decide +kernel) h1
        have ha1 : M.accepts ⟨[18, 6], none⟩ := by
          change M.final (M.run M.start [18, 6]) none = true
          change M.final (M.run M.start [6, 13]) none = true at h2
          rw [← he1]
          exact h2
        have h3 : M.accepts ⟨[9, 15], some 12⟩ :=
          step_respected (by decide +kernel) ha1
        have h4 : M.accepts ⟨[10, 5, 9], none⟩ :=
          step_respected (by decide +kernel) h3
        have ha2 : M.accepts ⟨[16, 4], none⟩ := by
          change M.final (M.run M.start [16, 4]) none = true
          change M.final (M.run M.start [10, 5, 9]) none = true at h4
          rw [← he2]
          exact h4
        have h5 : M.accepts ⟨[7, 11], some 8⟩ :=
          step_respected (by decide +kernel) ha2
        have h6 : M.accepts ⟨[15, 2], some 18⟩ :=
          step_respected (by decide +kernel) h5
        have h7 : M.accepts ⟨[6, 8, 11], none⟩ :=
          step_respected (by decide +kernel) h6
        have ha3 : M.accepts ⟨[16, 12], none⟩ := by
          change M.final (M.run M.start [16, 12]) none = true
          change M.final (M.run M.start [6, 8, 11]) none = true at h7
          rw [← he3]
          exact h7
        have h8 : M.accepts ⟨[7, 10], some 6⟩ :=
          step_respected (by decide +kernel) ha3
        have h9 : M.accepts ⟨[15, 0], some 14⟩ :=
          step_respected (by decide +kernel) h8
        have ha4 : M.accepts ⟨[14, 0], some 14⟩ := by
          change M.final (M.run M.start [14, 0]) (some 14) = true
          change M.final (M.run M.start [15, 0]) (some 14) = true at h9
          rw [← he4]
          exact h9
        have h10 : M.accepts ⟨[5, 5, 5], none⟩ :=
          step_respected (by decide +kernel) ha4
        exact ready_bad_rejected M hs hbad.1 hbad.2 h10
      · exact Or.inl he3
    · exact Or.inl he2
  · exact Or.inl he1

#print axioms original_seed_four_pair_separation_required_of_physical_rows
end Agent104.DFASafety.NativeRefinements.SparseTwoStepFourPairRule0001
