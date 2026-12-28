import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
A candidate-specific separation obligation for the four saved discovery repairs.
The nine prefix cells are the retained observed prefixes of the thirteen-cell
reachable-filter36 obstruction. The four last cells are replaced by the exact
saved discoveries in product rows 4076 and 19210 and safety row 10008.

State numbers are deliberately arbitrary: reindexing a larger observed
fragment must not reintroduce either old alias. An optional original-base
projection distinguishes the four repaired endpoints, without requiring a
globally injective projection or assigning any meaning to filter masks.

This source proves only a conditional finite-trace consequence. It does not
instantiate a future candidate, verify JavaScript, assert a successful search,
or supply a product/safety certificate. The universal certificate necessity
remains a disjunction; this particular repair specification yields both
separations. The sole imported module is the accepted Sink interface.
-/
namespace Agent104.DFASafety.Original196SparseRepairAliasSeparation0001
open Agent107.FoldedDFA

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Named states permit any future finite-state indexing. -/
structure TraceStates (N : Nat) where
  a1 : Fin N
  a2 : Fin N
  a3 : Fin N
  b1 : Fin N
  b2 : Fin N
  c1 : Fin N
  c2 : Fin N
  d2 : Fin N
  d3 : Fin N
  forcedState : Fin N
  aliasState : Fin N
  outputState : Fin N
  badState : Fin N

/-- Nine retained prefix cells. No complete transition table is assumed. -/
structure PreservedPrefixCells {N : Nat} (M : DFA N)
    (p : TraceStates N) : Prop where
  a01 : M.step M.start 1 = p.a1
  a17 : M.step p.a1 7 = p.a2
  a711 : M.step p.a2 11 = p.a3
  b05 : M.step M.start 5 = p.b1
  b512 : M.step p.b1 12 = p.b2
  c011 : M.step M.start 11 = p.c1
  c114 : M.step p.c1 4 = p.c2
  d110 : M.step p.c1 0 = p.d2
  d00 : M.step p.d2 0 = p.d3

/-- The four saved last-edge repairs, with no old completion target retained. -/
structure RepairCells {N : Nat} (M : DFA N)
    (p : TraceStates N) : Prop where
  forced10 : M.step p.a3 10 = p.forcedState
  alias5 : M.step p.b2 5 = p.aliasState
  next11 : M.step p.c2 11 = p.outputState
  bad11 : M.step p.d3 11 = p.badState

/-- These are exact original base coordinates from the four saved witnesses.
All four witnessed parity bits are zero, but base-coordinate disequality alone
suffices here. A completion coordinate can have origin none. -/
structure RepairTargetOrigins {N : Nat}
    (origin : Fin N → Option Nat) (p : TraceStates N) : Prop where
  forcedOrigin : origin p.forcedState = some 4034214
  aliasOrigin : origin p.aliasState = some 1381941852800188
  outputOrigin : origin p.outputState = some 1194336844705458
  badOrigin : origin p.badState = some 867946109488019

/-- The four words reach their separately named repaired endpoints. -/
theorem repaired_word_runs {N : Nat} (M : DFA N) (p : TraceStates N)
    (hprefix : PreservedPrefixCells M p) (hrepair : RepairCells M p) :
    M.run M.start [1, 7, 11, 10] = p.forcedState ∧
    M.run M.start [5, 12, 5] = p.aliasState ∧
    M.run M.start [11, 4, 11] = p.outputState ∧
    M.run M.start [11, 0, 0, 11] = p.badState := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change M.step (M.step (M.step (M.step M.start 1) 7) 11) 10 = p.forcedState
    rw [hprefix.a01, hprefix.a17, hprefix.a711, hrepair.forced10]
  · change M.step (M.step (M.step M.start 5) 12) 5 = p.aliasState
    rw [hprefix.b05, hprefix.b512, hrepair.alias5]
  · change M.step (M.step (M.step M.start 11) 4) 11 = p.outputState
    rw [hprefix.c011, hprefix.c114, hrepair.next11]
  · change M.step (M.step (M.step (M.step M.start 11) 0) 0) 11 = p.badState
    rw [hprefix.c011, hprefix.d110, hprefix.d00, hrepair.bad11]

/-- A candidate realizing the retained prefixes and four repaired origins
breaks both old aliases. This is a sufficiency check for this repair, not a
stronger universal condition imposed on every possible Sink certificate. -/
theorem repaired_alias_pairs_separated {N : Nat} (M : DFA N)
    (p : TraceStates N) (origin : Fin N → Option Nat)
    (hprefix : PreservedPrefixCells M p) (hrepair : RepairCells M p)
    (horigin : RepairTargetOrigins origin p) :
    M.run M.start [1, 7, 11, 10] ≠ M.run M.start [5, 12, 5] ∧
    M.run M.start [11, 4, 11] ≠ M.run M.start [11, 0, 0, 11] := by
  have runs := repaired_word_runs M p hprefix hrepair
  constructor
  · intro h
    rw [runs.1, runs.2.1] at h
    have labels := congrArg origin h
    rw [horigin.forcedOrigin, horigin.aliasOrigin] at labels
    have different : (some 4034214 : Option Nat) ≠ some 1381941852800188 := by decide
    exact different labels
  · intro h
    rw [runs.2.2.1, runs.2.2.2] at h
    have labels := congrArg origin h
    rw [horigin.outputOrigin, horigin.badOrigin] at labels
    have different : (some 1194336844705458 : Option Nat) ≠ some 867946109488019 := by decide
    exact different labels

#print axioms repaired_word_runs
#print axioms repaired_alias_pairs_separated
end Agent104.DFASafety.Original196SparseRepairAliasSeparation0001
