import P196.FoldedDFAMonitor.NativeRefinements.SavedTableResiduePotential0001

/-! Source-only structural transport from saved numeric state IDs to the
accepted canonical folded transducer. This file does not rerun the saved
residue comparisons or any physical transition evaluator. The imported
Residue module must receive its actual acceptance before this dependent
module can be compiled. -/
namespace Agent104.DFASafety.NativeRefinements.SavedTableCanonicalPath0001
open Agent107.FoldedTransducer
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def decodeState (q : Nat) : State := Table.states.getD q Table.state0

def canonicalEdge (e : SavedTableResiduePotential0001.Edge) : Table.Edge :=
  ⟨decodeState e.source, e.input, e.output, decodeState e.target⟩

def canonicalTerminal (t : SavedTableResiduePotential0001.Terminal) :
    Table.TerminalRow :=
  ⟨decodeState t.source, t.center, t.extra, t.outputCenter⟩

/-- New structural equality only: no transition or residue predicate is evaluated. -/
theorem saved_edges_are_canonical :
    SavedTableResiduePotential0001.edges.map canonicalEdge = Table.edges := by
  rfl

/-- Options are transported literally, including the distinction between
no center and a center whose value is zero. -/
theorem saved_terminals_are_canonical :
    SavedTableResiduePotential0001.terminalRows.map canonicalTerminal =
      Table.terminals := by
  rfl

theorem saved_edge_sound (e : SavedTableResiduePotential0001.Edge)
    (he : e ∈ SavedTableResiduePotential0001.edges) :
    Transition (decodeState e.source) e.input (decodeState e.target) ∧
      e.output = emit (decodeState e.source) e.input (decodeState e.target).high := by
  have hm : canonicalEdge e ∈ Table.edges := by
    rw [← saved_edges_are_canonical]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  exact (Table.edge_sound (canonicalEdge e) hm).2.2

theorem saved_terminal_sound (t : SavedTableResiduePotential0001.Terminal)
    (ht : t ∈ SavedTableResiduePotential0001.terminalRows) :
    Terminal (decodeState t.source) t.center ∧
      t.extra = terminalExtra (decodeState t.source) t.center ∧
      t.outputCenter = terminalCenter (decodeState t.source) t.center := by
  have hm : canonicalTerminal t ∈ Table.terminals := by
    rw [← saved_terminals_are_canonical]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  exact (Table.terminal_sound (canonicalTerminal t) hm).2

end Agent104.DFASafety.NativeRefinements.SavedTableCanonicalPath0001
