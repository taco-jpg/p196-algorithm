import P196.UniformSixRelaxationProbe.Query12HistoricalFilters
import P196.UniformSixRelaxationProbe.Query12ParentSuccessor.Pilot

/-! Concrete completion framework for the original 2957 parent rows.
Only the eight diagnosed historical fallbacks are replaced. The original
Recorded and Pilot modules remain immutable. The three Pilot blocks are
reused as proof constants, not decided again. No complete certificate is
claimed by this file alone. -/
namespace UniformSixRelaxationProbe.Query12ParentSuccessor.HistoricalCertificate

open OriginalSeedQuery12Successor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def liftDisposition (p : Parent) (t : Original)
    (d : Checker.Disposition) : Query12HistoricalFilters.Disposition :=
  match d with
  | .monitor =>
      if p.val=1443 ∧ t.val=2117 then .highInlet 0 else
      if p.val=1519 ∧ t.val=2117 then .highInlet 0 else
      if p.val=2293 ∧ t.val=2475 then .gap 0 else
      if p.val=2293 ∧ t.val=2476 then .gap 0 else
      if p.val=2293 ∧ t.val=2477 then .gap 0 else
      if p.val=2294 ∧ t.val=2478 then .gap 0 else
      if p.val=2294 ∧ t.val=2479 then .gap 0 else
      if p.val=2294 ∧ t.val=2480 then .gap 0 else .inherited .monitor
  | old => .inherited old

def data (p : Parent) : List (Original × Query12HistoricalFilters.Disposition) :=
  (Recorded.data p).map (fun q => (q.1,liftDisposition p q.1 q.2))

/-- Every original outgoing ID remains in its original position. -/
theorem data_targets_preserved (p : Parent) :
    (data p).map Prod.fst=(Recorded.data p).map Prod.fst := by
  simp only [data,List.map_map,Function.comp_def]

def At (n : Nat) : Prop :=
  if h : n<2957 then Query12HistoricalFilters.RowComplete (⟨n,h⟩ : Parent) else True

def Block (b : Nat) : Prop := ∀ i : Fin 16, At (16*b+i.val)

private theorem at_of_pilot (n : Nat) (h : Recorded.At n) : At n := by
  unfold At
  split
  next hn =>
    have hc : Checker.RowCheck (⟨n,hn⟩ : Parent)
        (Recorded.data (⟨n,hn⟩ : Parent)) := by
      simpa only [Recorded.At,dif_pos hn] using h
    exact Query12HistoricalFilters.row_complete_of_old _
      (Checker.row_complete_of_check _ _ hc)
  next _hn => exact True.intro

private theorem block_of_pilot (b : Nat) (h : Recorded.Block b) : Block b := by
  intro i
  exact at_of_pilot (16*b+i.val) (h i)

theorem first_rows : Block 0 :=
  block_of_pilot 0 Pilot.first_rows

theorem short_filter_rows : Block 24 :=
  block_of_pilot 24 Pilot.short_filter_rows

theorem transient_tail_rows : Block 184 :=
  block_of_pilot 184 Pilot.transient_tail_rows

end UniformSixRelaxationProbe.Query12ParentSuccessor.HistoricalCertificate

#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.HistoricalCertificate.data_targets_preserved
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.HistoricalCertificate.first_rows
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.HistoricalCertificate.short_filter_rows
#print axioms UniformSixRelaxationProbe.Query12ParentSuccessor.HistoricalCertificate.transient_tail_rows
