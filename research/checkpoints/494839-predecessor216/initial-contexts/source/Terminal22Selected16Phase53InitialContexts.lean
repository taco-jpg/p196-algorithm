import P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardPartition
import P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards

namespace W20ScalarT240.Terminal22Selected16Phase53InitialContexts
open ExceptionalPrefix JointChargeSupport
open Terminal22Selected16Phase53FourGuard
open Terminal22Selected16Phase53ActualCarryGuards

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def contextKeys : List (Nat × Nat) := [(4,1),(5,0),(5,1),(7,0)]

def contextRows (z u : Nat) : List (List Nat) :=
  retained53.filter (fun q => decide (q.getD 2 0=z ∧ depth3Of5 q 1=u))

theorem context_counts :
    (contextRows 4 1).length=21 ∧ (contextRows 5 0).length=23 ∧
      (contextRows 5 1).length=18 ∧ (contextRows 7 0).length=35 := by
  decide +kernel

theorem context_cover_checked :
    retained53.all (fun q => decide ((q.getD 2 0,depth3Of5 q 1)∈contextKeys))=true := by
  decide +kernel

/-- Only a guard-admissible inlet is compared with the canonical representative.
For the boundary prefix [12,10,4,9,9], the rejected zero inlet is not admitted. -/
theorem context_inlet_checked :
    retained53.all (fun q => [0,1].all (fun c =>
      decide (sourceInlet53B q c=true → depth3Of5 q c=depth3Of5 q 1)))=true := by
  decide +kernel

theorem context_inlet_eq
    (q : List Nat) (hq : q∈retained53) (c : Nat) (hc : c≤1)
    (hg : sourceInlet53B q c=true) :
    depth3Of5 q c=depth3Of5 q 1 := by
  have hm : c∈([0,1] : List Nat) := by
    simp only [List.mem_cons, List.mem_singleton]
    omega
  have hqall := List.all_eq_true.mp context_inlet_checked q hq
  have hcall := List.all_eq_true.mp hqall c hm
  exact (of_decide_eq_true hcall) hg

theorem contextRows_spec (q : List Nat) (z u : Nat) :
    q∈contextRows z u ↔ q∈retained53 ∧ q.getD 2 0=z ∧ depth3Of5 q 1=u := by
  simp [contextRows]

/-- The initial context is the third coefficient and depth-three carry of the
same actual phase53 row. No independent history label is chosen. -/
theorem caps_retained_context
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw5 : 5≤width)
    (hentry : (rows.getD (b+53) []).take 5∈retained53) :
    ∃ z u, (z,u)∈contextKeys ∧
      (rows.getD (b+53) []).take 5∈contextRows z u ∧
      (rows.getD (b+53) []).getD 2 0=z ∧
      highCarry (b+53) (rows.getD (b+53) []) 3=u := by
  let q := (rows.getD (b+53) []).take 5
  have hq : q∈retained53 := hentry
  have hkey : (q.getD 2 0,depth3Of5 q 1)∈contextKeys :=
    of_decide_eq_true (List.all_eq_true.mp context_cover_checked q hq)
  have hgroup : q∈contextRows (q.getD 2 0) (depth3Of5 q 1) :=
    (contextRows_spec q _ _).mpr ⟨hq,rfl,rfl⟩
  have ht : b+53<240 := by omega
  have he : edgeB width (b+53) (rows.getD (b+53) [])
      (rows.getD ((b+53+1)%240) [])=true := by
    have h := hc
    simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.all_eq_true.mp h.2 (b+53) (List.mem_range.mpr ht)
  have he5 := edge_partial_prefix width (b+53) (rows.getD (b+53) [])
    (rows.getD ((b+53+1)%240) []) 5 he ht (by decide) hw5
  have hc5 : highCarry (b+53) (rows.getD (b+53) []) 5≤1 := by
    simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at he5
    exact he5.1.1.2
  have hg := caps_sourceInlet53B width rows hc b hb hw5
  have hfixed := context_inlet_eq q hq
    (highCarry (b+53) (rows.getD (b+53) []) 5) hc5 hg
  have hactual := caps_depth3Of5_eq width rows hc (b+53) ht hw5
  refine ⟨q.getD 2 0,depth3Of5 q 1,hkey,hgroup,?_,?_⟩
  · simp only [q, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2<5)]
  · exact hactual.symm.trans hfixed

#print axioms context_counts
#print axioms context_cover_checked
#print axioms context_inlet_checked
#print axioms context_inlet_eq
#print axioms contextRows_spec
#print axioms caps_retained_context
end W20ScalarT240.Terminal22Selected16Phase53InitialContexts
