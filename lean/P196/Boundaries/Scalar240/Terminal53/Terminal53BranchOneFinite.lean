import P196.Boundaries.Scalar240.Terminal53.Terminal53PredecessorFinite

/-!
Exact predecessor of third53=1. The seven existing phase52 triples are
reused; this new implication classifies the two saved one-branches.
Source-only: canonical compilation, replay and endpoint audit pending.
-/
namespace W20ScalarT240.Terminal53BranchOne
open ExceptionalPrefix
open PrefixWindow45.Terminal53
open Terminal53Predecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def SourceOne (q : List Nat) (x c : Nat) : Prop :=
  (q = [13,8,11] ∨ q = [13,17,11]) ∧ x = 9 ∧ c = 0

instance (q : List Nat) (x c : Nat) : Decidable (SourceOne q x c) := by
  unfold SourceOne
  infer_instance

private theorem checked_one :
    (terminalDomain 52).all (fun q =>
      (List.range 19).all (fun x =>
        (List.range 2).all (fun c =>
          decide ((next53 q x c).getD 2 0 = 1 -> SourceOne q x c)))) = true := by
  decide +kernel

/-- The SAME moving edge fixes the source triple, fourth9 and actual
depth4 inlet0 whenever its actual destination third is1. -/
theorem one_source_of_edge (q dst : List Nat) (x c : Nat)
    (hq : q ∈ terminalDomain 52) (hx : x ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 52 (q ++ [x]) dst c = true)
    (h1 : dst.getD 2 0 = 1) :
    SourceOne q x c := by
  have hq' := List.all_eq_true.mp checked_one q hq
  have hx' := List.all_eq_true.mp hq' x (List.mem_range.mpr (by omega))
  have hc' := List.all_eq_true.mp hx' c (List.mem_range.mpr (by omega))
  have result := of_decide_eq_true hc'
  have ha : advance 52 = 1 := by decide
  simp only [partialEdgeB, ha, if_pos, Bool.and_eq_true,
    decide_eq_true_eq] at he
  have hn : next53 q x c = dst := he.2.2
  apply result
  simpa only [hn] using h1

#print axioms one_source_of_edge
end W20ScalarT240.Terminal53BranchOne
