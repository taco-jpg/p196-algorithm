import P196.Boundaries.Scalar240.Terminal53.Terminal53Finite
import P196.Boundaries.Scalar240.OuterColumns.OuterJoint53To61Finite

/-!
Necessary fourth-coordinate relation on the preceding actual52-to53 edge.
Reuses the saved seven phase52 triples and accepted joint phase53 predicate.
This is a new single-edge finite certificate, not another53..61 census.
Source-only: current compilation, official replay and endpoint audit pending.
-/
namespace W20ScalarT240.Terminal53Predecessor
open ExceptionalPrefix OuterJoint53To61
open PrefixWindow45.Terminal53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- Necessary actual fourth values, indexed by the actual third at52. -/
def fourthDomain (z : Nat) : List Nat :=
  match z with
  | 2 => [0,2,3,4,5,11,12,13,14]
  | 6 => [4,5,6,8,9,13,14,15,17,18]
  | 11 => [0,2,3,4,5,9,11,12,13,14]
  | 15 => [4,5,6,8,13,14,15,17,18]
  | _ => []

def next53 (q : List Nat) (x c : Nat) : List Nat :=
  (partialRaw 52 (q ++ [x]) c).drop 1

def nextJoint (q : List Nat) (x c : Nat) : Prop :=
  JointPair ((next53 q x c).getD 1 0) ((next53 q x c).getD 2 0)

instance (q : List Nat) (x c : Nat) : Decidable (nextJoint q x c) := by
  unfold nextJoint JointPair
  infer_instance

private theorem checked52 :
    (terminalDomain 52).all (fun q =>
      (List.range 19).all (fun x =>
        (List.range 2).all (fun c =>
          decide (nextJoint q x c -> x ∈ fourthDomain (q.getD 2 0))))) = true := by
  decide +kernel

/-- The arithmetic implication retains both possible omitted-tail inlets.
It does not select or assert a unique actual high carry. -/
theorem fourth_of_next (q : List Nat) (x c : Nat)
    (hq : q ∈ terminalDomain 52) (hx : x ≤ 18) (hc : c ≤ 1)
    (hj : nextJoint q x c) :
    x ∈ fourthDomain (q.getD 2 0) := by
  have hq' := List.all_eq_true.mp checked52 q hq
  have hx' := List.all_eq_true.mp hq' x (List.mem_range.mpr (by omega))
  have hc' := List.all_eq_true.mp hx' c (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true hc') hj

/-- An original partial physical edge supplies exactly the destination used
by the finite implication, including the consumed source head. -/
theorem fourth_of_edge (q dst : List Nat) (x c : Nat)
    (hq : q ∈ terminalDomain 52) (hx : x ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 52 (q ++ [x]) dst c = true)
    (hj : JointPair (dst.getD 1 0) (dst.getD 2 0)) :
    x ∈ fourthDomain (q.getD 2 0) := by
  have ha : advance 52 = 1 := by decide
  simp only [partialEdgeB, ha, if_pos, Bool.and_eq_true,
    decide_eq_true_eq] at he
  have hn : next53 q x c = dst := he.2.2
  apply fourth_of_next q x c hq hx hc
  simpa only [nextJoint, hn] using hj

/-- Four forbidden fourth values are absent from every retained branch. -/
theorem fourth_exclusions (z x : Nat) (h : x ∈ fourthDomain z) :
    x ≠ 1 ∧ x ≠ 7 ∧ x ≠ 10 ∧ x ≠ 16 := by
  unfold fourthDomain at h
  split at h <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> omega

#print axioms fourth_of_next
#print axioms fourth_of_edge
#print axioms fourth_exclusions
end W20ScalarT240.Terminal53Predecessor
