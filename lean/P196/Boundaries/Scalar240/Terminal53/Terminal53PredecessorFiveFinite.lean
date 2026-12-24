import P196.Boundaries.Scalar240.Terminal53.Terminal53PredecessorFinite

/-!
Backward information about the actual phase53 third and fourth coefficients.
The four-cell certificate identifies every possible predecessor of third16.
The five-cell certificate binds the old inlet through the SAME displayed
fifth coefficient; it never treats the depth4 and depth5 bits as independent.
Source-only: compilation, official replay and endpoint audits pending.
-/
namespace W20ScalarT240.Terminal53PredecessorFive
open ExceptionalPrefix
open PrefixWindow45.Terminal53
open Terminal53Predecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def SourceSixteen (q : List Nat) (x c : Nat) : Prop :=
  (q = [13,8,6] ∨ q = [13,17,6]) ∧ x = 9 ∧ c = 1

instance (q : List Nat) (x c : Nat) : Decidable (SourceSixteen q x c) := by
  unfold SourceSixteen
  infer_instance

private theorem checked_four :
    (terminalDomain 52).all (fun q =>
      (List.range 19).all (fun x =>
        (List.range 2).all (fun c =>
          decide ((1 ≤ (next53 q x c).getD 2 0 ∧
            (next53 q x c).getD 2 0 ≤ 16) ∧
            ((next53 q x c).getD 2 0 = 16 -> SourceSixteen q x c))))) = true := by
  decide +kernel

/-- Every original moving four-cell edge from the seven retained triples
has third53 between1 and16. Third16 identifies its exact source form. -/
theorem third_information_of_edge (q dst : List Nat) (x c : Nat)
    (hq : q ∈ terminalDomain 52) (hx : x ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 52 (q ++ [x]) dst c = true) :
    (1 ≤ dst.getD 2 0 ∧ dst.getD 2 0 ≤ 16) ∧
      (dst.getD 2 0 = 16 -> SourceSixteen q x c) := by
  have hq' := List.all_eq_true.mp checked_four q hq
  have hx' := List.all_eq_true.mp hq' x (List.mem_range.mpr (by omega))
  have hc' := List.all_eq_true.mp hx' c (List.mem_range.mpr (by omega))
  have result := of_decide_eq_true hc'
  have ha : advance 52 = 1 := by decide
  simp only [partialEdgeB, ha, if_pos, Bool.and_eq_true,
    decide_eq_true_eq] at he
  have hn : next53 q x c = dst := he.2.2
  simpa only [hn] using result

def nextFive (q : List Nat) (y c : Nat) : List Nat :=
  (partialRaw 52 (q ++ [9,y]) c).drop 1

private theorem checked_five :
    ∀ y : Fin 19, ∀ c : Fin 2,
      (y.val + c.val) / 10 = 1 ->
        (nextFive [13,8,6] y.val c.val).getD 3 0 ≤ 9 ∧
        (nextFive [13,17,6] y.val c.val).getD 3 0 ≤ 9 := by
  decide +kernel

/-- If the actual high carry through source fourth9 is1, its high digit
is zero. The physical fifth-cell extension therefore bounds fourth53 by9.
The premise (y+c)/10=1 must come from the SAME actual source carry step. -/
theorem fourth_bound_of_edge (q dst : List Nat) (y c : Nat)
    (hq : q = [13,8,6] ∨ q = [13,17,6])
    (hy : y ≤ 18) (hc : c ≤ 1) (hcarry : (y+c)/10 = 1)
    (he : partialEdgeB 52 (q ++ [9,y]) dst c = true) :
    dst.getD 3 0 ≤ 9 := by
  have result := checked_five ⟨y,by omega⟩ ⟨c,by omega⟩ hcarry
  have ha : advance 52 = 1 := by decide
  simp only [partialEdgeB, ha, if_pos, Bool.and_eq_true,
    decide_eq_true_eq] at he
  have hn : nextFive q y c = dst := he.2.2
  rcases hq with rfl | rfl
  · simpa only [hn] using result.1
  · simpa only [hn] using result.2

#print axioms third_information_of_edge
#print axioms fourth_bound_of_edge
end W20ScalarT240.Terminal53PredecessorFive
