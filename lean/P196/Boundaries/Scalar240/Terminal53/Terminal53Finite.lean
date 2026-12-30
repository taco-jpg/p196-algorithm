import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowEdges

/-!
A finite backward-support certificate on the already accepted temporal tables.
The only proposed new boundary is terminal53 = [[12,10],[12,14]].
The actual-cap derivation of that boundary belongs to the separate phase53 lane.
This file has no cap premise and does not prove that boundary.
Source-only draft; canonical compilation, official replay, and audit are pending.
-/
namespace W20ScalarT240.PrefixWindow45.Terminal53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- Saved backward support sets, derived from the retained tables only. -/
def terminalDomain (s : Nat) : List (List Nat) :=
  match s with
  | 45 => [[4,5,9,10],[4,5,9,12],[4,5,9,13],[4,5,10,4],[4,5,10,9],[4,5,12,0],[4,5,12,4],[4,5,12,5],[4,5,12,9],[4,5,12,10],[4,5,12,14],[4,5,14,9],[4,5,14,10],[4,5,14,12],[4,5,16,10],[4,5,16,14],[4,5,16,15],[4,5,17,0],[4,5,17,4],[4,5,17,9],[4,7,12,1],[4,7,12,2],[4,7,12,6],[4,7,12,12],[4,7,12,14],[4,7,12,16],[4,7,12,17],[4,7,12,18],[4,7,13,1],[4,7,13,2],[4,7,13,3],[4,7,13,4],[4,7,13,6],[4,7,13,8],[4,7,13,9],[4,7,14,4],[4,7,14,9],[4,7,16,9],[4,7,16,11],[4,7,16,12],[4,7,16,14],[4,7,16,16],[4,7,17,2],[4,7,17,6],[4,7,17,7],[4,7,17,8],[4,7,17,11],[4,7,17,12],[4,7,17,13],[4,7,17,16],[4,7,17,18],[9,5,0,4],[9,5,2,0],[9,5,2,1],[9,5,2,5],[9,5,2,10],[9,5,2,15],[9,5,4,10],[9,5,4,12],[9,5,4,13],[9,5,6,10],[9,5,6,11],[9,5,6,15],[9,5,7,0],[9,5,7,4],[9,5,7,5],[9,7,2,0],[9,7,2,2],[9,7,2,6],[9,7,2,7],[9,7,2,9],[9,7,2,12],[9,7,2,13],[9,7,2,14],[9,7,2,17],[9,7,3,2],[9,7,3,4],[9,7,3,6],[9,7,3,7],[9,7,3,8],[9,7,3,9],[9,7,4,4],[9,7,6,9],[9,7,6,10],[9,7,6,12],[9,7,6,14],[9,7,6,16],[9,7,6,17],[9,7,7,2],[9,7,7,3],[9,7,7,7],[9,7,7,9],[9,7,7,12],[9,7,7,14],[9,7,7,16],[9,7,7,17],[9,7,7,18]]
  | 46 => [[9,11,0,9],[9,11,4,1],[9,11,4,2],[9,11,4,10],[9,11,4,11],[9,11,5,0],[9,11,5,1],[9,11,5,10],[9,11,9,0],[9,11,9,1],[9,11,9,5],[9,11,9,6],[9,11,13,1],[9,11,13,2],[9,11,13,10],[9,11,13,11],[9,11,14,0],[9,11,14,1],[9,11,14,9],[9,11,14,10],[9,15,4,0],[9,15,4,4],[9,15,4,5],[9,15,4,13],[9,15,4,14],[9,15,5,5],[9,15,5,6],[9,15,5,9],[9,15,5,14],[9,15,5,15],[9,15,5,18],[9,15,6,4],[9,15,6,5],[9,15,6,8],[9,15,6,9],[9,15,6,13],[9,15,6,14],[9,15,6,17],[9,15,6,18],[9,15,8,9],[9,15,13,0],[9,15,13,4],[9,15,13,5],[9,15,13,9],[9,15,13,13],[9,15,13,14],[9,15,14,5],[9,15,14,6],[9,15,14,14],[9,15,14,15],[9,15,14,18],[9,15,15,4],[9,15,15,5],[9,15,15,8],[9,15,15,13],[9,15,15,14],[9,15,15,17],[9,15,15,18]]
  | 47 => [[13,1,1,10],[13,1,1,11],[13,1,1,15],[13,1,1,16],[13,1,2,10],[13,1,6,5],[13,1,6,6],[13,1,7,5],[13,1,7,6],[13,5,10,4],[13,5,10,8],[13,5,10,9],[13,5,11,10],[13,5,11,11],[13,5,11,14],[13,5,11,15],[13,5,12,10],[13,5,12,11],[13,5,12,14],[13,5,12,15],[13,5,12,16],[13,5,14,18]]
  | 48 => [[7,3,3,1],[7,3,3,2],[7,3,3,3],[7,3,3,10],[7,3,3,11],[7,3,3,12],[7,3,5,1],[7,3,12,10],[7,3,12,11],[7,3,12,12],[7,3,14,10],[7,3,14,11],[7,3,14,12],[7,3,14,13],[7,12,0,9],[7,12,0,18],[7,12,3,1],[7,12,3,2],[7,12,3,3],[7,12,3,10],[7,12,3,11],[7,12,3,12],[7,12,5,1],[7,12,5,2],[7,12,5,3],[7,12,5,4],[7,12,5,10],[7,12,5,11],[7,12,5,12],[7,12,5,13],[7,12,9,18]]
  | 49 => [[10,3,9],[10,6,4],[10,6,5],[10,6,6],[10,8,6],[10,8,7],[10,8,8],[10,8,9]]
  | 50 => [[0,8,9],[0,13,9],[0,13,10],[0,13,12],[0,17,12],[0,17,14],[0,17,16],[0,17,18]]
  | 51 => [[6,4,3],[6,4,5],[6,4,7],[6,8,11],[6,8,13],[6,8,15],[6,8,17]]
  | 52 => [[13,8,6],[13,8,11],[13,8,15],[13,17,2],[13,17,6],[13,17,11],[13,17,15]]
  | 53 => [[12,10],[12,14]]
  | _ => []

private def terminalStepCheck (s : Nat) : Bool :=
  (retainedEdgeTable s).all fun edge =>
    decide (edge.2.2 ∈ terminalDomain (s+1) →
      edge.1 ∈ terminalDomain s)

private theorem checked_terminal45 : terminalStepCheck 45 = true := by
  decide +kernel

private theorem checked_terminal46 : terminalStepCheck 46 = true := by
  decide +kernel

private theorem checked_terminal47 : terminalStepCheck 47 = true := by
  decide +kernel

private theorem checked_terminal48 : terminalStepCheck 48 = true := by
  decide +kernel

private theorem checked_terminal49 : terminalStepCheck 49 = true := by
  decide +kernel

private theorem checked_terminal50 : terminalStepCheck 50 = true := by
  decide +kernel

private theorem checked_terminal51 : terminalStepCheck 51 = true := by
  decide +kernel

private theorem checked_terminal52 : terminalStepCheck 52 = true := by
  decide +kernel

private theorem terminal_step_checked (s : Nat)
    (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    terminalStepCheck s = true := by
  have hs : s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨
      s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_terminal45
  · exact checked_terminal46
  · exact checked_terminal47
  · exact checked_terminal48
  · exact checked_terminal49
  · exact checked_terminal50
  · exact checked_terminal51
  · exact checked_terminal52

/-- Every retained edge entering the restricted successor domain has its
source in the corresponding saved predecessor domain. The same tuple and
carry are used; no existential replacement of an actual field occurs. -/
theorem terminal_previous (s : Nat) (hs0 : 45 ≤ s) (hs1 : s ≤ 52)
    (Q Z : List Nat) (c : Nat)
    (he : (Q, c, Z) ∈ retainedEdgeTable s)
    (hZ : Z ∈ terminalDomain (s+1)) :
    Q ∈ terminalDomain s := by
  have hall := terminal_step_checked s hs0 hs1
  unfold terminalStepCheck at hall
  have hrow := List.all_eq_true.mp hall (Q, c, Z) he
  exact (of_decide_eq_true hrow) hZ

/-- Counts of the literal certificate domains, not a source-state census. -/
theorem terminal_domain_counts :
    (List.range 9).map (fun i => (terminalDomain (45+i)).length) =
      [97,58,22,31,8,8,7,7,2] := by
  decide +kernel

#print axioms terminal_previous
#print axioms terminal_domain_counts
end W20ScalarT240.PrefixWindow45.Terminal53
