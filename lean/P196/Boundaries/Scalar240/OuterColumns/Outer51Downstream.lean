import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowEdges
import P196.Boundaries.Scalar240.WidthBounds.WidthFour

/-!
Downstream consequences of an explicit actual outer-column-2 restriction
at phases51/131/211. The five-edge obstruction and its actual-cap lift remain
owned by OuterThird51; this module neither assumes nor duplicates their proof.

Only the existing retained edge tables and Forward50 source list are used.
The temporary outer51 premise is an ordinary theorem hypothesis, not an axiom.
Source-only draft: canonical compilation, replay, and axiom audit are separate.
-/
namespace W20ScalarT240.PrefixWindow45.Outer51Downstream
open JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def phase50BadCheck : Bool :=
  (retainedEdgeTable 50).all fun e =>
    decide ((e.1 = [0,13,5] ∨ e.1 = [0,13,14] ∨ e.1 = [0,17,10]) →
      e.2.2.getD 2 0 = 9)

private theorem checked_phase50_bad : phase50BadCheck = true := by
  decide +kernel

/-- The same retained source/carry/target tuple forces outer third9 at51. -/
theorem phase50_bad_forces_nine (Q Z : List Nat) (c : Nat)
    (hmem : (Q,c,Z) ∈ retainedEdgeTable 50)
    (hbad : Q = [0,13,5] ∨ Q = [0,13,14] ∨ Q = [0,17,10]) :
    Z.getD 2 0 = 9 := by
  have h := List.all_eq_true.mp checked_phase50_bad (Q,c,Z) hmem
  exact (of_decide_eq_true h) hbad

/-- Three complete prefixes are excluded conditionally on the future
actual-cap outer51 theorem, with each original offset kept independent. -/
theorem caps_phase50_prefix_exclusions_of_outer51
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (h51 : ∀ b : Nat, (b = 0 ∨ b = 80 ∨ b = 160) →
      (rows.getD (b+51) []).getD 2 0 ≠ 9)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+50) []).take 3 ≠ [0,13,5] ∧
    (rows.getD (b+50) []).take 3 ≠ [0,13,14] ∧
    (rows.getD (b+50) []).take 3 ≠ [0,17,10] := by
  let Q := (rows.getD (b+50) []).take 3
  let Z := (rows.getD (b+51) []).take 3
  let c := highCarry (b+50) (rows.getD (b+50) []) 3
  have hm := caps_retained_edge_mem width rows
    (caps_width_four width rows hc) hc b hb 50 (by decide) (by decide)
  change (Q,c,Z) ∈ retainedEdgeTable 50 at hm
  have hn : Z.getD 2 0 ≠ 9 := by
    simpa only [Z, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2 : Nat) < 3 by decide)] using h51 b hb
  have hnone : ¬(Q = [0,13,5] ∨ Q = [0,13,14] ∨ Q = [0,17,10]) := by
    intro hbad
    exact hn (phase50_bad_forces_nine Q Z c hm hbad)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hnone (Or.inl h)
  · intro h
    exact hnone (Or.inr (Or.inl h))
  · intro h
    exact hnone (Or.inr (Or.inr h))

private def phase50ThirdFiveCheck : Bool :=
  (forwardDomain 50).all fun Q =>
    decide (Q.getD 2 0 = 5 → Q = [0,13,5])

private theorem checked_phase50_third_five : phase50ThirdFiveCheck = true := by
  decide +kernel

/-- The third coefficient5 has a unique source tuple in Forward50.
There is deliberately no analogous global third10 or third14 assertion. -/
theorem caps_phase50_third_ne_five_of_outer51
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (h51 : ∀ b : Nat, (b = 0 ∨ b = 80 ∨ b = 160) →
      (rows.getD (b+51) []).getD 2 0 ≠ 9)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+50) []).getD 2 0 ≠ 5 := by
  have hF := (caps_offset_forward_profile width rows
    (caps_width_four width rows hc) hc b hb) 50 (by decide) (by decide)
  have hbad := (caps_phase50_prefix_exclusions_of_outer51
    width rows hc h51 b hb).1
  intro hv
  have hv' : ((rows.getD (b+50) []).take 3).getD 2 0 = 5 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2 : Nat) < 3 by decide)] using hv
  have h := List.all_eq_true.mp checked_phase50_third_five
    ((rows.getD (b+50) []).take 3) hF
  exact hbad ((of_decide_eq_true h) hv')

private def phase49TwoCarryCheck : Bool :=
  (retainedEdgeTable 49).all fun e =>
    decide (e.1.getD 2 0 = 2 → e.2.2.getD 2 0 ≠ 5 → e.2.1 = 0)

private theorem checked_phase49_two_carry : phase49TwoCarryCheck = true := by
  decide +kernel

/-- A surviving outer third2 at49 forces the actual H[49][3] to zero.
This is a conditional carry conclusion, not an exclusion of third2. -/
theorem caps_phase49_two_forces_highCarry_zero_of_outer51
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (h51 : ∀ b : Nat, (b = 0 ∨ b = 80 ∨ b = 160) →
      (rows.getD (b+51) []).getD 2 0 ≠ 9)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (h2 : (rows.getD (b+49) []).getD 2 0 = 2) :
    highCarry (b+49) (rows.getD (b+49) []) 3 = 0 := by
  let Q := (rows.getD (b+49) []).take 3
  let Z := (rows.getD (b+50) []).take 3
  let c := highCarry (b+49) (rows.getD (b+49) []) 3
  have hm := caps_retained_edge_mem width rows
    (caps_width_four width rows hc) hc b hb 49 (by decide) (by decide)
  change (Q,c,Z) ∈ retainedEdgeTable 49 at hm
  have hQ : Q.getD 2 0 = 2 := by
    simpa only [Q, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2 : Nat) < 3 by decide)] using h2
  have hZ : Z.getD 2 0 ≠ 5 := by
    simpa only [Z, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2 : Nat) < 3 by decide)] using
        caps_phase50_third_ne_five_of_outer51 width rows hc h51 b hb
  have h := List.all_eq_true.mp checked_phase49_two_carry (Q,c,Z) hm
  have himp : Q.getD 2 0 = 2 → Z.getD 2 0 ≠ 5 → c = 0 :=
    of_decide_eq_true h
  exact himp hQ hZ

/-- A closed witness to the limitation of the retained-prefix relation.
These are four shared retained edges, not an actual cap or full-word return. -/
theorem retained_third_two_survives_outer51_cut :
    (([10,6,2],0,[0,13,4]) : List Nat × Nat × List Nat) ∈ retainedEdgeTable 49 ∧
    (([0,13,4],0,[6,4,8]) : List Nat × Nat × List Nat) ∈ retainedEdgeTable 50 ∧
    (([6,4,8],0,[13,8,16]) : List Nat × Nat × List Nat) ∈ retainedEdgeTable 51 ∧
    (([13,8,16],0,[12,15]) : List Nat × Nat × List Nat) ∈ retainedEdgeTable 52 ∧
    ([10,6,2] : List Nat).getD 2 0 = 2 ∧
    ([6,4,8] : List Nat).getD 2 0 ≠ 9 := by
  decide +kernel

#print axioms phase50_bad_forces_nine
#print axioms caps_phase50_prefix_exclusions_of_outer51
#print axioms caps_phase50_third_ne_five_of_outer51
#print axioms caps_phase49_two_forces_highCarry_zero_of_outer51
#print axioms retained_third_two_survives_outer51_cut
end W20ScalarT240.PrefixWindow45.Outer51Downstream
