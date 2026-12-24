import P196.Boundaries.Scalar240.Terminal53.Terminal53PredecessorFinite
import P196.Boundaries.Scalar240.Terminal53.Terminal53Caps
import P196.Boundaries.Scalar240.OuterColumns.OuterJoint53To61
import P196.Boundaries.Scalar240.Core.JointPhysical

/-!
Actual-cap application of the phase52 fourth-coordinate certificate.
The four-cell source, three-cell destination and omitted-tail carry come
from the same original edge at52,132 or212. Only the known exterior ports
are transported to phase52; no unknown rows or suffix carries are equated.
-/
namespace W20ScalarT240.Terminal53Predecessor
open ExceptionalPrefix PrefixWindow45
open PrefixWindow45.Terminal53 OuterJoint53To61

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- The private list adapter already used by PrefixWindowCaps, specialized
here without exposing or changing any existing declaration. -/
private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem actual_next_joint
    (width : Nat) (rows : List (List Nat)) (hw : 3 ≤ width)
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    JointPair ((rows.getD (b+53) []).getD 1 0)
      ((rows.getD (b+53) []).getD 2 0) := by
  rcases hb with rfl | rfl | rfl
  · simpa using OuterJoint53To61.caps_pair_domain width rows hw hc (0 : Fin 3)
  · simpa using OuterJoint53To61.caps_pair_domain width rows hw hc (1 : Fin 3)
  · simpa using OuterJoint53To61.caps_pair_domain width rows hw hc (2 : Fin 3)

/-- Necessary fourth values on each actual phase52 row. The suffix inlet is
the actual highCarry at depth4, rather than an independently chosen bit. -/
theorem caps_phase52_fourth_relation
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+52) []).getD 3 0 ∈
      fourthDomain ((rows.getD (b+52) []).getD 2 0) := by
  have hw4 := caps_width_four width rows hc
  let Q := rows.getD (b+52) []
  let Z := rows.getD (b+53) []
  let x := Q.getD 3 0
  let c := JointChargeSupport.highCarry (b+52) Q 4
  have hlen : Q.length = width :=
    (caps_head_data width rows hc (b+52) (by omega)).source_length
  have ht4 : Q.take 4 = Q.take 3 ++ [x] :=
    take_succ_getD Q 3 (by omega)
  have hq := (PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb) 52 (by decide) (by decide)
  change Q.take 3 ∈ terminalDomain 52 at hq
  have he := caps_window_partial_edge width rows hc b hb 52 (by decide)
    4 (by decide) hw4
  have ha : advance 52 = 1 := by decide
  rw [ha] at he
  change partialEdgeB 52 (Q.take 4) (Z.take 3) c = true at he
  rw [ht4] at he
  have hguards := he
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hguards
  have hx : x ≤ 18 := by
    exact of_decide_eq_true
      (List.all_eq_true.mp hguards.1.1.1.1.2 x (by simp))
  have hcbit : c ≤ 1 := hguards.1.1.2
  have hjActual := actual_next_joint width rows (by omega) hc b hb
  change JointPair (Z.getD 1 0) (Z.getD 2 0) at hjActual
  have hj : JointPair ((Z.take 3).getD 1 0) ((Z.take 3).getD 2 0) := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 1 < 3),
      List.getElem?_take_of_lt (by decide : 2 < 3)] using hjActual
  have hfourth := fourth_of_edge (Q.take 3) (Z.take 3) x c
    hq hx hcbit he hj
  change x ∈ fourthDomain (Q.getD 2 0)
  simpa only [List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by decide : 2 < 3)] using hfourth

/-- Four forbidden actual fourth coefficients, independently at52,132,212.
This does not constrain the actual omitted-tail inlet to a single value. -/
theorem caps_phase52_fourth_exclusions
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+52) []).getD 3 0 ≠ 1 ∧
      (rows.getD (b+52) []).getD 3 0 ≠ 7 ∧
      (rows.getD (b+52) []).getD 3 0 ≠ 10 ∧
      (rows.getD (b+52) []).getD 3 0 ≠ 16 := by
  exact fourth_exclusions _ _
    (caps_phase52_fourth_relation width rows hc b hb)

#print axioms caps_phase52_fourth_relation
#print axioms caps_phase52_fourth_exclusions
end W20ScalarT240.Terminal53Predecessor
