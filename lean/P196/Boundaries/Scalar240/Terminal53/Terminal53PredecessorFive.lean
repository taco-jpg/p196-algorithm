import P196.Boundaries.Scalar240.Terminal53.Terminal53PredecessorFiveFinite
import P196.Boundaries.Scalar240.Terminal53.Terminal53Caps
import P196.Boundaries.Scalar240.WidthBounds.WidthFive
import P196.Boundaries.Scalar240.Core.JointPhysical

/-!
Actual third53 bounds and a shared-carry obstruction to third53=16.
The only external target law is an explicit ordinary fourth-lower-bound
premise. No pending peer theorem or target-row carry choice is imported.
-/
namespace W20ScalarT240.Terminal53PredecessorFive
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open PrefixWindow45.Terminal53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Reuses the private take/getD adapter from PrefixWindowCaps. -/
private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

/-- Accessibility adapter for the already-proved private
JointChargeSupport.high_carry_step, with the same normalization proof. -/
private theorem depth4_from_depth5 (t : Nat) (Q : List Nat)
    (hQ : 5 ≤ Q.length) :
    highCarry t Q 4 = (Q.getD 4 0 + highCarry t Q 5) / 10 := by
  have hj : 4 < Q.length := by omega
  have hg : Q.getD 4 0 = Q[4]'hj := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq, hg]
  rfl

/-- One physical five-to-four edge and its shared depth4/depth5 inlet.
There is no new target-row inlet variable. -/
private theorem actual_five_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    partialEdgeB 52 ((rows.getD (b+52) []).take 5)
      ((rows.getD (b+53) []).take 4)
      (highCarry (b+52) (rows.getD (b+52) []) 5) = true ∧
    highCarry (b+52) (rows.getD (b+52) []) 4 =
      ((rows.getD (b+52) []).getD 4 0 +
        highCarry (b+52) (rows.getD (b+52) []) 5) / 10 := by
  have hw5 := caps_width_five width rows hc
  have hlen := (caps_head_data width rows hc (b+52) (by omega)).source_length
  have he := caps_window_partial_edge width rows hc b hb 52 (by decide)
    5 (by decide) hw5
  have ha : advance 52 = 1 := by decide
  rw [ha] at he
  change partialEdgeB 52 ((rows.getD (b+52) []).take 5)
    ((rows.getD (b+53) []).take 4)
    (highCarry (b+52) (rows.getD (b+52) []) 5) = true at he
  exact ⟨he, depth4_from_depth5 (b+52) (rows.getD (b+52) []) (by omega)⟩

/-- Both destination bounds and the exact predecessor of third16 are read
from one actual four-cell prefix and its actual depth4 suffix inlet. -/
private theorem actual_four_information
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (1 ≤ (rows.getD (b+53) []).getD 2 0 ∧
      (rows.getD (b+53) []).getD 2 0 ≤ 16) ∧
    ((rows.getD (b+53) []).getD 2 0 = 16 →
      SourceSixteen ((rows.getD (b+52) []).take 3)
        ((rows.getD (b+52) []).getD 3 0)
        (highCarry (b+52) (rows.getD (b+52) []) 4)) := by
  have hw4 := caps_width_four width rows hc
  let Q := rows.getD (b+52) []
  let Z := rows.getD (b+53) []
  let x := Q.getD 3 0
  let c := highCarry (b+52) Q 4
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
  have hinfo := third_information_of_edge (Q.take 3) (Z.take 3) x c
    hq hx hcbit he
  change (1 ≤ Z.getD 2 0 ∧ Z.getD 2 0 ≤ 16) ∧
    (Z.getD 2 0 = 16 → SourceSixteen (Q.take 3) x c)
  simpa only [List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by decide : 2 < 3)] using hinfo

/-- The actual third coefficient at53,133,213 lies between1 and16.
No unaccepted peer fourth-coordinate premise is used. -/
theorem caps_phase53_third_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    1 ≤ (rows.getD (b+53) []).getD 2 0 ∧
      (rows.getD (b+53) []).getD 2 0 ≤ 16 :=
  (actual_four_information width rows hc b hb).1

/-- If the actual third53 is16, its SAME actual fourth53 is at most9.
The source depth4 bit is linked to the displayed fifth cell and depth5
bit before the five-cell finite implication is applied. -/
theorem caps_phase53_sixteen_fourth_le_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (h16 : (rows.getD (b+53) []).getD 2 0 = 16) :
    (rows.getD (b+53) []).getD 3 0 ≤ 9 := by
  have hw5 := caps_width_five width rows hc
  let Q := rows.getD (b+52) []
  let Z := rows.getD (b+53) []
  let x := Q.getD 3 0
  let y := Q.getD 4 0
  let c4 := highCarry (b+52) Q 4
  let c5 := highCarry (b+52) Q 5
  have hlen : Q.length = width :=
    (caps_head_data width rows hc (b+52) (by omega)).source_length
  have hs := (actual_four_information width rows hc b hb).2 h16
  change SourceSixteen (Q.take 3) x c4 at hs
  rcases hs with ⟨hq16, hx9, hc41⟩
  have ht4 : Q.take 4 = Q.take 3 ++ [x] :=
    take_succ_getD Q 3 (by omega)
  have ht5 : Q.take 5 = Q.take 4 ++ [y] :=
    take_succ_getD Q 4 (by omega)
  have ht5' : Q.take 5 = Q.take 3 ++ [9,y] := by
    rw [ht5, ht4, hx9, List.append_assoc] <;> rfl
  have hpair := actual_five_edge width rows hc b hb
  have he5 := hpair.1
  have hlink := hpair.2
  change partialEdgeB 52 (Q.take 5) (Z.take 4) c5 = true at he5
  change c4 = (y+c5)/10 at hlink
  have hcarry : (y+c5)/10 = 1 := hlink.symm.trans hc41
  have hguards := he5
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hguards
  have hy : y ≤ 18 := by
    have hyMem : y ∈ Q.take 5 := by
      rw [ht5]
      simp
    exact of_decide_eq_true
      (List.all_eq_true.mp hguards.1.1.1.1.2 y hyMem)
  have hc5 : c5 ≤ 1 := hguards.1.1.2
  rw [ht5'] at he5
  have hf := fourth_bound_of_edge (Q.take 3) (Z.take 4) y c5
    hq16 hy hc5 hcarry he5
  change Z.getD 3 0 ≤ 9
  simpa only [List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by decide : 3 < 4)] using hf

/-- Conditional discharge of third16. The target lower bound is an
ordinary explicit hypothesis; no pending peer theorem is imported. -/
theorem caps_phase53_third_ne_sixteen_of_lower_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (hfourth : (rows.getD (b+53) []).getD 2 0 = 16 →
      11 ≤ (rows.getD (b+53) []).getD 3 0) :
    (rows.getD (b+53) []).getD 2 0 ≠ 16 := by
  intro h16
  have hlo := hfourth h16
  have hhi := caps_phase53_sixteen_fourth_le_nine width rows hc b hb h16
  omega

#print axioms caps_phase53_third_bounds
#print axioms caps_phase53_sixteen_fourth_le_nine
#print axioms caps_phase53_third_ne_sixteen_of_lower_bound
end W20ScalarT240.Terminal53PredecessorFive
