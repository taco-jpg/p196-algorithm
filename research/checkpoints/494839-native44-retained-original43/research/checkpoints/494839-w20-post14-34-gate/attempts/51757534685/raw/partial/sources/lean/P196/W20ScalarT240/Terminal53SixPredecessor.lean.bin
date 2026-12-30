import P196.W20ScalarT240.Terminal53SixFourthRefinement
import P196.W20ScalarT240.Terminal53SixFourth

/-!
Actual-row consumers of the saved third-six predecessor refinement.
The lower bound twelve stays explicit, independent of pending Fourth53.
The equality-fourteen endpoint records the actual source prefix and inlet.
Private adapters are copied with attribution to Terminal53PredecessorFive
and Terminal53SixFourth, not new results. SOURCE ONLY: verification pending.
-/
namespace W20ScalarT240.Terminal53SixPredecessor
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open PrefixWindow45.Terminal53
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

/-- One original edge with its same actual suffix carry. -/
private theorem actual_five_information
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    let Q := rows.getD (b+52) []
    let Z := rows.getD (b+53) []
    Q.take 3 ∈ terminalDomain 52 ∧
      Q.getD 3 0 ≤ 18 ∧ Q.getD 4 0 ≤ 18 ∧
      highCarry (b+52) Q 5 ≤ 1 ∧
      partialEdgeB 52 (Q.take 3 ++ [Q.getD 3 0,Q.getD 4 0])
        (Z.take 4) (highCarry (b+52) Q 5) = true := by
  have hw5 := caps_width_five width rows hc
  let Q := rows.getD (b+52) []
  let Z := rows.getD (b+53) []
  let x := Q.getD 3 0
  let y := Q.getD 4 0
  let c := highCarry (b+52) Q 5
  have hlen : Q.length = width :=
    (caps_head_data width rows hc (b+52) (by omega)).source_length
  have ht4 : Q.take 4 = Q.take 3 ++ [x] :=
    take_succ_getD Q 3 (by omega)
  have ht5 : Q.take 5 = Q.take 4 ++ [y] :=
    take_succ_getD Q 4 (by omega)
  have ht5' : Q.take 5 = Q.take 3 ++ [x,y] := by
    rw [ht5, ht4, List.append_assoc] <;> rfl
  have hq := (PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb) 52 (by decide) (by decide)
  change Q.take 3 ∈ terminalDomain 52 at hq
  have he := caps_window_partial_edge width rows hc b hb 52 (by decide)
    5 (by decide) hw5
  have ha : advance 52 = 1 := by decide
  rw [ha] at he
  change partialEdgeB 52 (Q.take 5) (Z.take 4) c = true at he
  have hguards := he
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hguards
  have hx : x ≤ 18 := by
    exact of_decide_eq_true
      (List.all_eq_true.mp hguards.1.1.1.1.2 x (by rw [ht5']; simp))
  have hy : y ≤ 18 := by
    exact of_decide_eq_true
      (List.all_eq_true.mp hguards.1.1.1.1.2 y (by rw [ht5']; simp))
  have hcbit : c ≤ 1 := hguards.1.1.2
  rw [ht5'] at he
  exact ⟨hq,hx,hy,hcbit,he⟩

/-- The SAME predecessor row is refined under an explicit target lower bound.
This does not import or assert the pending forward Fourth53 result. -/
theorem caps_phase53_six_predecessor_of_twelve
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (h6 : (rows.getD (b+53) []).getD 2 0 = 6)
    (h12 : 12 ≤ (rows.getD (b+53) []).getD 3 0) :
    let Q := rows.getD (b+52) []
    (Q.take 3 = [13,8,11] ∨ Q.take 3 = [13,17,2] ∨
      Q.take 3 = [13,17,11]) ∧
    ((Q.getD 3 0 = 4 ∧
       (Q.getD 4 0 = 8 ∨ Q.getD 4 0 = 9 ∨
        Q.getD 4 0 = 17 ∨ Q.getD 4 0 = 18)) ∨
     (Q.getD 3 0 = 13 ∧
       (Q.getD 4 0 = 8 ∨ Q.getD 4 0 = 17 ∨ Q.getD 4 0 = 18))) := by
  let Q := rows.getD (b+52) []
  let Z := rows.getD (b+53) []
  obtain ⟨hq,hx,hy,hcbit,he⟩ := actual_five_information width rows hc b hb
  have h6' : (Z.take 4).getD 2 0 = 6 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2 < 4)] using h6
  have h12' : 12 ≤ (Z.take 4).getD 3 0 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 3 < 4)] using h12
  exact Terminal53SixFourthRefinement.source_of_six_fourth_ge_twelve
    (Q.take 3) (Z.take 4) (Q.getD 3 0) (Q.getD 4 0)
    (highCarry (b+52) Q 5) hq hx hy hcbit he h6' h12'

/-- Equality fourteen forces three actual source prefixes and the SAME
depth-five high inlet one; it does not assert full-cap realizability. -/
theorem caps_phase53_six_fourteen_predecessor
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (h6 : (rows.getD (b+53) []).getD 2 0 = 6)
    (h14 : (rows.getD (b+53) []).getD 3 0 = 14) :
    let Q := rows.getD (b+52) []
    Q.take 5 ∈ [[13,8,11,4,9],[13,17,2,4,9],[13,17,11,4,9]] ∧
      highCarry (b+52) Q 5 = 1 := by
  let Q := rows.getD (b+52) []
  let Z := rows.getD (b+53) []
  obtain ⟨hq,hx,hy,hcbit,he⟩ := actual_five_information width rows hc b hb
  have h6' : (Z.take 4).getD 2 0 = 6 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2 < 4)] using h6
  have h14' : (Z.take 4).getD 3 0 = 14 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 3 < 4)] using h14
  obtain ⟨hx4,hy9,hc1,hshape⟩ :=
    Terminal53SixFourth.fourteen_of_six_edge
      (Q.take 3) (Z.take 4) (Q.getD 3 0) (Q.getD 4 0)
      (highCarry (b+52) Q 5) hq hx hy hcbit he h6' h14'
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length = width :=
    (caps_head_data width rows hc (b+52) (by omega)).source_length
  have ht4 : Q.take 4 = Q.take 3 ++ [Q.getD 3 0] :=
    take_succ_getD Q 3 (by omega)
  have ht5 : Q.take 5 = Q.take 4 ++ [Q.getD 4 0] :=
    take_succ_getD Q 4 (by omega)
  have ht5' : Q.take 5 = Q.take 3 ++ [Q.getD 3 0,Q.getD 4 0] := by
    rw [ht5,ht4,List.append_assoc] <;> rfl
  constructor
  · change Q.take 5 ∈ [[13,8,11,4,9],[13,17,2,4,9],[13,17,11,4,9]]
    rw [ht5',hx4,hy9]
    rcases hshape with hshape | hshape | hshape
    · rw [hshape] <;> decide
    · rw [hshape] <;> decide
    · rw [hshape] <;> decide
  · exact hc1

#print axioms caps_phase53_six_predecessor_of_twelve
#print axioms caps_phase53_six_fourteen_predecessor
end W20ScalarT240.Terminal53SixPredecessor
