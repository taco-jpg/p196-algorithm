import P196.Boundaries.Scalar240.Terminal53.Terminal53SixFourthFinite
import P196.Boundaries.Scalar240.Terminal53.Terminal53PredecessorFive

/-!
Actual-row projection of the saved five-cell predecessor calculation.
Third53=6 bounds the SAME fourth53 by14. The real source fifth cell and
its depth5 high inlet are bound through one original partial edge; no
independent depth4 carry or finite-width model assumption is introduced.
Source-only pending canonical verification. The private take/getD helper
is copied unchanged from Terminal53PredecessorFive, with no new credit.
-/
namespace W20ScalarT240.Terminal53SixFourth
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


/-- Original caps force this bound at each independently indexed phase.
The source depth5 bit belongs to the displayed actual fifth coefficient. -/
theorem caps_phase53_six_fourth_le_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (h6 : (rows.getD (b+53) []).getD 2 0 = 6) :
    (rows.getD (b+53) []).getD 3 0 ≤ 14 := by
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
  have hz6 : (Z.take 4).getD 2 0 = 6 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2 < 4)] using h6
  rw [ht5'] at he
  have hf := fourth_bound_of_six_edge (Q.take 3) (Z.take 4) x y c
    hq hx hy hcbit he hz6
  change Z.getD 3 0 ≤ 14
  simpa only [List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by decide : 3 < 4)] using hf

#print axioms caps_phase53_six_fourth_le_fourteen
end W20ScalarT240.Terminal53SixFourth
