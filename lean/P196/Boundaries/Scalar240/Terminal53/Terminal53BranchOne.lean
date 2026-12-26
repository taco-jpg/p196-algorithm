import P196.Boundaries.Scalar240.Terminal53.Terminal53BranchOneFinite
import P196.Boundaries.Scalar240.Terminal53.Terminal53Caps
import P196.Boundaries.Scalar240.Suffixes.MovingNineTail

/-!
Actual third53=1 forces a nonzero high inlet at depth3. The proof follows
the same source/destination words to their shared scalar boundary.
The final no1 consumer retains its prospective target zero-port law as
an explicit ordinary hypothesis. Canonical acceptance remains pending.
-/
namespace W20ScalarT240.Terminal53BranchOne
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open PrefixWindow45.Terminal53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Accessibility adapter for the existing private prefix/getD identity. -/
private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

/-- Direct elimination of the original checker, as in Tail and SavedPrefixCap. -/
private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

/-- Read the source of third1 from one actual four-cell edge. -/
private theorem actual_one_source
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (h1 : (rows.getD (b+53) []).getD 2 0 = 1) :
    SourceOne ((rows.getD (b+52) []).take 3)
      ((rows.getD (b+52) []).getD 3 0)
      (highCarry (b+52) (rows.getD (b+52) []) 4) := by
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
  have hz1 : (Z.take 3).getD 2 0 = 1 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2 < 3)] using h1
  exact one_source_of_edge (Q.take 3) (Z.take 3) x c hq hx hcbit he hz1

/-- If the actual third53 is1, the SAME target's high inlet at depth3
cannot be0. This uses both source endpoint carries, without identifying
scalarCarry52, scalarCarry132 and scalarCarry212. -/
theorem caps_phase53_one_high_nonzero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (h1 : (rows.getD (b+53) []).getD 2 0 = 1) :
    highCarry (b+53) (rows.getD (b+53) []) 3 ≠ 0 := by
  intro hzero
  have hw4 := caps_width_four width rows hc
  let Q := rows.getD (b+52) []
  let Z := rows.getD (b+53) []
  have hlen : Q.length = width :=
    (caps_head_data width rows hc (b+52) (by omega)).source_length
  have hs := actual_one_source width rows hc b hb h1
  change SourceOne (Q.take 3) (Q.getD 3 0) (highCarry (b+52) Q 4) at hs
  rcases hs with ⟨hq, hq9, hhigh⟩
  have ht4 : Q.take 4 = Q.take 3 ++ [Q.getD 3 0] :=
    take_succ_getD Q 3 (by omega)
  have hports : leftLow (b+52) (cut (b+52)) = 0 ∧
      clock (b+52) = 1 ∧ advance (b+52) = 1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have hlow : lowCarry (b+52) Q 4 = 1 := by
    change (norm (Q.take 4) (leftLow (b+52) (cut (b+52)))).2 = 1
    rw [ht4, hq9, hports.1]
    rcases hq with hq | hq
    · rw [hq]
      rfl
    · rw [hq]
      rfl
  have he := caps_edge_at width rows hc (b+52) (by omega)
  have hnext : (b+52+1)%240 = b+53 := by omega
  rw [hnext] at he
  change edgeB width (b+52) Q Z = true at he
  exact MovingNineTail.moving_nine_tail_impossible
    width (b+52) (b+53) Q Z 4 he hports.2.1 hports.2.2
    (by decide) hw4 hq9 hlow hhigh hzero

/-- The owner's prospective depth3 zero-port law is an ordinary premise
on the SAME target row; no pending peer module is imported. -/
theorem caps_phase53_third_ne_one_of_zero_inlet
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (hport : (rows.getD (b+53) []).getD 2 0 = 1 ->
      highCarry (b+53) (rows.getD (b+53) []) 3 = 0) :
    (rows.getD (b+53) []).getD 2 0 ≠ 1 := by
  intro h1
  exact caps_phase53_one_high_nonzero width rows hc b hb h1 (hport h1)

#print axioms caps_phase53_one_high_nonzero
#print axioms caps_phase53_third_ne_one_of_zero_inlet
end W20ScalarT240.Terminal53BranchOne
