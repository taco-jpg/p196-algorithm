import P196.W20ScalarT240.Terminal53B13FifthChain

/-!
The SAME actual52 five-prefix determines the full actual53 four-prefix.
The inlet at52 is kept distinct from the earlier49 high carry. Its
correlation is supplied only by FifthChain. No forward lower bound is
assumed by the source52 endpoint. SOURCE ONLY: canonical verification pending.
-/
namespace W20ScalarT240.Terminal53B13Target
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem inlet_bound (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) : c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.1.1.2

/-- A literal moving52 prefix, with its own actual omitted-suffix inlet.
The parameter k records the earlier49 carry correlation, not this inlet. -/
private theorem target_of_fifth (Y c k : Nat) (dst : List Nat)
    (hc : c≤1)
    (hY : (Y=8 ∧ k=0) ∨ (Y=17 ∧ k=0) ∨ (Y=18 ∧ k=1))
    (he : partialEdgeB 52 [13,17,2,13,Y] dst c=true) :
    dst=[12,10,6,12+k] := by
  have ha : advance 52=1 := by decide
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  have hout : (partialRaw 52 [13,17,2,13,Y] c).drop 1=dst := he.2.2
  have hbit : c=0 ∨ c=1 := by omega
  rcases hY with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hbit with rfl | rfl <;> exact hout.symm

private theorem source_shape (Q : List Nat)
    (h : Q.take 5∈[[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]]) :
    Q.take 5=[13,17,2,13,Q.getD 4 0] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with hp | hp | hp <;>
    rw [←getD_take_lt Q 5 4 (by decide),hp] <;> rfl

/-- The original52 B13 fifth fixes the complete actual53 four-prefix
through the SAME actual49 high carry. No forward lower bound is assumed. -/
theorem caps_phase52_b13_target
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 5∈
      [[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]]) :
    (rows.getD (b+53) []).take 4 =
      [12,10,6,12+highCarry (b+49) (rows.getD (b+49) []) 5] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let Y := (Q 52).getD 4 0
  let k := highCarry (b+49) (Q 49) 5
  let c52 := highCarry (b+52) (Q 52) 5
  have hist := Terminal53B13FifthChain.caps_phase52_b13_exact_fifths
    width rows hc b hb h52
  have hcorrelation : (Y=8 ∧ k=0) ∨ (Y=17 ∧ k=0) ∨ (Y=18 ∧ k=1) := by
    rcases hist with ⟨hY,_,hk,_,_,_⟩ | ⟨hY,_,hk,_,_,_⟩ | ⟨hY,_,hk,_,_,_⟩
    · exact Or.inl ⟨hY,hk⟩
    · exact Or.inr (Or.inl ⟨hY,hk⟩)
    · exact Or.inr (Or.inr ⟨hY,hk⟩)
  have hshape := source_shape (Q 52) h52
  change (Q 52).take 5=[13,17,2,13,Y] at hshape
  have he := caps_window_partial_edge width rows hc b hb 52 (by decide)
    5 (by decide) (caps_width_five width rows hc)
  change partialEdgeB 52 ((Q 52).take 5) ((Q 53).take 4) c52=true at he
  rw [hshape] at he
  exact target_of_fifth Y c52 k ((Q 53).take 4)
    (inlet_bound 52 _ _ _ he) hcorrelation he

/-- The phase53 specialization keeps third6 和 fourth>=12 explicit. -/
theorem caps_phase53_six_lower_target
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : 12≤(rows.getD (b+53) []).getD 3 0) :
    (rows.getD (b+53) []).take 4 =
      [12,10,6,12+highCarry (b+49) (rows.getD (b+49) []) 5] := by
  exact caps_phase52_b13_target width rows hc b hb
    (Terminal53C13Boundary.caps_phase53_six_lower_B_predecessors
      width rows hc b hb h6 h12)

#print axioms caps_phase52_b13_target
#print axioms caps_phase53_six_lower_target
end W20ScalarT240.Terminal53B13Target
