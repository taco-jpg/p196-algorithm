import P196.W20ScalarT240.Terminal53B13FifthChainFinite
import P196.W20ScalarT240.Terminal53B13Reduced

/-!
Exact correlated fifth-column history of the SAME actual49..52 rows.
Prior actual B13 restrictions and phase51/50 finite theorems are reused.
Private list/guard adapters are credited to B13Fifths. SOURCE ONLY.
-/
namespace W20ScalarT240.Terminal53B13FifthChain
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

/-- The original source52 fifth determines earlier fifths and actual inlets. -/
def FifthChain (rows : List (List Nat)) (b : Nat) : Prop :=
  let y (s : Nat) := (rows.getD (b+s) []).getD 4 0
  let c (s : Nat) := highCarry (b+s) (rows.getD (b+s) []) 5
  (y 52=8 ∧ y 49=5 ∧ c 49=0 ∧ y 50=10 ∧ y 51=4 ∧ c 51=0) ∨
  (y 52=17 ∧ y 49=7 ∧ c 49=0 ∧ y 50=14 ∧ y 51=8 ∧ c 51=1) ∨
  (y 52=18 ∧ y 49=7 ∧ c 49=1 ∧ y 50=15 ∧ y 51=9 ∧ c 51=0)

theorem caps_phase52_b13_exact_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 5∈
      [[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]]) :
    FifthChain rows b := by
  let Q (s : Nat) := rows.getD (b+s) []
  let y (s : Nat) := (Q s).getD 4 0
  let c (s : Nat) := highCarry (b+s) (Q s) 5
  have hw5 := caps_width_five width rows hc
  have hlen (s : Nat) (hs : s≤52) : 5≤(Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hl
    omega
  have p5 (s : Nat) (hs : s≤52) :
      (Q s).take 5=(Q s).take 4++[y s] :=
    take_succ_getD (Q s) 4 (by have := hlen s hs; omega)
  change (Q 52).take 5∈
    [[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]] at h52
  have h52fields : (Q 52).take 4=[13,17,2,13] ∧
      (y 52=8 ∨ y 52=17 ∨ y 52=18) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h52
    rcases h52 with hp | hp | hp
    · have ht := congrArg (fun A : List Nat => A.take 4) hp
      have hg := congrArg (fun A : List Nat => A.getD 4 0) hp
      have hy : y 52=8 := by
        change ((Q 52).take 5).getD 4 0=8 at hg
        simpa only [getD_take_lt (Q 52) 5 4 (by decide)] using hg
      refine ⟨by simpa only [List.take_take] using ht,?_⟩
      omega
    · have ht := congrArg (fun A : List Nat => A.take 4) hp
      have hg := congrArg (fun A : List Nat => A.getD 4 0) hp
      have hy : y 52=17 := by
        change ((Q 52).take 5).getD 4 0=17 at hg
        simpa only [getD_take_lt (Q 52) 5 4 (by decide)] using hg
      refine ⟨by simpa only [List.take_take] using ht,?_⟩
      omega
    · have ht := congrArg (fun A : List Nat => A.take 4) hp
      have hg := congrArg (fun A : List Nat => A.getD 4 0) hp
      have hy : y 52=18 := by
        change ((Q 52).take 5).getD 4 0=18 at hg
        simpa only [getD_take_lt (Q 52) 5 4 (by decide)] using hg
      refine ⟨by simpa only [List.take_take] using ht,?_⟩
      omega
  obtain ⟨h49four,hy49,_⟩ :=
    Terminal53B13Reduced.caps_phase52_b13_reduced width rows hc b hb h52
  change (Q 49).take 4=[10,8,6,6] at h49four
  change y 49=5 ∨ y 49=7 at hy49
  obtain ⟨h51four,_,hbranches⟩ :=
    Terminal53B13Back.caps_phase52_b13_history width rows hc b hb h52fields.1
  change (Q 51).take 4=[6,8,11,6] at h51four
  have h50four : (Q 50).take 4=[0,17,12,12] := by
    rcases hbranches with ⟨_,hbad,_⟩ | ⟨hgood,_,_⟩
    · change (Q 49).take 4=[10,8,6,1] at hbad
      exact False.elim
        ((by decide : [10,8,6,6]≠[10,8,6,1]) (h49four.symm.trans hbad))
    · exact hgood
  have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
    5 (by decide) hw5
  change partialEdgeB 49 ((Q 49).take 5) ((Q 50).take 5) (c 49)=true at e49
  rw [p5 49 (by decide),h49four,p5 50 (by decide),h50four] at e49
  change partialEdgeB 49 [10,8,6,6,y 49] [0,17,12,12,y 50] (c 49)=true at e49
  have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
    5 (by decide) hw5
  change partialEdgeB 50 ((Q 50).take 5) ((Q 51).take 5) (c 50)=true at e50
  rw [p5 50 (by decide),h50four,p5 51 (by decide),h51four] at e50
  change partialEdgeB 50 [0,17,12,12,y 50] [6,8,11,6,y 51] (c 50)=true at e50
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    5 (by decide) hw5
  change partialEdgeB 51 ((Q 51).take 5) ((Q 52).take 5) (c 51)=true at e51
  rw [p5 51 (by decide),h51four,p5 52 (by decide),h52fields.1] at e51
  change partialEdgeB 51 [6,8,11,6,y 51] [13,17,2,13,y 52] (c 51)=true at e51
  have g49 := partial_bounds 49 _ _ _ e49
  have g50 := partial_bounds 50 _ _ _ e50
  have g51 := partial_bounds 51 _ _ _ e51
  exact fifth_chain_exact (y 49) (y 50) (y 51) (y 52) (c 49) (c 50) (c 51)
    hy49 (g50.1 _ (by simp)) (g51.1 _ (by simp)) h52fields.2
    g49.2 g50.2 g51.2 e49 e50 e51

/-- The phase53 lower bound remains explicit in the exact-history consumer. -/
theorem caps_phase53_six_lower_exact_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : 12≤(rows.getD (b+53) []).getD 3 0) :
    FifthChain rows b := by
  exact caps_phase52_b13_exact_fifths width rows hc b hb
    (Terminal53C13Boundary.caps_phase53_six_lower_B_predecessors
      width rows hc b hb h6 h12)

#print axioms caps_phase52_b13_exact_fifths
#print axioms caps_phase53_six_lower_exact_fifths
end W20ScalarT240.Terminal53B13FifthChain
