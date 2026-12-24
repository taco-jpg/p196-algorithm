import P196.W20ScalarT240.Terminal53C13BackFinite
import P196.W20ScalarT240.Terminal53TwelveBack
import P196.W20ScalarT240.Terminal48Back

/-!
Actual shared-row history of source52[13,17,11,13,18].
Stationary50 has H50(5)=0,H51(5)=1; no contradiction or cap witness follows.
List/prefix helpers are credited copies from TwelveBack5fcc902a.
getD_at/high_carry_step are unchanged private copies from accepted
MovingNineTailbb385ba8, itself crediting JointPhysical.
SOURCE ONLY: compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53C13Back
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
open PrefixWindow45.Terminal53
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem five_prefix (Q : List Nat) (hQ : 5 ≤ Q.length) :
    Q.take 5 = Q.take 3 ++ [Q.getD 3 0,Q.getD 4 0] := by
  have h4 := take_succ_getD Q 3 (by omega)
  have h5 := take_succ_getD Q 4 (by omega)
  rw [h5,h4,List.append_assoc] <;> rfl

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)


private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

/-- Exact actual history records the carry orientation at stationary50. -/
theorem caps_phase52_c13_eighteen_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 5=[13,17,11,13,18]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    (Q 51).take 5=[6,8,15,16,8] ∧ c 51 5=1 ∧
    (Q 50).take 5=[0,17,16,18,9] ∧ lowCarry (b+50) (Q 50) 5=1 ∧ c 50 5=0 ∧
    (Q 49).take 5=[10,8,8,9,4] ∧ c 49 5=1 ∧ c 49 4=0 := by
  have hw5 := caps_width_five width rows hc
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hlen (s : Nat) (hs : s≤52) : 5≤(Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hl
    omega
  have p5 (s : Nat) (hs : s≤52) :
      (Q s).take 5=(Q s).take 3++[(Q s).getD 3 0,(Q s).getD 4 0] :=
    five_prefix (Q s) (hlen s hs)
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  change (Q 52).take 5=[13,17,11,13,18] at h52
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    5 (by decide) hw5
  change partialEdgeB 51 ((Q 51).take 5) ((Q 52).take 5) (c 51 5)=true at e51
  rw [p5 51 (by decide),h52] at e51
  have g51 := partial_bounds 51 _ _ _ e51
  obtain ⟨hq51,hx51,hy51,hc51⟩ := phase51_c13_predecessor
    ((Q 51).take 3) [13,17,11,13,18]
    ((Q 51).getD 3 0) ((Q 51).getD 4 0) (c 51 5)
    (profile 51 (by decide) (by decide))
    (g51.1 _ (by simp)) (g51.1 _ (by simp)) g51.2 e51
    (by decide) (by decide) (by decide) (by decide)
  have h51five : (Q 51).take 5=[6,8,15,16,8] := by
    rw [p5 51 (by decide),hq51,hx51,hy51] <;> rfl
  have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
    5 (by decide) hw5
  change partialEdgeB 50 ((Q 50).take 5) ((Q 51).take 5) (c 50 5)=true at e50
  rw [p5 50 (by decide),h51five] at e50
  have g50 := partial_bounds 50 _ _ _ e50
  obtain ⟨hq50,hx50,hy50,hc50,_⟩ :=
    Terminal53TwelveBack.phase50_small_fifth_source
      ((Q 50).take 3) [6,8,15,16,8]
      ((Q 50).getD 3 0) ((Q 50).getD 4 0) (c 50 5)
      (profile 50 (by decide) (by decide))
      (g50.1 _ (by simp)) (g50.1 _ (by simp)) g50.2 e50
      (by decide) (by decide) (by decide)
  have h50five : (Q 50).take 5=[0,17,16,18,9] := by
    rw [p5 50 (by decide),hq50,hx50,hy50] <;> rfl
  have hport : leftLow (b+50) (cut (b+50))=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have hlow : lowCarry (b+50) (Q 50) 5=1 := by
    change (norm ((Q 50).take 5) (leftLow (b+50) (cut (b+50)))).2=1
    rw [hport,h50five]
    rfl
  have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
    5 (by decide) hw5
  change partialEdgeB 49 ((Q 49).take 5) ((Q 50).take 5) (c 49 5)=true at e49
  rw [p5 49 (by decide),h50five] at e49
  have g49 := partial_bounds 49 _ _ _ e49
  obtain ⟨hq49,hx49,hy49,hc49⟩ := phase49_c13_predecessor
    ((Q 49).take 3) [0,17,16,18,9]
    ((Q 49).getD 3 0) ((Q 49).getD 4 0) (c 49 5)
    (profile 49 (by decide) (by decide))
    (g49.1 _ (by simp)) (g49.1 _ (by simp)) g49.2 e49
    (by decide) (by decide) (by decide)
  have h49five : (Q 49).take 5=[10,8,8,9,4] := by
    rw [p5 49 (by decide),hq49,hx49,hy49] <;> rfl
  have hc494 : c 49 4=0 := by
    have hs := high_carry_step (b+49) (Q 49) 4
      (by have := hlen 49 (by decide); omega)
    change c 49 4=((Q 49).getD 4 0+c 49 5)/10 at hs
    rw [hy49,hc49] at hs
    exact hs
  exact ⟨h51five,hc51,h50five,hlow,hc50,h49five,hc49,hc494⟩

/-- All six earlier48 five-prefixes follow from the same actual C13 history. -/
theorem caps_phase48_c13_predecessors
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 5=[13,17,11,13,18]) :
    (rows.getD (b+48) []).take 5 ∈
      [[7,3,14,12,6],[7,3,14,12,15],[7,12,5,3,6],
       [7,12,5,3,15],[7,12,5,12,6],[7,12,5,12,15]] := by
  obtain ⟨_,_,_,_,_,h49five,_,_⟩ :=
    caps_phase52_c13_eighteen_history width rows hc b hb h52
  let Q := rows.getD (b+48) []
  let Z := rows.getD (b+49) []
  let c := highCarry (b+48) Q 5
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+48) (by omega)).source_length
  have p5 : Q.take 5=Q.take 4++[Q.getD 4 0] :=
    take_succ_getD Q 4 (by omega)
  have h49four : Z.take 4=[10,8,8,9] := by
    have hh := congrArg (fun A : List Nat => A.take 4) h49five
    simpa only [List.take_take] using hh
  have e48 := caps_window_partial_edge width rows hc b hb 48 (by decide)
    5 (by decide) hw5
  change partialEdgeB 48 (Q.take 5) (Z.take 4) c=true at e48
  rw [p5,h49four] at e48
  have g48 := partial_bounds 48 _ _ _ e48
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  obtain ⟨hfour,hy⟩ := phase48_c13_predecessor
    (Q.take 4) (Q.getD 4 0) c (profile 48 (by decide) (by decide))
    (g48.1 _ (by simp)) g48.2 e48
  change Q.take 5 ∈
    [[7,3,14,12,6],[7,3,14,12,15],[7,12,5,3,6],
     [7,12,5,3,15],[7,12,5,12,6],[7,12,5,12,15]]
  rcases hfour with hfour | hfour | hfour
  all_goals
    rcases hy with hy | hy
    · rw [p5,hfour,hy]
      decide
    · rw [p5,hfour,hy]
      decide

/-- A locally valid48 partial edge is excluded by the earlier SAME46/47 rows.
The shared47 lower-bound endpoint is reused without a new46 case proof. -/
theorem caps_phase48_third_branch_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+48) []).take 5≠[7,12,5,3,6] := by
  intro h48
  let Q := rows.getD (b+47) []
  let Z := rows.getD (b+48) []
  let c := highCarry (b+47) Q 5
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+47) (by omega)).source_length
  have p5 : Q.take 5=Q.take 4++[Q.getD 4 0] :=
    take_succ_getD Q 4 (by omega)
  have e47 := caps_window_partial_edge width rows hc b hb 47 (by decide)
    5 (by decide) hw5
  change partialEdgeB 47 (Q.take 5) (Z.take 5) c=true at e47
  change Z.take 5=[7,12,5,3,6] at h48
  rw [p5,h48] at e47
  have g47 := partial_bounds 47 _ _ _ e47
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  obtain ⟨hq,hy,_⟩ := phase47_third_branch_predecessor
    (Q.take 4) (Q.getD 4 0) c (profile 47 (by decide) (by decide))
    (g47.1 _ (by simp)) g47.2 e47
  have h47 : Q.take 5=[13,5,12,11,2] := by
    rw [p5,hq,hy] <;> rfl
  have hbad := Terminal48Back.caps_phase47_small_fifth_excluded width rows hc b hb
  apply hbad
  change Q.take 5∈[[13,5,12,10,2],[13,5,12,11,2]]
  rw [h47]
  decide

/-- Refined necessary48 list for the C13 fifth18 branch; five cases remain. -/
theorem caps_phase48_c13_refined_predecessors
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 5=[13,17,11,13,18]) :
    (rows.getD (b+48) []).take 5∈
      [[7,3,14,12,6],[7,3,14,12,15],[7,12,5,3,15],
       [7,12,5,12,6],[7,12,5,12,15]] := by
  have hp := caps_phase48_c13_predecessors width rows hc b hb h52
  have hbad := caps_phase48_third_branch_excluded width rows hc b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp
  · rw [hp]
    decide
  · rw [hp]
    decide
  · exact False.elim (hbad hp)
  · rw [hp]
    decide
  · rw [hp]
    decide
  · rw [hp]
    decide

#print axioms caps_phase52_c13_eighteen_history
#print axioms caps_phase48_c13_predecessors
#print axioms caps_phase48_third_branch_excluded
#print axioms caps_phase48_c13_refined_predecessors
end W20ScalarT240.Terminal53C13Back
