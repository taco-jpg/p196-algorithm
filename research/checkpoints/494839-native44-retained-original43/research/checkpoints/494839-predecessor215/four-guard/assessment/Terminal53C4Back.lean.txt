import P196.W20ScalarT240.Terminal53C4BackFinite
import P196.W20ScalarT240.Terminal53TwelveBack
import P196.W20ScalarT240.Terminal53FourteenBack

/-!
Same-row exclusion of the remaining source52 fourth4 branches.
The extracted caps_phase50_sixteen_four_excluded endpoint in the pending
Terminal53FourteenBack source is reused; its49/48 proof is not duplicated.
List/prefix adapters below are credited private copies from TwelveBack.
All rows, coefficient positions and omitted-suffix carries are original.
SOURCE ONLY: compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53C4Back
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



private theorem getD_take_lt (Q : List Nat) (n i : Nat) (hi : i<n) :
    (Q.take n).getD i 0=Q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi]


/-- Actual49..52 excludes these source52 prefixes without any target53 premise. -/
theorem caps_phase52_c4_fifths_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+52) []).take 5 ∉
      [[13,17,11,4,8],[13,17,11,4,17],[13,17,11,4,18]] := by
  intro hpat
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
  change (Q 52).take 5 ∈
    [[13,17,11,4,8],[13,17,11,4,17],[13,17,11,4,18]] at hpat
  have h52 :
      ((Q 52).take 5).getD 1 0=17 ∧
      ((Q 52).take 5).getD 2 0=11 ∧
      ((Q 52).take 5).getD 3 0=4 ∧
      (((Q 52).take 5).getD 4 0=8 ∨
       ((Q 52).take 5).getD 4 0=17 ∨ ((Q 52).take 5).getD 4 0=18) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpat
    rcases hpat with hp | hp | hp <;> rw [hp] <;> decide
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    5 (by decide) hw5
  change partialEdgeB 51 ((Q 51).take 5) ((Q 52).take 5) (c 51 5)=true at e51
  rw [p5 51 (by decide)] at e51
  have g51 := partial_bounds 51 _ _ _ e51
  obtain ⟨hq51,hx51,hy51⟩ := phase51_c4_predecessor
    ((Q 51).take 3) ((Q 52).take 5)
    ((Q 51).getD 3 0) ((Q 51).getD 4 0) (c 51 5)
    (profile 51 (by decide) (by decide))
    (g51.1 _ (by simp)) (g51.1 _ (by simp)) g51.2 e51
    h52.1 h52.2.1 h52.2.2.1 h52.2.2.2
  have h51 :
      ((Q 51).take 5).getD 2 0=15 ∧
      ((Q 51).take 5).getD 3 0=11 ∧
      (((Q 51).take 5).getD 4 0=13 ∨ ((Q 51).take 5).getD 4 0=18) := by
    rw [p5 51 (by decide),hq51,hx51]
    exact ⟨rfl,rfl,hy51⟩
  have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
    5 (by decide) hw5
  change partialEdgeB 50 ((Q 50).take 5) ((Q 51).take 5) (c 50 5)=true at e50
  rw [p5 50 (by decide)] at e50
  have g50 := partial_bounds 50 _ _ _ e50
  obtain ⟨hq50,hxy50⟩ := phase50_c4_predecessor
    ((Q 50).take 3) ((Q 51).take 5)
    ((Q 50).getD 3 0) ((Q 50).getD 4 0) (c 50 5)
    (profile 50 (by decide) (by decide))
    (g50.1 _ (by simp)) (g50.1 _ (by simp)) g50.2 e50
    h51.1 h51.2.1 h51.2.2
  rcases hxy50 with ⟨hx50,_⟩ | ⟨hx50,hy50⟩
  · have p4 : (Q 50).take 4=(Q 50).take 3++[(Q 50).getD 3 0] :=
      take_succ_getD (Q 50) 3 (by have := hlen 50 (by decide); omega)
    have h50four : (Q 50).take 4=[0,17,16,4] := by
      rw [p4,hq50,hx50] <;> rfl
    exact Terminal53FourteenBack.caps_phase50_sixteen_four_excluded
      width rows hc b hb h50four
  · have h50five : (Q 50).take 5=[0,17,16,13,18] := by
      rw [p5 50 (by decide),hq50,hx50,hy50] <;> rfl
    have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
      5 (by decide) hw5
    change partialEdgeB 49 ((Q 49).take 5) ((Q 50).take 5) (c 49 5)=true at e49
    rw [p5 49 (by decide),h50five] at e49
    have g49 := partial_bounds 49 _ _ _ e49
    exact phase49_thirteen_eighteen_impossible
      ((Q 49).take 3) [0,17,16,13,18]
      ((Q 49).getD 3 0) ((Q 49).getD 4 0) (c 49 5)
      (profile 49 (by decide) (by decide))
      (g49.1 _ (by simp)) (g49.1 _ (by simp)) g49.2 e49
      (by decide) (by decide) (by decide)

/-- With an explicit target lower12, only two source-four branches remain.
The source-fifth9 exception is removed by the existing FourteenBack endpoint. -/
theorem caps_phase53_six_lower_source_two
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : 12≤(rows.getD (b+53) []).getD 3 0) :
    (rows.getD (b+52) []).take 4 ∈
      [[13,17,2,13],[13,17,11,13]] := by
  let Q := rows.getD (b+52) []
  have hfour := Terminal53TwelveBack.caps_phase53_six_predecessor_four_of_twelve
    width rows hc b hb h6 h12
  change Q.take 4 ∈ [[13,17,2,13],[13,17,11,4],[13,17,11,13]] at hfour
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+52) (by omega)).source_length
  have p5 : Q.take 5=Q.take 4++[Q.getD 4 0] :=
    take_succ_getD Q 4 (by omega)
  have hbad := caps_phase52_c4_fifths_excluded width rows hc b hb
  change Q.take 5 ∉ [[13,17,11,4,8],[13,17,11,4,17],[13,17,11,4,18]] at hbad
  have hold := Terminal53FourteenBack.caps_phase52_fourteen_sources_excluded
    width rows hc b hb
  change Q.take 5 ∉ [[13,8,11,4,9],[13,17,2,4,9],[13,17,11,4,9]] at hold
  change Q.take 4 ∈ [[13,17,2,13],[13,17,11,13]]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hfour
  rcases hfour with hp | hp | hp
  · rw [hp]
    decide
  · obtain ⟨_,hxy⟩ :=
      Terminal53SixPredecessor.caps_phase53_six_predecessor_of_twelve
        width rows hc b hb h6 h12
    have hx4 : Q.getD 3 0=4 := by
      have he := congrArg (fun A : List Nat => A.getD 3 0) hp
      change (Q.take 4).getD 3 0=4 at he
      simpa only [getD_take_lt Q 4 3 (by decide)] using he
    have hy : Q.getD 4 0=8 ∨ Q.getD 4 0=9 ∨
        Q.getD 4 0=17 ∨ Q.getD 4 0=18 := by
      rcases hxy with ⟨_,hy⟩ | ⟨hx13,_⟩
      · exact hy
      · change Q.getD 3 0=13 at hx13
        exact False.elim ((by decide : (4 : Nat)≠13) (hx4.symm.trans hx13))
    rcases hy with hy | hy | hy | hy
    · exact False.elim (hbad (by rw [p5,hp,hy]; decide))
    · exact False.elim (hold (by rw [p5,hp,hy]; decide))
    · exact False.elim (hbad (by rw [p5,hp,hy]; decide))
    · exact False.elim (hbad (by rw [p5,hp,hy]; decide))
  · rw [hp]
    decide

/-- Exact target6/12 can only come from the remaining B13 source branch.
This is a necessary predecessor restriction, not a realization claim. -/
theorem caps_phase53_six_twelve_B_predecessors
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : (rows.getD (b+53) []).getD 3 0=12) :
    (rows.getD (b+52) []).take 5 ∈
      [[13,17,2,13,8],[13,17,2,13,17]] := by
  have hp := Terminal53TwelveBack.caps_phase53_six_twelve_predecessors
    width rows hc b hb h6 h12
  have hbad := caps_phase52_c4_fifths_excluded width rows hc b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp
  · rw [hp]
    decide
  · rw [hp]
    decide
  · exact False.elim (hbad (by rw [hp]; decide))
  · exact False.elim (hbad (by rw [hp]; decide))

#print axioms caps_phase52_c4_fifths_excluded
#print axioms caps_phase53_six_lower_source_two
#print axioms caps_phase53_six_twelve_B_predecessors
end W20ScalarT240.Terminal53C4Back
