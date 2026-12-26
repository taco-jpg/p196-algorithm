import P196.W20ScalarT240.Terminal48BackFinite
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.Terminal53Caps
import P196.W20ScalarT240.WidthFive

/-!
Actual46..49 source-prefix cuts feeding the remaining third53=6 histories.
The unchanged original caps and independent offsets0/80/160 are retained.
Private list/cap adapters are copied from reviewed FourteenBack, with no
new-result credit. SOURCE ONLY: compilation/replay/axiom audit pending.
-/
namespace W20ScalarT240.Terminal48Back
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

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

/-- The small-first48 branch contradicts the same actual46→47 carries. -/
theorem caps_phase48_small_first_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+48) []).take 4 ≠ [7,3,5,1] := by
  intro hpat
  have hw5 := caps_width_five width rows hc
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  change (Q 48).take 4=[7,3,5,1] at hpat
  have e47 := caps_window_partial_edge width rows hc b hb 47 (by decide)
    4 (by decide) (by omega)
  change partialEdgeB 47 ((Q 47).take 4) ((Q 48).take 4) (c 47 4)=true at e47
  rw [hpat] at e47
  have g47 := partial_bounds 47 _ _ _ e47
  obtain ⟨hq47,hc47⟩ := phase47_small_first_predecessor
    ((Q 47).take 4) [7,3,5,1] (c 47 4)
    (profile 47 (by decide) (by decide)) g47.2 e47
    (by decide) (by decide) (by decide)
  have e46 := caps_window_partial_edge width rows hc b hb 46 (by decide)
    4 (by decide) (by omega)
  change partialEdgeB 46 ((Q 46).take 4) ((Q 47).take 4) (c 46 4)=true at e46
  rw [hq47] at e46
  have g46 := partial_bounds 46 _ _ _ e46
  obtain ⟨hq46,hc46⟩ := phase46_small_first_predecessor
    ((Q 46).take 4) [13,1,2,10] (c 46 4)
    (profile 46 (by decide) (by decide)) g46.2 e46
    (by decide) (by decide) (by decide)
  have hports : leftLow (b+46) (cut (b+46))=0 ∧
      clock (b+46)=1 ∧ advance (b+46)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have hlow : lowCarry (b+46) (Q 46) 4=0 := by
    change (norm ((Q 46).take 4) (leftLow (b+46) (cut (b+46)))).2=0
    rw [hports.1,hq46]
    rfl
  have hnine : (Q 46).getD 3 0=9 := by
    have hn := congrArg (fun A : List Nat => A.getD 3 0) hq46
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 3<4)] using hn
  have he := caps_edge_at width rows hc (b+46) (by omega)
  have hnext : (b+46+1)%240=b+47 := by omega
  rw [hnext] at he
  change edgeB width (b+46) (Q 46) (Q 47)=true at he
  exact StationaryNineTail.stationary_nine_tail_dual_impossible
    width (b+46) (b+47) (Q 46) (Q 47) 4 he hports.2.1 hports.2.2
    (by decide) (by omega) hnine hlow hc46 hc47

/-- A shared actual47 fifth-cell obstruction for both earlier histories. -/
theorem caps_phase47_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+47) []).take 5 ∉
      [[13,5,12,10,2],[13,5,12,11,2]] := by
  intro hpat
  have hw5 := caps_width_five width rows hc
  let Q (s : Nat) := rows.getD (b+s) []
  let c := highCarry (b+46) (Q 46) 5
  have hl := (caps_head_data width rows hc (b+46) (by omega)).source_length
  change (Q 46).length=width at hl
  have p46 := take_succ_getD (Q 46) 4 (by omega)
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  change (Q 47).take 5 ∈ [[13,5,12,10,2],[13,5,12,11,2]] at hpat
  have hd : ((Q 47).take 5).getD 1 0=5 ∧
      ((Q 47).take 5).getD 2 0=12 ∧
      (((Q 47).take 5).getD 3 0=10 ∨ ((Q 47).take 5).getD 3 0=11) ∧
      ((Q 47).take 5).getD 4 0=2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpat
    rcases hpat with hp | hp <;> rw [hp] <;> decide
  have e46 := caps_window_partial_edge width rows hc b hb 46 (by decide)
    5 (by decide) hw5
  change partialEdgeB 46 ((Q 46).take 5) ((Q 47).take 5) c=true at e46
  rw [p46] at e46
  have g46 := partial_bounds 46 _ _ _ e46
  exact phase46_small_fifth_impossible
    ((Q 46).take 4) ((Q 47).take 5) ((Q 46).getD 4 0) c
    (profile 46 (by decide) (by decide))
    (g46.1 _ (by simp)) g46.2 e46 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2

/-- The other small-first48 branch cannot have fifth5 on actual46..48. -/
theorem caps_phase48_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+48) []).take 5 ≠ [7,12,5,1,5] := by
  intro hpat
  have hw5 := caps_width_five width rows hc
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hlen (s : Nat) (hs : s≤48) : 5 ≤ (Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hl
    omega
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  change (Q 48).take 5=[7,12,5,1,5] at hpat
  have e47 := caps_window_partial_edge width rows hc b hb 47 (by decide)
    5 (by decide) hw5
  change partialEdgeB 47 ((Q 47).take 5) ((Q 48).take 5) (c 47 5)=true at e47
  have p47 := take_succ_getD (Q 47) 4 (by have := hlen 47 (by decide); omega)
  rw [p47,hpat] at e47
  have g47 := partial_bounds 47 _ _ _ e47
  obtain ⟨hq47,hy47,_⟩ := phase47_small_fifth_predecessor
    ((Q 47).take 4) [7,12,5,1,5] ((Q 47).getD 4 0) (c 47 5)
    (profile 47 (by decide) (by decide))
    (g47.1 _ (by simp)) g47.2 e47
    (by decide) (by decide) (by decide) (by decide)
  have h47five : (Q 47).take 5=[13,5,12,10,2] := by
    rw [p47,hq47,hy47] <;> rfl
  apply caps_phase47_small_fifth_excluded width rows hc b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl h47five

/-- All retained actual48 predecessors of actual49 prefix[10,8,6,6].
The additional [7,12,5,10,*] branch is retained explicitly. -/
theorem caps_phase48_predecessors_of_six_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h49 : (rows.getD (b+49) []).take 4=[10,8,6,6]) :
    (rows.getD (b+48) []).take 5 ∈
      [[7,12,5,1,14],[7,3,14,10,5],[7,3,14,10,14],
        [7,12,5,10,5],[7,12,5,10,14]] := by
  have hw5 := caps_width_five width rows hc
  let Q (s : Nat) := rows.getD (b+s) []
  let c := highCarry (b+48) (Q 48) 5
  have hl := (caps_head_data width rows hc (b+48) (by omega)).source_length
  change (Q 48).length=width at hl
  have p48 := take_succ_getD (Q 48) 4 (by omega)
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  change (Q 49).take 4=[10,8,6,6] at h49
  change (Q 48).take 5 ∈
    [[7,12,5,1,14],[7,3,14,10,5],[7,3,14,10,14],
      [7,12,5,10,5],[7,12,5,10,14]]
  have e48 := caps_window_partial_edge width rows hc b hb 48 (by decide)
    5 (by decide) hw5
  change partialEdgeB 48 ((Q 48).take 5) ((Q 49).take 4) c=true at e48
  rw [p48,h49] at e48
  have g48 := partial_bounds 48 _ _ _ e48
  obtain ⟨hqs,hys⟩ := phase48_six_six_predecessor
    ((Q 48).take 4) ((Q 48).getD 4 0) c
    (profile 48 (by decide) (by decide))
    (g48.1 _ (by simp)) g48.2 e48
  rcases hqs with hA | hB | hC | hD
  · exact False.elim ((caps_phase48_small_first_excluded width rows hc b hb) hA)
  · rcases hys with hy | hy
    · have hp : (Q 48).take 5=[7,12,5,1,5] := by
        rw [p48,hB,hy] <;> rfl
      exact False.elim ((caps_phase48_small_fifth_excluded width rows hc b hb) hp)
    · rw [p48,hB,hy] <;> decide
  · rcases hys with hy | hy <;> rw [p48,hC,hy] <;> decide
  · rcases hys with hy | hy <;> rw [p48,hD,hy] <;> decide

#print axioms caps_phase47_small_fifth_excluded
#print axioms caps_phase48_small_first_excluded
#print axioms caps_phase48_small_fifth_excluded
#print axioms caps_phase48_predecessors_of_six_six
end W20ScalarT240.Terminal48Back
