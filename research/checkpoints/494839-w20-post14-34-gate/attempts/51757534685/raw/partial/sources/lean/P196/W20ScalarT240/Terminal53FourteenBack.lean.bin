import P196.W20ScalarT240.Terminal53FourteenBackFinite
import P196.W20ScalarT240.Terminal53SixPredecessor
import P196.W20ScalarT240.MovingNineTail

/-! Same-row backward14 exclusion. Original physical/list adapters credited.
SOURCE ONLY: compilation, replay, and axiom audit pending. -/
namespace W20ScalarT240.Terminal53FourteenBack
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

/-- Actual phase50 prefix [0,17,16,4] is impossible, independently of
any fifth coefficient or later phase53 claim. -/
theorem caps_phase50_sixteen_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h50four : (rows.getD (b+50) []).take 4 = [0,17,16,4]) : False := by
  have hw5 := caps_width_five width rows hc
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hlen (s : Nat) (hs : s≤50) : 5 ≤ (Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hl
    omega
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  change (Q 50).take 4 = [0,17,16,4] at h50four
  have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
    4 (by decide) (by omega)
  change partialEdgeB 49 ((Q 49).take 4) ((Q 50).take 4) (c 49 4)=true at e49
  have p49 := take_succ_getD (Q 49) 3 (by have := hlen 49 (by decide); omega)
  rw [p49,h50four] at e49
  have g49 := partial_bounds 49 _ _ _ e49
  obtain ⟨hq49,hx49,hc49⟩ := phase49_source
    ((Q 49).take 3) [0,17,16,4] ((Q 49).getD 3 0) (c 49 4)
    (profile 49 (by decide) (by decide))
    (g49.1 _ (by simp)) g49.2 e49 (by decide) (by decide)
  have h49four : (Q 49).take 4 = [10,8,8,2] := by
    rw [p49,hq49,hx49] <;> rfl
  have e48 := caps_window_partial_edge width rows hc b hb 48 (by decide)
    5 (by decide) hw5
  change partialEdgeB 48 ((Q 48).take 5) ((Q 49).take 4) (c 48 5)=true at e48
  have p48 := take_succ_getD (Q 48) 4 (by have := hlen 48 (by decide); omega)
  rw [p48,h49four] at e48
  have g48 := partial_bounds 48 _ _ _ e48
  obtain ⟨hq48,hy48,hc48⟩ := phase48_source ((Q 48).take 4)
    ((Q 48).getD 4 0) (c 48 5)
    (profile 48 (by decide) (by decide))
    (g48.1 _ (by simp)) g48.2 e48
  have h48five : (Q 48).take 5=[7,3,14,12,9] ∨
      (Q 48).take 5=[7,12,5,12,9] := by
    rw [p48,hy48]
    rcases hq48 with hq48 | hq48
    · rw [hq48]
      exact Or.inl rfl
    · rw [hq48]
      exact Or.inr rfl
  have hports : leftLow (b+48) (cut (b+48))=0 ∧
      clock (b+48)=1 ∧ advance (b+48)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have hlow : lowCarry (b+48) (Q 48) 5=1 := by
    change (norm ((Q 48).take 5) (leftLow (b+48) (cut (b+48)))).2=1
    rw [hports.1]
    rcases h48five with hp | hp <;> rw [hp] <;> rfl
  have he := caps_edge_at width rows hc (b+48) (by omega)
  have hnext : (b+48+1)%240=b+49 := by omega
  rw [hnext] at he
  change edgeB width (b+48) (Q 48) (Q 49)=true at he
  exact MovingNineTail.moving_nine_tail_impossible
    width (b+48) (b+49) (Q 48) (Q 49) 5 he hports.2.1 hports.2.2
    (by decide) hw5 hy48 hlow hc48 hc49

/-- These three source prefixes are impossible through actual48..52.
The contradiction uses the SAME physical48→49 edge and actual carries. -/
theorem caps_phase52_fourteen_sources_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+52) []).take 5 ∉
      [[13,8,11,4,9],[13,17,2,4,9],[13,17,11,4,9]] := by
  intro hpat
  have hw5 := caps_width_five width rows hc
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hlen (s : Nat) (hs : s≤52) : 5 ≤ (Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length=width at hl
    omega
  have p5 (s : Nat) (hs : s≤52) :
      (Q s).take 5 = (Q s).take 3 ++ [(Q s).getD 3 0,(Q s).getD 4 0] :=
    five_prefix (Q s) (hlen s hs)
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  change (Q 52).take 5 ∈
    [[13,8,11,4,9],[13,17,2,4,9],[13,17,11,4,9]] at hpat
  have h52 :
      (((Q 52).take 5).getD 2 0=11 ∨ ((Q 52).take 5).getD 2 0=2) ∧
      ((Q 52).take 5).getD 3 0=4 ∧ ((Q 52).take 5).getD 4 0=9 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpat
    rcases hpat with hpat | hpat | hpat <;> rw [hpat] <;> decide
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    5 (by decide) hw5
  change partialEdgeB 51 ((Q 51).take 5) ((Q 52).take 5) (c 51 5)=true at e51
  rw [p5 51 (by decide)] at e51
  have g51 := partial_bounds 51 _ _ _ e51
  have h51 := phase51_branches ((Q 51).take 3) ((Q 52).take 5)
    ((Q 51).getD 3 0) ((Q 51).getD 4 0) (c 51 5)
    (profile 51 (by decide) (by decide))
    (g51.1 _ (by simp)) (g51.1 _ (by simp)) g51.2 e51
    h52.1 h52.2.1 h52.2.2
  have hbranch :
      (((Q 51).take 5).getD 2 0=5 ∧ ((Q 51).take 5).getD 3 0=12) ∨
      (((Q 51).take 5).getD 2 0=11 ∧ ((Q 51).take 5).getD 3 0=1) ∨
      (((Q 51).take 5).getD 2 0=15 ∧ ((Q 51).take 5).getD 3 0=11 ∧
        ((Q 51).take 5).getD 4 0=14) := by
    rw [p5 51 (by decide)]
    rcases h51 with ⟨hq,hx⟩ | ⟨hq,hx⟩ | ⟨hq,hx,hy,_⟩
    · rw [hq,hx]
      exact Or.inl ⟨rfl,rfl⟩
    · rw [hq,hx]
      exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · rw [hq,hx,hy]
      exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
    5 (by decide) hw5
  change partialEdgeB 50 ((Q 50).take 5) ((Q 51).take 5) (c 50 5)=true at e50
  rw [p5 50 (by decide)] at e50
  have g50 := partial_bounds 50 _ _ _ e50
  obtain ⟨hq50,hx50,hy50,_⟩ := phase50_source
    ((Q 50).take 3) ((Q 51).take 5)
    ((Q 50).getD 3 0) ((Q 50).getD 4 0) (c 50 5)
    (profile 50 (by decide) (by decide))
    (g50.1 _ (by simp)) (g50.1 _ (by simp)) g50.2 e50 hbranch
  have h50five : (Q 50).take 5 = [0,17,16,4,9] := by
    rw [p5 50 (by decide),hq50,hx50,hy50] <;> rfl
  have h50four : (Q 50).take 4 = [0,17,16,4] := by
    have hh := congrArg (fun A : List Nat => A.take 4) h50five
    simpa only [List.take_take] using hh
  exact caps_phase50_sixteen_four_excluded width rows hc b hb h50four

/-- The whole-word backward obstruction improves the finite upper14 bound.
No pending forward fourth-domain premise is imported. -/
theorem caps_phase53_six_fourth_le_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6) :
    (rows.getD (b+53) []).getD 3 0 ≤ 13 := by
  have hu := Terminal53SixFourth.caps_phase53_six_fourth_le_fourteen
    width rows hc b hb h6
  by_cases h13 : (rows.getD (b+53) []).getD 3 0 ≤ 13
  · exact h13
  have h14 : (rows.getD (b+53) []).getD 3 0=14 := by omega
  have hp := Terminal53SixPredecessor.caps_phase53_six_fourteen_predecessor
    width rows hc b hb h6 h14
  exact False.elim ((caps_phase52_fourteen_sources_excluded width rows hc b hb) hp.1)

#print axioms caps_phase50_sixteen_four_excluded
#print axioms caps_phase52_fourteen_sources_excluded
#print axioms caps_phase53_six_fourth_le_thirteen
end W20ScalarT240.Terminal53FourteenBack
