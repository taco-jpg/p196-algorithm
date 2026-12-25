import P196.W20ScalarT240.Terminal53TwelveBackFinite
import P196.W20ScalarT240.Terminal53SixPredecessor
import P196.W20ScalarT240.StationaryNineTail

/-!
Original-cap source restrictions for target53 third6/fourth12 or13.
The physical/list adapters are copied with attribution to the source-reviewed
Terminal53FourteenBack (a231947c); they are not claimed as new results.
StationaryNineTail is an explicitly pending source dependency (0364ed03).
No pending forward fourth-domain theorem or lower bound is imported.
SOURCE ONLY: canonical compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53TwelveBack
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


private theorem getD_take_lt (Q : List Nat) (n i : Nat) (hi : i<n) :
    (Q.take n).getD i 0=Q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi]

/-- Shared original50→51→52 excludes these three four-prefixes.
There is no target53 hypothesis or independent carry choice. -/
theorem caps_phase52_bad_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+52) []).take 4 ∉
      [[13,8,11,4],[13,8,11,13],[13,17,2,4]] := by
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
  change (Q 52).take 4 ∈
    [[13,8,11,4],[13,8,11,13],[13,17,2,4]] at hpat
  have hlook (i : Nat) (hi : i<4) :
      ((Q 52).take 5).getD i 0=((Q 52).take 4).getD i 0 := by
    simp only [getD_take_lt (Q 52) 5 i (by omega),
      getD_take_lt (Q 52) 4 i hi]
  have h52 :
      (((Q 52).take 5).getD 1 0=8 ∧
        ((Q 52).take 5).getD 2 0=11 ∧
        (((Q 52).take 5).getD 3 0=4 ∨ ((Q 52).take 5).getD 3 0=13)) ∨
      (((Q 52).take 5).getD 1 0=17 ∧
        ((Q 52).take 5).getD 2 0=2 ∧ ((Q 52).take 5).getD 3 0=4) := by
    simp only [hlook 1 (by decide),hlook 2 (by decide),hlook 3 (by decide)]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpat
    rcases hpat with hp | hp | hp <;> rw [hp] <;> decide
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    5 (by decide) hw5
  change partialEdgeB 51 ((Q 51).take 5) ((Q 52).take 5) (c 51 5)=true at e51
  rw [p5 51 (by decide)] at e51
  have g51 := partial_bounds 51 _ _ _ e51
  have h51 := phase51_bad_four_predecessor
    ((Q 51).take 3) ((Q 52).take 5)
    ((Q 51).getD 3 0) ((Q 51).getD 4 0) (c 51 5)
    (profile 51 (by decide) (by decide))
    (g51.1 _ (by simp)) (g51.1 _ (by simp)) g51.2 e51 h52
  have hbranch :
      (((Q 51).take 5).getD 2 0=5 ∧
        (((Q 51).take 5).getD 3 0=12 ∨ ((Q 51).take 5).getD 3 0=16)) ∨
      (((Q 51).take 5).getD 2 0=11 ∧ ((Q 51).take 5).getD 3 0=1) := by
    rw [p5 51 (by decide)]
    rcases h51 with ⟨hq,hx⟩ | ⟨hq,hx⟩
    · rw [hq]
      exact Or.inl ⟨rfl,hx⟩
    · rw [hq]
      exact Or.inr ⟨rfl,hx⟩
  have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
    5 (by decide) hw5
  change partialEdgeB 50 ((Q 50).take 5) ((Q 51).take 5) (c 50 5)=true at e50
  rw [p5 50 (by decide)] at e50
  have g50 := partial_bounds 50 _ _ _ e50
  exact phase50_bad_four_impossible
    ((Q 50).take 3) ((Q 51).take 5)
    ((Q 50).getD 3 0) ((Q 50).getD 4 0) (c 50 5)
    (profile 50 (by decide) (by decide))
    (g50.1 _ (by simp)) (g50.1 _ (by simp)) g50.2 e50 hbranch

/-- These two five-prefixes force the nonadvancing zero-high-carry
nine-tail obstruction on the SAME original50→51 edge. -/
theorem caps_phase52_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+52) []).take 5 ∉
      [[13,17,11,13,8],[13,17,11,13,17]] := by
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
  change (Q 52).take 5 ∈ [[13,17,11,13,8],[13,17,11,13,17]] at hpat
  have h52 :
      ((Q 52).take 5).getD 1 0=17 ∧
      ((Q 52).take 5).getD 2 0=11 ∧
      ((Q 52).take 5).getD 3 0=13 ∧
      (((Q 52).take 5).getD 4 0=8 ∨ ((Q 52).take 5).getD 4 0=17) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpat
    rcases hpat with hp | hp <;> rw [hp] <;> decide
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    5 (by decide) hw5
  change partialEdgeB 51 ((Q 51).take 5) ((Q 52).take 5) (c 51 5)=true at e51
  rw [p5 51 (by decide)] at e51
  have g51 := partial_bounds 51 _ _ _ e51
  obtain ⟨hq51,hx51,hlast51⟩ := phase51_small_fifth_predecessor
    ((Q 51).take 3) ((Q 52).take 5)
    ((Q 51).getD 3 0) ((Q 51).getD 4 0) (c 51 5)
    (profile 51 (by decide) (by decide))
    (g51.1 _ (by simp)) (g51.1 _ (by simp)) g51.2 e51
    h52.1 h52.2.1 h52.2.2.1 h52.2.2.2
  have h51 :
      ((Q 51).take 5).getD 2 0=15 ∧
      ((Q 51).take 5).getD 3 0=16 ∧ ((Q 51).take 5).getD 4 0≤8 := by
    rw [p5 51 (by decide),hq51,hx51]
    refine ⟨rfl,rfl,?_⟩
    change (Q 51).getD 4 0≤8
    omega
  have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
    5 (by decide) hw5
  change partialEdgeB 50 ((Q 50).take 5) ((Q 51).take 5) (c 50 5)=true at e50
  rw [p5 50 (by decide)] at e50
  have g50 := partial_bounds 50 _ _ _ e50
  obtain ⟨hq50,hx50,hy50,hc50,htarget8⟩ := phase50_small_fifth_source
    ((Q 50).take 3) ((Q 51).take 5)
    ((Q 50).getD 3 0) ((Q 50).getD 4 0) (c 50 5)
    (profile 50 (by decide) (by decide))
    (g50.1 _ (by simp)) (g50.1 _ (by simp)) g50.2 e50
    h51.1 h51.2.1 h51.2.2
  have hc51 : c 51 5=0 := by
    have hy51 : (Q 51).getD 4 0=8 := by
      simpa only [getD_take_lt (Q 51) 5 4 (by decide)] using htarget8
    omega
  have h50five : (Q 50).take 5=[0,17,16,18,9] := by
    rw [p5 50 (by decide),hq50,hx50,hy50] <;> rfl
  have hports : leftLow (b+50) (cut (b+50))=1 ∧
      clock (b+50)=1 ∧ advance (b+50)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have hlow : lowCarry (b+50) (Q 50) 5=1 := by
    change (norm ((Q 50).take 5) (leftLow (b+50) (cut (b+50)))).2=1
    rw [hports.1,h50five]
    rfl
  have he := caps_edge_at width rows hc (b+50) (by omega)
  have hnext : (b+50+1)%240=b+51 := by omega
  rw [hnext] at he
  change edgeB width (b+50) (Q 50) (Q 51)=true at he
  exact StationaryNineTail.stationary_nine_tail_impossible
    width (b+50) (b+51) (Q 50) (Q 51) 5 he hports.2.1 hports.2.2
    (by decide) hw5 hy50 hlow hc50 hc51

/-- Under an explicit target lower bound12, shared history leaves only
three actual source four-prefixes. The lower bound is not inferred here. -/
theorem caps_phase53_six_predecessor_four_of_twelve
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : 12≤(rows.getD (b+53) []).getD 3 0) :
    (rows.getD (b+52) []).take 4 ∈
      [[13,17,2,13],[13,17,11,4],[13,17,11,13]] := by
  let Q := rows.getD (b+52) []
  obtain ⟨hshape,hxy⟩ :=
    Terminal53SixPredecessor.caps_phase53_six_predecessor_of_twelve
      width rows hc b hb h6 h12
  change (Q.take 3=[13,8,11] ∨ Q.take 3=[13,17,2] ∨
    Q.take 3=[13,17,11]) at hshape
  have hx : Q.getD 3 0=4 ∨ Q.getD 3 0=13 := by
    rcases hxy with ⟨hx,_⟩ | ⟨hx,_⟩
    · exact Or.inl hx
    · exact Or.inr hx
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+52) (by omega)).source_length
  have p4 : Q.take 4=Q.take 3++[Q.getD 3 0] :=
    take_succ_getD Q 3 (by omega)
  have hbad := caps_phase52_bad_four_excluded width rows hc b hb
  change Q.take 4 ∉ [[13,8,11,4],[13,8,11,13],[13,17,2,4]] at hbad
  change Q.take 4 ∈ [[13,17,2,13],[13,17,11,4],[13,17,11,13]]
  rcases hshape with hq | hq | hq
  · rcases hx with hx | hx
    · exact False.elim (hbad (by rw [p4,hq,hx]; decide))
    · exact False.elim (hbad (by rw [p4,hq,hx]; decide))
  · rcases hx with hx | hx
    · exact False.elim (hbad (by rw [p4,hq,hx]; decide))
    · rw [p4,hq,hx]
      decide
  · rcases hx with hx | hx
    · rw [p4,hq,hx]
      decide
    · rw [p4,hq,hx]
      decide

/-- Exact target53 third6/fourth12 leaves these four actual five-prefixes.
No claim that any listed branch has a full-cap realization is made. -/
theorem caps_phase53_six_twelve_predecessors
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : (rows.getD (b+53) []).getD 3 0=12) :
    (rows.getD (b+52) []).take 5 ∈
      [[13,17,2,13,8],[13,17,2,13,17],
       [13,17,11,4,8],[13,17,11,4,17]] := by
  let Q := rows.getD (b+52) []
  let Z := rows.getD (b+53) []
  let c := highCarry (b+52) Q 5
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+52) (by omega)).source_length
  have p5 : Q.take 5=Q.take 4++[Q.getD 4 0] :=
    take_succ_getD Q 4 (by omega)
  have p5' : Q.take 5=Q.take 3++[Q.getD 3 0,Q.getD 4 0] :=
    five_prefix Q (by omega)
  have e52 := caps_window_partial_edge width rows hc b hb 52 (by decide)
    5 (by decide) hw5
  have ha : advance 52=1 := by decide
  rw [ha] at e52
  change partialEdgeB 52 (Q.take 5) (Z.take 4) c=true at e52
  rw [p5'] at e52
  have g52 := partial_bounds 52 _ _ _ e52
  have profile := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc b hb
  have hq := profile 52 (by decide) (by decide)
  change Q.take 3 ∈ terminalDomain 52 at hq
  have h6' : (Z.take 4).getD 2 0=6 := by
    simpa only [getD_take_lt Z 4 2 (by decide)] using h6
  have h12' : (Z.take 4).getD 3 0=12 := by
    simpa only [getD_take_lt Z 4 3 (by decide)] using h12
  have hy := fifth_of_twelve (Q.take 3) (Z.take 4)
    (Q.getD 3 0) (Q.getD 4 0) c hq
    (g52.1 _ (by simp)) (g52.1 _ (by simp)) g52.2 e52 h6' h12'
  have hfour := caps_phase53_six_predecessor_four_of_twelve
    width rows hc b hb h6 (by omega)
  change Q.take 4 ∈ [[13,17,2,13],[13,17,11,4],[13,17,11,13]] at hfour
  have hbad := caps_phase52_small_fifth_excluded width rows hc b hb
  change Q.take 5 ∉ [[13,17,11,13,8],[13,17,11,13,17]] at hbad
  change Q.take 5 ∈ [[13,17,2,13,8],[13,17,2,13,17],
    [13,17,11,4,8],[13,17,11,4,17]]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hfour
  rcases hfour with hfour | hfour | hfour
  · rcases hy with hy | hy
    · rw [p5,hfour,hy]
      decide
    · rw [p5,hfour,hy]
      decide
  · rcases hy with hy | hy
    · rw [p5,hfour,hy]
      decide
    · rw [p5,hfour,hy]
      decide
  · rcases hy with hy | hy
    · exact False.elim (hbad (by rw [p5,hfour,hy]; decide))
    · exact False.elim (hbad (by rw [p5,hfour,hy]; decide))

#print axioms caps_phase52_bad_four_excluded
#print axioms caps_phase52_small_fifth_excluded
#print axioms caps_phase53_six_predecessor_four_of_twelve
#print axioms caps_phase53_six_twelve_predecessors
end W20ScalarT240.Terminal53TwelveBack
