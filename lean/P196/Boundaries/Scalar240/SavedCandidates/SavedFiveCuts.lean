import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowCaps
import P196.Boundaries.Scalar240.WidthBounds.WidthFive

/-!
Two exclusions suggested by the already saved five-cell graphs.
Only original four-cell domains, the original partial checker, and actual
cap-prefix projections are used. No saved graph is trusted or re-enumerated.
SOURCE-ONLY DRAFT: no compilation, replay, or axiom audit has run.
Finite obligations cover 154 + 76 + 80 + 66 valuations.
-/
namespace W20ScalarT240.PrefixWindow45.SavedFiveCuts
open W20ScalarT240.ExceptionalPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem partial_data (t : Nat) (Q Z : List Nat) (c : Nat)
    (h : partialEdgeB t Q Z c = true) :
    (∀ x ∈ Q, x ≤ 18) ∧ c ≤ 1 ∧ observedNext t Q c = Z := by
  have hh := h
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hout := hh.2
  rcases hh with ⟨⟨⟨⟨⟨⟨_, _⟩, hb⟩, _⟩, hc⟩, _⟩, _⟩
  refine ⟨?_, hc, ?_⟩
  · intro x hx
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hb x hx
  · unfold observedNext
    by_cases ha : advance t = 1
    · simp only [if_pos ha, Bool.and_eq_true, decide_eq_true_eq] at hout ⊢
      exact hout.2
    · simp only [if_neg ha, decide_eq_true_eq] at hout ⊢
      exact hout

/-- The 77 existing phase48 rows, each with two possible inward carries. -/
private def source48Check : Bool :=
  domain48.all fun Q =>
    (List.range 2).all fun c =>
      let Z := observedNext 48 Q c
      decide (partialEdgeB 48 Q Z c = true → Z = [10,3,10] →
        Q = [7,3,0,9] ∨ Q = [7,12,0,9])

private theorem source48_checked : source48Check = true := by decide +kernel

theorem phase48_bad49_source (Q : List Nat) (c : Nat)
    (hQ : Q ∈ domain48)
    (h : partialEdgeB 48 Q [10,3,10] c = true) :
    Q = [7,3,0,9] ∨ Q = [7,12,0,9] := by
  obtain ⟨_, hc, hout⟩ := partial_data 48 Q [10,3,10] c h
  have hall := source48_checked
  unfold source48Check at hall
  have hrow := List.all_eq_true.mp hall Q hQ
  have hbit := List.all_eq_true.mp hrow c (List.mem_range.mpr (by omega))
  have himp : partialEdgeB 48 Q (observedNext 48 Q c) c = true →
      observedNext 48 Q c = [10,3,10] →
      Q = [7,3,0,9] ∨ Q = [7,12,0,9] := of_decide_eq_true hbit
  rw [hout] at himp
  exact himp h rfl

/-- Two fixed prefixes and one actual bounded fifth cell. The original
normalizer links the fourth/fifth carries; no independent substitute is used. -/
private def fourth48Check : Bool :=
  ([[7,3,0,9],[7,12,0,9]] : List (List Nat)).all fun Q =>
    (List.range 19).all fun x =>
      (List.range 2).all fun c =>
        let Z := observedNext 48 (Q ++ [x]) c
        decide (partialEdgeB 48 (Q ++ [x]) Z c = true →
          Z.take 3 = [10,3,10] → Z.getD 3 0 ≤ 9)

private theorem fourth48_checked : fourth48Check = true := by decide +kernel

theorem phase48_bad49_fourth (Q Z : List Nat) (x c4 c5 : Nat)
    (hQ : Q ∈ domain48) (hx : x ≤ 18)
    (h4 : partialEdgeB 48 Q [10,3,10] c4 = true)
    (h5 : partialEdgeB 48 (Q ++ [x]) Z c5 = true)
    (hZ : Z.take 3 = [10,3,10]) : Z.getD 3 0 ≤ 9 := by
  have hsource := phase48_bad49_source Q c4 hQ h4
  have hmem : Q ∈ ([[7,3,0,9],[7,12,0,9]] : List (List Nat)) := by
    rcases hsource with rfl | rfl <;> simp
  obtain ⟨_, hc5, hout⟩ := partial_data 48 (Q ++ [x]) Z c5 h5
  have hall := fourth48_checked
  unfold fourth48Check at hall
  have hrow := List.all_eq_true.mp hall Q hmem
  have hcell := List.all_eq_true.mp hrow x (List.mem_range.mpr (by omega))
  have hbit := List.all_eq_true.mp hcell c5 (List.mem_range.mpr (by omega))
  have himp : partialEdgeB 48 (Q ++ [x])
      (observedNext 48 (Q ++ [x]) c5) c5 = true →
      (observedNext 48 (Q ++ [x]) c5).take 3 = [10,3,10] →
      (observedNext 48 (Q ++ [x]) c5).getD 3 0 ≤ 9 :=
    of_decide_eq_true hbit
  rw [hout] at himp
  exact himp h5 hZ

/-- Ten fourth coefficients and three suffix bits; intermediate rows are shared. -/
private def chain49Check : Bool :=
  (List.range 10).all fun x =>
    (List.range 2).all fun c49 =>
      (List.range 2).all fun c50 =>
        (List.range 2).all fun c51 =>
          let A := [10,3,10,x]
          let B := observedNext 49 A c49
          let C := observedNext 50 B c50
          let D := observedNext 51 C c51
          decide (partialEdgeB 49 A B c49 = true →
            partialEdgeB 50 B C c50 = true →
            partialEdgeB 51 C D c51 = true →
            B.take 3 ∈ domain50 → D.take 3 ∈ domain52 → False)

private theorem chain49_checked : chain49Check = true := by decide +kernel

theorem phase49_bounded_fourth_impossible
    (x : Nat) (B C D : List Nat) (c49 c50 c51 : Nat) (hx : x ≤ 9)
    (h49 : partialEdgeB 49 [10,3,10,x] B c49 = true)
    (h50 : partialEdgeB 50 B C c50 = true)
    (h51 : partialEdgeB 51 C D c51 = true)
    (hB : B.take 3 ∈ domain50) (hD : D.take 3 ∈ domain52) : False := by
  obtain ⟨_, hc49, o49⟩ := partial_data 49 [10,3,10,x] B c49 h49
  obtain ⟨_, hc50, o50⟩ := partial_data 50 B C c50 h50
  obtain ⟨_, hc51, o51⟩ := partial_data 51 C D c51 h51
  have hall := chain49_checked
  unfold chain49Check at hall
  have hxcheck := List.all_eq_true.mp hall x (List.mem_range.mpr (by omega))
  have h49check := List.all_eq_true.mp hxcheck c49 (List.mem_range.mpr (by omega))
  have h50check := List.all_eq_true.mp h49check c50 (List.mem_range.mpr (by omega))
  have h51check := List.all_eq_true.mp h50check c51 (List.mem_range.mpr (by omega))
  let B' := observedNext 49 [10,3,10,x] c49
  let C' := observedNext 50 B' c50
  let D' := observedNext 51 C' c51
  have hB' : B' = B := o49
  have hC' : C' = C := by
    dsimp only [C']
    rw [hB']
    exact o50
  have hD' : D' = D := by
    dsimp only [D']
    rw [hC']
    exact o51
  have himp : partialEdgeB 49 [10,3,10,x] B' c49 = true →
      partialEdgeB 50 B' C' c50 = true →
      partialEdgeB 51 C' D' c51 = true →
      B'.take 3 ∈ domain50 → D'.take 3 ∈ domain52 → False :=
    of_decide_eq_true h51check
  rw [hB', hC', hD'] at himp
  exact himp h49 h50 h51 hB hD

/-- The original 33 phase49 triples and two carries suffice for the inverse step. -/
private def predecessor50Check : Bool :=
  domain49.all fun Q =>
    (List.range 2).all fun c =>
      let Z := observedNext 49 Q c
      decide (partialEdgeB 49 Q Z c = true → Z = [0,8,1] →
        Q = [10,3,10])

private theorem predecessor50_checked : predecessor50Check = true := by decide +kernel

theorem phase50_bad_predecessor (Q : List Nat) (c : Nat)
    (hQ : Q ∈ domain49)
    (h : partialEdgeB 49 Q [0,8,1] c = true) : Q = [10,3,10] := by
  obtain ⟨_, hc, hout⟩ := partial_data 49 Q [0,8,1] c h
  have hall := predecessor50_checked
  unfold predecessor50Check at hall
  have hrow := List.all_eq_true.mp hall Q hQ
  have hbit := List.all_eq_true.mp hrow c (List.mem_range.mpr (by omega))
  have himp : partialEdgeB 49 Q (observedNext 49 Q c) c = true →
      observedNext 49 Q c = [0,8,1] → Q = [10,3,10] :=
    of_decide_eq_true hbit
  rw [hout] at himp
  exact himp h rfl

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

/-- Explicit width5 ensures that index4 is an actual source coefficient.
Every omitted suffix and scalar inlet remains at its own actual row. -/
theorem caps_phase49_bad_excluded (width : Nat) (rows : List (List Nat))
    (hw : 5 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+49) []).take 3 ≠ [10,3,10] := by
  have profile := caps_offset_profile width rows (by omega) hc b hb
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := (norm ((Q s).drop k).reverse (scalarCarry (b+s))).2
  have hlen (s : Nat) (hs : s ≤ 52) : 5 ≤ (Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length = width at hl
    rw [hl]
    exact hw
  intro hbad
  change (Q 49).take 3 = [10,3,10] at hbad
  have e48four := caps_window_partial_edge width rows hc b hb 48 (by decide)
    4 (by decide) (by omega)
  change partialEdgeB 48 ((Q 48).take 4) ((Q 49).take 3) (c 48 4) = true
    at e48four
  rw [hbad] at e48four
  have e48five := caps_window_partial_edge width rows hc b hb 48 (by decide)
    5 (by decide) hw
  change partialEdgeB 48 ((Q 48).take 5) ((Q 49).take 4) (c 48 5) = true
    at e48five
  have p48 : (Q 48).take 5 = (Q 48).take 4 ++ [(Q 48).getD 4 0] :=
    take_succ_getD (Q 48) 4 (by have := hlen 48 (by decide); omega)
  rw [p48] at e48five
  have hx : (Q 48).getD 4 0 ≤ 18 :=
    (partial_data 48 _ _ _ e48five).1 _ (by simp)
  have h49three : ((Q 49).take 4).take 3 = [10,3,10] := by
    simpa only [List.take_take] using hbad
  have hfour := phase48_bad49_fourth ((Q 48).take 4) ((Q 49).take 4)
    ((Q 48).getD 4 0) (c 48 4) (c 48 5)
    profile.phase48 hx e48four e48five h49three
  have p49 : (Q 49).take 4 = [10,3,10,(Q 49).getD 3 0] := by
    rw [take_succ_getD (Q 49) 3 (by have := hlen 49 (by decide); omega), hbad]
    rfl
  rw [p49] at hfour
  change (Q 49).getD 3 0 ≤ 9 at hfour
  have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
    4 (by decide) (by omega)
  have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
    4 (by decide) (by omega)
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    4 (by decide) (by omega)
  change partialEdgeB 49 ((Q 49).take 4) ((Q 50).take 4) (c 49 4) = true at e49
  change partialEdgeB 50 ((Q 50).take 4) ((Q 51).take 4) (c 50 4) = true at e50
  change partialEdgeB 51 ((Q 51).take 4) ((Q 52).take 4) (c 51 4) = true at e51
  rw [p49] at e49
  have d50 : ((Q 50).take 4).take 3 ∈ domain50 := by
    simpa only [List.take_take] using profile.phase50
  have d52 : ((Q 52).take 4).take 3 ∈ domain52 := by
    simpa only [List.take_take] using profile.phase52
  exact phase49_bounded_fourth_impossible ((Q 49).getD 3 0)
    ((Q 50).take 4) ((Q 51).take 4) ((Q 52).take 4)
    (c 49 4) (c 50 4) (c 51 4) hfour e49 e50 e51 d50 d52

theorem caps_phase50_bad_excluded (width : Nat) (rows : List (List Nat))
    (hw : 5 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+50) []).take 3 ≠ [0,8,1] := by
  have profile := caps_offset_profile width rows (by omega) hc b hb
  intro hbad
  have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
    3 (by decide) (by omega)
  change partialEdgeB 49 ((rows.getD (b+49) []).take 3)
    ((rows.getD (b+50) []).take 3)
    (norm ((rows.getD (b+49) []).drop 3).reverse (scalarCarry (b+49))).2 = true
    at e49
  rw [hbad] at e49
  have hprevious := phase50_bad_predecessor _ _ profile.phase49 e49
  exact caps_phase49_bad_excluded width rows hw hc b hb hprevious

/-- Optional wrappers reuse WidthFive; they do not weaken the width5 derivation. -/
theorem caps_phase49_bad_excluded_of_caps (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+49) []).take 3 ≠ [10,3,10] :=
  caps_phase49_bad_excluded width rows (caps_width_five width rows hc) hc b hb

theorem caps_phase50_bad_excluded_of_caps (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+50) []).take 3 ≠ [0,8,1] :=
  caps_phase50_bad_excluded width rows (caps_width_five width rows hc) hc b hb

#print axioms phase48_bad49_source
#print axioms phase48_bad49_fourth
#print axioms phase49_bounded_fourth_impossible
#print axioms phase50_bad_predecessor
#print axioms caps_phase49_bad_excluded
#print axioms caps_phase50_bad_excluded
#print axioms caps_phase49_bad_excluded_of_caps
#print axioms caps_phase50_bad_excluded_of_caps

end W20ScalarT240.PrefixWindow45.SavedFiveCuts

