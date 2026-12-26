import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowForward
import P196.Boundaries.Scalar240.WidthBounds.WidthFive

/-!
Three phase52 exclusions suggested by saved five-cell projections.
Only existing four-cell/forward domains, original partialEdgeB, and actual
prefix projections are used. No saved five-cell graph is trusted or rerun.
SOURCE-ONLY DRAFT: no compilation, replay, or axiom audit has run.
Finite obligations: 154 + 104 + 104 + 88 + 96 = 546 valuations.
-/
namespace W20ScalarT240.PrefixWindow45.SavedFiveThreeCuts
open W20ScalarT240.ExceptionalPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem partial_data (t : Nat) (Q Z : List Nat) (c : Nat)
    (h : partialEdgeB t Q Z c = true) :
    c ≤ 1 ∧ observedNext t Q c = Z := by
  have hh := h
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  refine ⟨hh.1.1.2, ?_⟩
  have hout := hh.2
  unfold observedNext
  by_cases ha : advance t = 1
  · simp only [if_pos ha, Bool.and_eq_true, decide_eq_true_eq] at hout ⊢
    exact hout.2
  · simp only [if_neg ha, decide_eq_true_eq] at hout ⊢
    exact hout

/-- Existing 77 source rows times two carries; the same retained high
digit supplies the fourth output after adding the actual fifth low digit. -/
private def high48Check : Bool :=
  domain48.all fun Q =>
    (List.range 2).all fun c =>
      let Z := observedNext 48 Q c
      decide (partialEdgeB 48 Q Z c = true →
        (Z = [10,6,5] → (Q.getD 3 0 + c) % 10 ≤ 3) ∧
        (Z = [10,8,5] → (Q.getD 3 0 + c) % 10 ≤ 1) ∧
        (Z = [10,8,6] → (Q.getD 3 0 + c) % 10 ≤ 2))

private theorem high48_checked : high48Check = true := by decide +kernel

theorem phase48_retained_high_bounds (Q Z : List Nat) (c : Nat)
    (hQ : Q ∈ domain48) (h : partialEdgeB 48 Q Z c = true) :
    (Z = [10,6,5] → (Q.getD 3 0 + c) % 10 ≤ 3) ∧
    (Z = [10,8,5] → (Q.getD 3 0 + c) % 10 ≤ 1) ∧
    (Z = [10,8,6] → (Q.getD 3 0 + c) % 10 ≤ 2) := by
  obtain ⟨hc, hout⟩ := partial_data 48 Q Z c h
  have hall := high48_checked
  unfold high48Check at hall
  have hrow := List.all_eq_true.mp hall Q hQ
  have hbit := List.all_eq_true.mp hrow c (List.mem_range.mpr (by omega))
  have himp : partialEdgeB 48 Q (observedNext 48 Q c) c = true →
      (observedNext 48 Q c = [10,6,5] → (Q.getD 3 0 + c) % 10 ≤ 3) ∧
      (observedNext 48 Q c = [10,8,5] → (Q.getD 3 0 + c) % 10 ≤ 1) ∧
      (observedNext 48 Q c = [10,8,6] → (Q.getD 3 0 + c) % 10 ≤ 2) :=
    of_decide_eq_true hbit
  rw [hout] at himp
  exact himp h

/-- Thin reuse of the established normalization concatenation theorem.
The neighboring suffix carries belong to the same actual source list. -/
private theorem suffix_step (Q : List Nat) (k inlet : Nat) (hk : k < Q.length) :
    (norm (Q.drop k).reverse inlet).2 =
      (Q.getD k 0 + (norm (Q.drop (k+1)).reverse inlet).2) / 10 := by
  have hg : Q.getD k 0 = Q[k]'hk := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hk]
  rw [List.drop_eq_getElem_cons hk, List.reverse_cons, norm_append_eq]
  simp only [norm, hg]

/-- Exact raw position4, moved to destination position3. The source has an
actual fifth coefficient x; no terminal default or extra zero is inserted. -/
private theorem moving48_fourth (a b d e x c : Nat) :
    (observedNext 48 [a,b,d,e,x] c).getD 3 0 =
      (x + (e + (d + (b + a / 10) / 10) / 10) / 10) % 10 +
        (e + (x+c) / 10) % 10 := by
  rfl

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem four_prefix (Q : List Nat) (hQ : 4 ≤ Q.length) :
    Q.take 4 = [Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega), take_succ_getD Q 2 (by omega),
    take_succ_getD Q 1 (by omega), take_succ_getD Q 0 (by omega)]
  rfl

/-- Actual moving48 supplies the three required phase49 fourth-cell bounds.
Width5 remains explicit, including the case of an empty omitted suffix. -/
theorem caps_phase49_fourth_bounds (width : Nat) (rows : List (List Nat))
    (hw : 5 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    ((rows.getD (b+49) []).take 3 = [10,6,5] →
      (rows.getD (b+49) []).getD 3 0 ≤ 12) ∧
    ((rows.getD (b+49) []).take 3 = [10,8,5] →
      (rows.getD (b+49) []).getD 3 0 ≤ 10) ∧
    ((rows.getD (b+49) []).take 3 = [10,8,6] →
      (rows.getD (b+49) []).getD 3 0 ≤ 11) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := (norm ((Q s).drop k).reverse (scalarCarry (b+s))).2
  have hlen (s : Nat) (hs : s ≤ 52) : 5 ≤ (Q s).length := by
    have hl := (caps_head_data width rows hc (b+s) (by omega)).source_length
    change (Q s).length = width at hl
    rw [hl]
    exact hw
  have profile := caps_offset_profile width rows (by omega) hc b hb
  have e4 := caps_window_partial_edge width rows hc b hb 48 (by decide)
    4 (by decide) (by omega)
  have e5 := caps_window_partial_edge width rows hc b hb 48 (by decide)
    5 (by decide) hw
  change partialEdgeB 48 ((Q 48).take 4) ((Q 49).take 3) (c 48 4) = true at e4
  change partialEdgeB 48 ((Q 48).take 5) ((Q 49).take 4) (c 48 5) = true at e5
  have p48 : (Q 48).take 4 = [a 48 0,a 48 1,a 48 2,a 48 3] :=
    four_prefix (Q 48) (by have := hlen 48 (by decide); omega)
  have p48five : (Q 48).take 5 = [a 48 0,a 48 1,a 48 2,a 48 3,a 48 4] := by
    rw [take_succ_getD (Q 48) 4 (by have := hlen 48 (by decide); omega), p48]
    rfl
  have p49 : (Q 49).take 4 = [a 49 0,a 49 1,a 49 2,a 49 3] :=
    four_prefix (Q 49) (by have := hlen 49 (by decide); omega)
  have hh := phase48_retained_high_bounds ((Q 48).take 4) ((Q 49).take 3)
    (c 48 4) profile.phase48 e4
  rw [p48] at hh
  change ((Q 49).take 3 = [10,6,5] → (a 48 3 + c 48 4) % 10 ≤ 3) ∧
    ((Q 49).take 3 = [10,8,5] → (a 48 3 + c 48 4) % 10 ≤ 1) ∧
    ((Q 49).take 3 = [10,8,6] → (a 48 3 + c 48 4) % 10 ≤ 2) at hh
  have hcarry : c 48 4 = (a 48 4 + c 48 5) / 10 :=
    suffix_step (Q 48) 4 (scalarCarry (b+48))
      (by have := hlen 48 (by decide); omega)
  have hout := (partial_data 48 _ _ _ e5).2
  rw [p48five] at hout
  have hfour := congrArg (fun Z : List Nat => Z.getD 3 0) hout
  change (observedNext 48 [a 48 0,a 48 1,a 48 2,a 48 3,a 48 4]
    (c 48 5)).getD 3 0 = ((Q 49).take 4).getD 3 0 at hfour
  rw [moving48_fourth, p49] at hfour
  change (a 48 4 + (a 48 3 + (a 48 2 + (a 48 1 + a 48 0 / 10) / 10) / 10) / 10) % 10 +
    (a 48 3 + (a 48 4 + c 48 5) / 10) % 10 = a 49 3 at hfour
  rw [← hcarry] at hfour
  have hlo :
      (a 48 4 + (a 48 3 + (a 48 2 + (a 48 1 + a 48 0 / 10) / 10) / 10) / 10) % 10 < 10 :=
    Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hhigh := hh.1 h
    change a 49 3 ≤ 12
    omega
  · intro h
    have hhigh := hh.2.1 h
    change a 49 3 ≤ 10
    omega
  · intro h
    have hhigh := hh.2.2 h
    change a 49 3 ≤ 11
    omega

/-- Thirteen saved forward triples and three binary carries suffice to
select the origin of each proposed bad phase52 triple. -/
private def predecessor52Check : Bool :=
  forward49.all fun A =>
    (List.range 2).all fun c49 =>
      (List.range 2).all fun c50 =>
        (List.range 2).all fun c51 =>
          let B := observedNext 49 A c49
          let C := observedNext 50 B c50
          let D := observedNext 51 C c51
          decide (partialEdgeB 49 A B c49 = true →
            partialEdgeB 50 B C c50 = true →
            partialEdgeB 51 C D c51 = true →
            B ∈ forward50 → C ∈ forward51 →
            (D = [13,8,13] → A = [10,6,5]) ∧
            (D = [13,17,1] → A = [10,8,5]) ∧
            (D = [13,17,5] → A = [10,8,6]))

private theorem predecessor52_checked : predecessor52Check = true := by decide +kernel

theorem phase52_predecessor_triples (A B C D : List Nat) (c49 c50 c51 : Nat)
    (hA : A ∈ forward49) (hB : B ∈ forward50) (hC : C ∈ forward51)
    (h49 : partialEdgeB 49 A B c49 = true)
    (h50 : partialEdgeB 50 B C c50 = true)
    (h51 : partialEdgeB 51 C D c51 = true) :
    (D = [13,8,13] → A = [10,6,5]) ∧
    (D = [13,17,1] → A = [10,8,5]) ∧
    (D = [13,17,5] → A = [10,8,6]) := by
  obtain ⟨hc49, o49⟩ := partial_data 49 A B c49 h49
  obtain ⟨hc50, o50⟩ := partial_data 50 B C c50 h50
  obtain ⟨hc51, o51⟩ := partial_data 51 C D c51 h51
  have hall := predecessor52_checked
  unfold predecessor52Check at hall
  have hrow := List.all_eq_true.mp hall A hA
  have ha := List.all_eq_true.mp hrow c49 (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha c50 (List.mem_range.mpr (by omega))
  have hbit := List.all_eq_true.mp hb c51 (List.mem_range.mpr (by omega))
  let B' := observedNext 49 A c49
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
  have himp : partialEdgeB 49 A B' c49 = true →
      partialEdgeB 50 B' C' c50 = true →
      partialEdgeB 51 C' D' c51 = true →
      B' ∈ forward50 → C' ∈ forward51 →
      (D' = [13,8,13] → A = [10,6,5]) ∧
      (D' = [13,17,1] → A = [10,8,5]) ∧
      (D' = [13,17,5] → A = [10,8,6]) := of_decide_eq_true hbit
  rw [hB', hC', hD'] at himp
  exact himp h49 h50 h51 hB hC

private def boundedChainCheck (P : List Nat) (bound : Nat) (bad : List Nat) : Bool :=
  (List.range (bound+1)).all fun x =>
    (List.range 2).all fun c49 =>
      (List.range 2).all fun c50 =>
        (List.range 2).all fun c51 =>
          let A := P ++ [x]
          let B := observedNext 49 A c49
          let C := observedNext 50 B c50
          let D := observedNext 51 C c51
          decide (partialEdgeB 49 A B c49 = true →
            partialEdgeB 50 B C c50 = true →
            partialEdgeB 51 C D c51 = true → D.take 3 = bad → False)

private theorem chain13_checked :
    boundedChainCheck [10,6,5] 12 [13,8,13] = true := by decide +kernel

private theorem chain1_checked :
    boundedChainCheck [10,8,5] 10 [13,17,1] = true := by decide +kernel

private theorem chain5_checked :
    boundedChainCheck [10,8,6] 11 [13,17,5] = true := by decide +kernel

private theorem bounded_chain_impossible
    (P : List Nat) (bound : Nat) (bad : List Nat)
    (checked : boundedChainCheck P bound bad = true)
    (x : Nat) (B C D : List Nat) (c49 c50 c51 : Nat) (hx : x ≤ bound)
    (h49 : partialEdgeB 49 (P ++ [x]) B c49 = true)
    (h50 : partialEdgeB 50 B C c50 = true)
    (h51 : partialEdgeB 51 C D c51 = true)
    (hbad : D.take 3 = bad) : False := by
  obtain ⟨hc49, o49⟩ := partial_data 49 (P ++ [x]) B c49 h49
  obtain ⟨hc50, o50⟩ := partial_data 50 B C c50 h50
  obtain ⟨hc51, o51⟩ := partial_data 51 C D c51 h51
  have hall := checked
  unfold boundedChainCheck at hall
  have hrow := List.all_eq_true.mp hall x (List.mem_range.mpr (by omega))
  have ha := List.all_eq_true.mp hrow c49 (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha c50 (List.mem_range.mpr (by omega))
  have hbit := List.all_eq_true.mp hb c51 (List.mem_range.mpr (by omega))
  let B' := observedNext 49 (P ++ [x]) c49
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
  have himp : partialEdgeB 49 (P ++ [x]) B' c49 = true →
      partialEdgeB 50 B' C' c50 = true →
      partialEdgeB 51 C' D' c51 = true → D'.take 3 = bad → False :=
    of_decide_eq_true hbit
  rw [hB', hC', hD'] at himp
  exact himp h49 h50 h51 hbad

/-- Three actual phase52 exclusions, retaining explicit width5 and all three
independent offsets. The k3 and k4 carries are each extracted from their
own actual suffix; no edge-local replacement of an actual carry is assumed. -/
theorem caps_phase52_three_bad_excluded (width : Nat) (rows : List (List Nat))
    (hw : 5 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+52) []).take 3 ≠ [13,8,13] ∧
    (rows.getD (b+52) []).take 3 ≠ [13,17,1] ∧
    (rows.getD (b+52) []).take 3 ≠ [13,17,5] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := (norm ((Q s).drop k).reverse (scalarCarry (b+s))).2
  have bounds := caps_phase49_fourth_bounds width rows hw hc b hb
  have forward := caps_offset_forward_profile width rows (by omega) hc b hb
  have f49 := forward 49 (by decide) (by decide)
  have f50 := forward 50 (by decide) (by decide)
  have f51 := forward 51 (by decide) (by decide)
  change (Q 49).take 3 ∈ forward49 at f49
  change (Q 50).take 3 ∈ forward50 at f50
  change (Q 51).take 3 ∈ forward51 at f51
  have e49three := caps_window_partial_edge width rows hc b hb 49 (by decide)
    3 (by decide) (by omega)
  have e50three := caps_window_partial_edge width rows hc b hb 50 (by decide)
    3 (by decide) (by omega)
  have e51three := caps_window_partial_edge width rows hc b hb 51 (by decide)
    3 (by decide) (by omega)
  change partialEdgeB 49 ((Q 49).take 3) ((Q 50).take 3) (c 49 3) = true at e49three
  change partialEdgeB 50 ((Q 50).take 3) ((Q 51).take 3) (c 50 3) = true at e50three
  change partialEdgeB 51 ((Q 51).take 3) ((Q 52).take 3) (c 51 3) = true at e51three
  have origins := phase52_predecessor_triples
    ((Q 49).take 3) ((Q 50).take 3) ((Q 51).take 3) ((Q 52).take 3)
    (c 49 3) (c 50 3) (c 51 3) f49 f50 f51 e49three e50three e51three
  have hl := (caps_head_data width rows hc (b+49) (by omega)).source_length
  change (Q 49).length = width at hl
  have p49 : (Q 49).take 4 = (Q 49).take 3 ++ [(Q 49).getD 3 0] :=
    take_succ_getD (Q 49) 3 (by omega)
  have e49 := caps_window_partial_edge width rows hc b hb 49 (by decide)
    4 (by decide) (by omega)
  have e50 := caps_window_partial_edge width rows hc b hb 50 (by decide)
    4 (by decide) (by omega)
  have e51 := caps_window_partial_edge width rows hc b hb 51 (by decide)
    4 (by decide) (by omega)
  change partialEdgeB 49 ((Q 49).take 4) ((Q 50).take 4) (c 49 4) = true at e49
  change partialEdgeB 50 ((Q 50).take 4) ((Q 51).take 4) (c 50 4) = true at e50
  change partialEdgeB 51 ((Q 51).take 4) ((Q 52).take 4) (c 51 4) = true at e51
  have exclude (P : List Nat) (bound : Nat) (bad : List Nat)
      (checked : boundedChainCheck P bound bad = true)
      (origin : (Q 52).take 3 = bad → (Q 49).take 3 = P)
      (hbound : (Q 49).take 3 = P → (Q 49).getD 3 0 ≤ bound) :
      (Q 52).take 3 ≠ bad := by
    intro hbad
    have hp := origin hbad
    have hx := hbound hp
    have he49 : partialEdgeB 49 (P ++ [(Q 49).getD 3 0])
        ((Q 50).take 4) (c 49 4) = true := by
      simpa only [p49, hp] using e49
    have htarget : ((Q 52).take 4).take 3 = bad := by
      simpa only [List.take_take] using hbad
    exact bounded_chain_impossible P bound bad checked ((Q 49).getD 3 0)
      ((Q 50).take 4) ((Q 51).take 4) ((Q 52).take 4)
      (c 49 4) (c 50 4) (c 51 4) hx he49 e50 e51 htarget
  exact ⟨exclude [10,6,5] 12 [13,8,13] chain13_checked origins.1 bounds.1,
    exclude [10,8,5] 10 [13,17,1] chain1_checked origins.2.1 bounds.2.1,
    exclude [10,8,6] 11 [13,17,5] chain5_checked origins.2.2 bounds.2.2⟩

theorem caps_phase52_three_bad_excluded_of_caps
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+52) []).take 3 ≠ [13,8,13] ∧
    (rows.getD (b+52) []).take 3 ≠ [13,17,1] ∧
    (rows.getD (b+52) []).take 3 ≠ [13,17,5] :=
  caps_phase52_three_bad_excluded width rows (caps_width_five width rows hc) hc b hb

#print axioms phase48_retained_high_bounds
#print axioms caps_phase49_fourth_bounds
#print axioms phase52_predecessor_triples
#print axioms caps_phase52_three_bad_excluded
#print axioms caps_phase52_three_bad_excluded_of_caps

end W20ScalarT240.PrefixWindow45.SavedFiveThreeCuts

