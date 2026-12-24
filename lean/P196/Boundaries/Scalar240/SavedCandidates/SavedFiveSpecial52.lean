import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowForward
import P196.Boundaries.Scalar240.WidthBounds.WidthFour

/-!
The remaining phase52 triple [13,8,9] has a four-cell obstruction at49..52.
The saved five-cell projections motivated this cut. The proof below trusts
only the existing forward-domain theorem and the original partial checker.
No saved graph, new census, full-cap witness, or period80 hypothesis is used.
Source-complete draft; canonical compilation/replay/axiom audit pending.
-/
namespace W20ScalarT240.PrefixWindow45.SavedFiveSpecial52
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

private def predecessorCheck (s : Nat) (target source : List Nat) : Bool :=
  (forwardDomain s).all fun Q =>
    (List.range 2).all fun c =>
      decide (partialEdgeB s Q (observedNext s Q c) c = true →
        observedNext s Q c = target → Q = source)

private theorem predecessor_of_check (s : Nat) (target source Q : List Nat)
    (c : Nat) (hcheck : predecessorCheck s target source = true)
    (hQ : Q ∈ forwardDomain s)
    (h : partialEdgeB s Q target c = true) : Q = source := by
  obtain ⟨_, hc, hout⟩ := partial_data s Q target c h
  unfold predecessorCheck at hcheck
  have hrow := List.all_eq_true.mp hcheck Q hQ
  have hbit := List.all_eq_true.mp hrow c (List.mem_range.mpr (by omega))
  have himp : partialEdgeB s Q (observedNext s Q c) c = true →
      observedNext s Q c = target → Q = source := of_decide_eq_true hbit
  rw [hout] at himp
  exact himp h rfl

/-- Seventeen existing triples and their two possible suffix carries. -/
private theorem predecessor51_checked :
    predecessorCheck 51 [13,8,9] [6,4,4] = true := by decide +kernel

/-- Twenty existing triples and their two possible suffix carries. -/
private theorem predecessor50_checked :
    predecessorCheck 50 [6,4,4] [0,13,9] = true := by decide +kernel

/-- Thirteen existing triples and their two possible suffix carries. -/
private theorem predecessor49_checked :
    predecessorCheck 49 [0,13,9] [10,6,4] = true := by decide +kernel

theorem phase51_special_predecessor (Q : List Nat) (c : Nat)
    (hQ : Q ∈ forwardDomain 51)
    (h : partialEdgeB 51 Q [13,8,9] c = true) : Q = [6,4,4] :=
  predecessor_of_check 51 [13,8,9] [6,4,4] Q c predecessor51_checked hQ h

theorem phase50_special_predecessor (Q : List Nat) (c : Nat)
    (hQ : Q ∈ forwardDomain 50)
    (h : partialEdgeB 50 Q [6,4,4] c = true) : Q = [0,13,9] :=
  predecessor_of_check 50 [6,4,4] [0,13,9] Q c predecessor50_checked hQ h

theorem phase49_special_predecessor (Q : List Nat) (c : Nat)
    (hQ : Q ∈ forwardDomain 49)
    (h : partialEdgeB 49 Q [0,13,9] c = true) : Q = [10,6,4] :=
  predecessor_of_check 49 [0,13,9] [10,6,4] Q c predecessor49_checked hQ h

/-- One actual fourth source coefficient and three suffix bits.
All intermediate four-prefixes are computed from the preceding edge.
The original normalizer retains every interior carry connection. -/
private def fourCellChainCheck : Bool :=
  (List.range 19).all fun x =>
    (List.range 2).all fun c49 =>
      (List.range 2).all fun c50 =>
        (List.range 2).all fun c51 =>
          let A := [10,6,4,x]
          let B := observedNext 49 A c49
          let C := observedNext 50 B c50
          let D := observedNext 51 C c51
          decide (partialEdgeB 49 A B c49 = true →
            partialEdgeB 50 B C c50 = true →
            partialEdgeB 51 C D c51 = true →
            D.take 3 = [13,8,9] → False)

/-- Exactly19*2^3 bounded local valuations; no graph enumeration. -/
private theorem four_cell_chain_checked : fourCellChainCheck = true := by
  decide +kernel

theorem four_cell_chain_impossible (x : Nat) (B C D : List Nat)
    (c49 c50 c51 : Nat) (hx : x ≤ 18)
    (h49 : partialEdgeB 49 [10,6,4,x] B c49 = true)
    (h50 : partialEdgeB 50 B C c50 = true)
    (h51 : partialEdgeB 51 C D c51 = true)
    (hD : D.take 3 = [13,8,9]) : False := by
  obtain ⟨_, hc49, o49⟩ := partial_data 49 [10,6,4,x] B c49 h49
  obtain ⟨_, hc50, o50⟩ := partial_data 50 B C c50 h50
  obtain ⟨_, hc51, o51⟩ := partial_data 51 C D c51 h51
  have hall := four_cell_chain_checked
  unfold fourCellChainCheck at hall
  have hxcheck := List.all_eq_true.mp hall x (List.mem_range.mpr (by omega))
  have h49check := List.all_eq_true.mp hxcheck c49 (List.mem_range.mpr (by omega))
  have h50check := List.all_eq_true.mp h49check c50 (List.mem_range.mpr (by omega))
  have h51check := List.all_eq_true.mp h50check c51 (List.mem_range.mpr (by omega))
  let B' := observedNext 49 [10,6,4,x] c49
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
  have himp : partialEdgeB 49 [10,6,4,x] B' c49 = true →
      partialEdgeB 50 B' C' c50 = true →
      partialEdgeB 51 C' D' c51 = true →
      D'.take 3 = [13,8,9] → False := of_decide_eq_true h51check
  rw [hB', hC', hD'] at himp
  exact himp h49 h50 h51 hD

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

/-- A complete original cap cannot contain the special phase52 triple.
Width4 is enough: the same actual four-prefixes are shared at49,50,51,52.
Every carry remains the norm of its own actual omitted suffix. -/
theorem caps_phase52_special_excluded (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+52) []).take 3 ≠ [13,8,9] := by
  have hf := caps_offset_forward_profile width rows hw hc b hb
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := (norm ((Q s).drop k).reverse (scalarCarry (b+s))).2
  have hlen : 4 ≤ (Q 49).length := by
    have hl := (caps_head_data width rows hc (b+49) (by omega)).source_length
    change (Q 49).length = width at hl
    rw [hl]
    exact hw
  intro hbad
  change (Q 52).take 3 = [13,8,9] at hbad
  have hF51 : (Q 51).take 3 ∈ forwardDomain 51 :=
    hf 51 (by decide) (by decide)
  have hF50 : (Q 50).take 3 ∈ forwardDomain 50 :=
    hf 50 (by decide) (by decide)
  have hF49 : (Q 49).take 3 ∈ forwardDomain 49 :=
    hf 49 (by decide) (by decide)
  have e51three := caps_window_partial_edge width rows hc b hb 51 (by decide)
    3 (by decide) (by omega)
  change partialEdgeB 51 ((Q 51).take 3) ((Q 52).take 3) (c 51 3) = true
    at e51three
  rw [hbad] at e51three
  have h51prefix := phase51_special_predecessor _ _ hF51 e51three
  have e50three := caps_window_partial_edge width rows hc b hb 50 (by decide)
    3 (by decide) (by omega)
  change partialEdgeB 50 ((Q 50).take 3) ((Q 51).take 3) (c 50 3) = true
    at e50three
  rw [h51prefix] at e50three
  have h50prefix := phase50_special_predecessor _ _ hF50 e50three
  have e49three := caps_window_partial_edge width rows hc b hb 49 (by decide)
    3 (by decide) (by omega)
  change partialEdgeB 49 ((Q 49).take 3) ((Q 50).take 3) (c 49 3) = true
    at e49three
  rw [h50prefix] at e49three
  have h49prefix := phase49_special_predecessor _ _ hF49 e49three
  have p49 : (Q 49).take 4 = [10,6,4,(Q 49).getD 3 0] := by
    simpa only [h49prefix] using
      take_succ_getD (Q 49) 3 (by omega)
  have e49four := caps_window_partial_edge width rows hc b hb 49 (by decide)
    4 (by decide) hw
  have e50four := caps_window_partial_edge width rows hc b hb 50 (by decide)
    4 (by decide) hw
  have e51four := caps_window_partial_edge width rows hc b hb 51 (by decide)
    4 (by decide) hw
  change partialEdgeB 49 ((Q 49).take 4) ((Q 50).take 4) (c 49 4) = true
    at e49four
  change partialEdgeB 50 ((Q 50).take 4) ((Q 51).take 4) (c 50 4) = true
    at e50four
  change partialEdgeB 51 ((Q 51).take 4) ((Q 52).take 4) (c 51 4) = true
    at e51four
  rw [p49] at e49four
  have hx : (Q 49).getD 3 0 ≤ 18 :=
    (partial_data 49 _ _ _ e49four).1 _ (by simp)
  have hD : ((Q 52).take 4).take 3 = [13,8,9] := by
    simpa only [List.take_take] using hbad
  exact four_cell_chain_impossible ((Q 49).getD 3 0)
    ((Q 50).take 4) ((Q 51).take 4) ((Q 52).take 4)
    (c 49 4) (c 50 4) (c 51 4) hx e49four e50four e51four hD

theorem caps_phase52_special_excluded_of_caps (width : Nat)
    (rows : List (List Nat)) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+52) []).take 3 ≠ [13,8,9] :=
  caps_phase52_special_excluded width rows (caps_width_four width rows hc) hc b hb

#print axioms phase51_special_predecessor
#print axioms phase50_special_predecessor
#print axioms phase49_special_predecessor
#print axioms four_cell_chain_impossible
#print axioms caps_phase52_special_excluded
#print axioms caps_phase52_special_excluded_of_caps
end W20ScalarT240.PrefixWindow45.SavedFiveSpecial52
