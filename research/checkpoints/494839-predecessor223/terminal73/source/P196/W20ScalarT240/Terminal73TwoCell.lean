import P196.W20ScalarT240.LatePrefixTransport

/-! Same-caps terminal73 continuation. SOURCE_ONLY until exact native verification.
Both inward bits and full partial edges are retained. The phase76 transition
has a two-cell source and one-cell target; no empty-prefix guard is applied. -/
namespace W20ScalarT240.Terminal73TwoCell
open ExceptionalPrefix ActualPrefixForward LatePrefixTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def pairs (a : Nat) : List (List Nat) :=
  (List.range 19).map fun x => [a,x]
def live73 : List (List Nat) := [[11,12],[11,17]]
def live74 : List (List Nat) := [[4,6],[4,15]]
def live75 : List (List Nat) := [[10,10]]
def live76 : List (List Nat) := [[1,2]]
def live77 : List (List Nat) := [[3]]
def weak75 : List (List Nat) := [[10,10],[10,15]]
def weak76 : List (List Nat) := [[1,2],[1,11]]
def rawNext (s : Nat) (q : List Nat) (c : Nat) : List Nat :=
  (partialRaw s q c).drop (advance s)
def actualInlet (rows : List (List Nat)) (b s : Nat) : Nat :=
  (norm ((rows.getD (b+s) []).drop 2).reverse (scalarCarry (b+s))).2

private theorem take_one_of_head (Q : List Nat) (a : Nat)
    (hlen : 1 ≤ Q.length) (hh : headDigit (Q.take 1) = a) :
    Q.take 1 = [a] := by
  cases Q with
  | nil => simp at hlen
  | cons x tail =>
    change x = a at hh
    change [x] = [a]
    rw [hh]

private theorem pair_of_head (Q : List Nat) (a : Nat)
    (hlen : 2 ≤ Q.length) (hfirst : Q.take 1 = [a])
    (hbound : Q.all (fun x => decide (x ≤ 18)) = true) :
    Q.take 2 ∈ pairs a := by
  cases Q with
  | nil => simp at hlen
  | cons x tail =>
    cases tail with
    | nil => simp at hlen
    | cons y rest =>
      have hx : x = a := by simpa using hfirst
      have hy : y ≤ 18 :=
        of_decide_eq_true (List.all_eq_true.mp hbound y (by simp))
      change [x,y] ∈ pairs a
      rw [hx]
      unfold pairs
      exact List.mem_map.mpr ⟨y, List.mem_range.mpr (by omega), rfl⟩

private theorem caps_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (s : Nat) (hs0 : 54 ≤ s) (hs1 : s ≤ 79)
    (a : Nat) (hd : headDomain s = [a]) (hw : 1 ≤ width) :
    (rows.getD (b+s) []).take 1 = [a] := by
  have hg := caps_late_head_guard width rows hc b hb s hs0 hs1 1 (by decide)
  have hh : headDigit ((rows.getD (b+s) []).take 1) = a := by
    simpa only [headGuard, decide_eq_true_eq, hd, List.mem_singleton] using hg
  have hlen := (caps_head_data width rows hc (b+s) (by omega)).source_length
  exact take_one_of_head _ a (by omega) hh

private theorem caps_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (s : Nat) (hs0 : 54 ≤ s) (hs1 : s ≤ 79)
    (a : Nat) (hd : headDomain s = [a]) (hw : 2 ≤ width) :
    (rows.getD (b+s) []).take 2 ∈ pairs a := by
  let Q := rows.getD (b+s) []
  have ht : b+s < 240 := by omega
  have hlen : Q.length = width :=
    (caps_head_data width rows hc (b+s) ht).source_length
  have he : edgeB width (b+s) Q (rows.getD ((b+s+1)%240) []) = true := by
    have hall := hc
    simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hall
    exact List.all_eq_true.mp hall.2 (b+s) (List.mem_range.mpr ht)
  have hbound : Q.all (fun x => decide (x ≤ 18)) = true := by
    simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨_hw, _hs⟩, _hd⟩, hb⟩, _hdb⟩, _hlo⟩, _hhi⟩, _hout⟩
    exact hb
  exact pair_of_head Q a (by omega)
    (caps_one width rows hc b hb s hs0 hs1 a hd (by omega)) hbound

private theorem pullback
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (s : Nat) (hs0 : 53 ≤ s) (hs1 : s ≤ 78) (hw : 2 ≤ width)
    (srcs dsts good : List (List Nat))
    (hsrc : (rows.getD (b+s) []).take 2 ∈ srcs)
    (hdst : (rows.getD (b+(s+1)) []).take (2-advance s) ∈ dsts)
    (hstep : ∀ c : Fin 2, srcs.all (fun q => decide (
      partialEdgeB s q (rawNext s q c.val) c.val = true →
      rawNext s q c.val ∈ dsts → q ∈ good)) = true) :
    (rows.getD (b+s) []).take 2 ∈ good := by
  let inward := actualInlet rows b s
  have he := caps_late_partial_edge width rows hc b hb s hs0 hs1
    2 (by decide) hw
  have hf := partial_edge_forward s _ _ inward he
  let c : Fin 2 := ⟨inward, Nat.lt_succ_of_le hf.1⟩
  have cert := of_decide_eq_true
    (List.all_eq_true.mp (hstep c) _ hsrc)
  rw [hf.2] at he hdst
  exact cert he hdst

private theorem finite73 :
    ∀ c : Fin 2, (pairs 11).all (fun q => decide (
      partialEdgeB 73 q (rawNext 73 q c.val) c.val = true →
      rawNext 73 q c.val ∈ live74 → q ∈ live73)) = true := by
  decide

private theorem finite74 :
    ∀ c : Fin 2, (pairs 4).all (fun q => decide (
      partialEdgeB 74 q (rawNext 74 q c.val) c.val = true →
      rawNext 74 q c.val ∈ weak75 → q ∈ live74)) = true := by
  decide

private theorem finite75 :
    ∀ c : Fin 2, (pairs 10).all (fun q => decide (
      partialEdgeB 75 q (rawNext 75 q c.val) c.val = true →
      rawNext 75 q c.val ∈ weak76 → q ∈ weak75)) = true := by
  decide

private theorem finite76 :
    ∀ c : Fin 2, (pairs 1).all (fun q => decide (
      partialEdgeB 76 q (rawNext 76 q c.val) c.val = true →
      rawNext 76 q c.val ∈ live77 → q ∈ weak76)) = true := by
  decide

/-- The moving phase76 edge leaves one observed cell at77. -/
private theorem caps_weak_pair76
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 2 ≤ width) :
    (rows.getD (b+76) []).take 2 ∈ weak76 := by
  have hsrc := caps_pairs width rows hc b hb 76 (by decide) (by decide)
    1 (by decide) hw
  have hnext : (rows.getD (b+77) []).take 1 ∈ live77 := by
    have h := caps_one width rows hc b hb 77 (by decide) (by decide)
      3 (by decide) (by omega)
    rw [h]
    decide
  exact pullback width rows hc b hb 76 (by decide) (by decide) hw
    (pairs 1) live77 weak76 hsrc hnext finite76

private theorem caps_weak_pair75
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 2 ≤ width) :
    (rows.getD (b+75) []).take 2 ∈ weak75 := by
  exact pullback width rows hc b hb 75 (by decide) (by decide) hw
    (pairs 10) weak76 weak75
    (caps_pairs width rows hc b hb 75 (by decide) (by decide)
      10 (by decide) hw)
    (caps_weak_pair76 width rows hc b hb hw) finite75

theorem caps_pair74
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 2 ≤ width) :
    (rows.getD (b+74) []).take 2 ∈ live74 := by
  exact pullback width rows hc b hb 74 (by decide) (by decide) hw
    (pairs 4) weak75 live74
    (caps_pairs width rows hc b hb 74 (by decide) (by decide)
      4 (by decide) hw)
    (caps_weak_pair75 width rows hc b hb hw) finite74

private theorem finite_forward74 :
    ∀ c : Fin 2, live74.all (fun q => decide (
      partialEdgeB 74 q (rawNext 74 q c.val) c.val = true →
      headGuard 75 (rawNext 74 q c.val) = true →
      rawNext 74 q c.val ∈ live75)) = true := by
  decide

private theorem finite_forward75 :
    ∀ c : Fin 2, live75.all (fun q => decide (
      partialEdgeB 75 q (rawNext 75 q c.val) c.val = true →
      decide (rawNext 75 q c.val ∈ weak76) = true →
      rawNext 75 q c.val ∈ live76)) = true := by
  decide

/-- Refine the backward phase75 superset using the same phase74 edge. -/
theorem caps_pair75
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 2 ≤ width) :
    (rows.getD (b+75) []).take 2 ∈ live75 := by
  exact caps_late_guarded_forward_mem width rows hc b hb
    74 (by decide) (by decide) 2 (by decide) hw
    live74 live75 (headGuard 75)
    (caps_pair74 width rows hc b hb hw)
    (caps_late_head_guard width rows hc b hb 75 (by decide) (by decide)
      2 (by decide)) finite_forward74

/-- Intersect the weak future domain with actual forward data. -/
theorem caps_pair76
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 2 ≤ width) :
    (rows.getD (b+76) []).take 2 ∈ live76 := by
  exact caps_late_guarded_forward_mem width rows hc b hb
    75 (by decide) (by decide) 2 (by decide) hw
    live75 live76 (fun q => decide (q ∈ weak76))
    (caps_pair75 width rows hc b hb hw)
    (by simpa only [decide_eq_true_eq] using
      caps_weak_pair76 width rows hc b hb hw)
    finite_forward75

/-- Counterexample to the failed singleton backward shortcut.
This local checker witness does not assert a complete caps cycle. -/
theorem singleton76_counterexample :
    partialEdgeB 76 [1,11] [3] 0 = true ∧
    headGuard 77 [3] = true ∧ [1,11] ∉ live76 := by
  decide

theorem caps_pair73
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 2 ≤ width) :
    (rows.getD (b+73) []).take 2 ∈ live73 := by
  exact pullback width rows hc b hb 73 (by decide) (by decide) hw
    (pairs 11) live74 live73
    (caps_pairs width rows hc b hb 73 (by decide) (by decide)
      11 (by decide) hw)
    (caps_pair74 width rows hc b hb hw) finite73

/-- Both alternatives concern the same actual two-cell prefix. -/
theorem caps_pair73_exact
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 2 ≤ width) :
    (rows.getD (b+73) []).take 2 = [11,12] ∨
    (rows.getD (b+73) []).take 2 = [11,17] := by
  simpa only [live73, List.mem_cons, List.mem_singleton] using
    caps_pair73 width rows hc b hb hw

private theorem finite73_port :
    ∀ c : Fin 2, live73.all (fun q => decide (
      partialEdgeB 73 q (rawNext 73 q c.val) c.val = true →
      rawNext 73 q c.val ∈ live74 →
      (q = [11,12] → c.val = 1) ∧ (q = [11,17] → c.val = 0))) = true := by
  decide

private theorem finite75_port :
    ∀ c : Fin 2, live75.all (fun q => decide (
      partialEdgeB 75 q (rawNext 75 q c.val) c.val = true →
      rawNext 75 q c.val ∈ live76 → c.val = 1)) = true := by
  decide

/-- The inlet is the original omitted suffix carry. -/
theorem caps_inlet73
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 2 ≤ width) :
    ((rows.getD (b+73) []).take 2 = [11,12] → actualInlet rows b 73 = 1) ∧
    ((rows.getD (b+73) []).take 2 = [11,17] → actualInlet rows b 73 = 0) := by
  have he := caps_late_partial_edge width rows hc b hb 73 (by decide)
    (by decide) 2 (by decide) hw
  have hf := partial_edge_forward 73 _ _ (actualInlet rows b 73) he
  let c : Fin 2 := ⟨actualInlet rows b 73, Nat.lt_succ_of_le hf.1⟩
  have cert := of_decide_eq_true
    (List.all_eq_true.mp (finite73_port c) _ (caps_pair73 width rows hc b hb hw))
  have hd := caps_pair74 width rows hc b hb hw
  rw [hf.2] at he hd
  exact cert he hd

theorem caps_inlet75
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw : 2 ≤ width) :
    actualInlet rows b 75 = 1 := by
  have he := caps_late_partial_edge width rows hc b hb 75 (by decide)
    (by decide) 2 (by decide) hw
  have hf := partial_edge_forward 75 _ _ (actualInlet rows b 75) he
  let c : Fin 2 := ⟨actualInlet rows b 75, Nat.lt_succ_of_le hf.1⟩
  have cert := of_decide_eq_true
    (List.all_eq_true.mp (finite75_port c) _ (caps_pair75 width rows hc b hb hw))
  have hd := caps_pair76 width rows hc b hb hw
  rw [hf.2] at he hd
  exact cert he hd

#print axioms singleton76_counterexample
#print axioms caps_pair76
#print axioms caps_pair75
#print axioms caps_pair74
#print axioms caps_pair73
#print axioms caps_pair73_exact
#print axioms caps_inlet73
#print axioms caps_inlet75
end W20ScalarT240.Terminal73TwoCell
