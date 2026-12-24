import P196.Boundaries.Scalar240.OuterColumns.OuterSecond53Finite
import P196.Boundaries.Scalar240.PrefixWindows.PrefixPhysical
import P196.Boundaries.Scalar240.OuterColumns.HeadDomains

/-! Actual-row consumer of the four-edge phase53 second-coefficient bound.
Every omitted-suffix carry belongs to the same original cap row.
Compilation and official replay belong to the coordinated root gate. -/
namespace W20ScalarT240.OuterSecond53
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_second_trace (width : Nat) (rows : List (List Nat))
    (hw : 2 ≤ width) (h : capsB width rows = true) (k : Fin 3) :
    (norm ((rows.getD (55+80*k.val) []).drop 2).reverse
      (scalarCarry (55+80*k.val))).2=0 ∧
    (((rows.getD (53+80*k.val) []).getD 1 0=10 ∧
       (norm ((rows.getD (53+80*k.val) []).drop 2).reverse
         (scalarCarry (53+80*k.val))).2=0) ∨
     ((rows.getD (53+80*k.val) []).getD 1 0=14 ∧
       (norm ((rows.getD (53+80*k.val) []).drop 2).reverse
         (scalarCarry (53+80*k.val))).2=1)) ∧
    (rows.getD (55+80*k.val) []).take 2=[7,6] ∧
    (rows.getD (56+80*k.val) []).take 2=[14,12] := by
  have hk := k.isLt
  have edges : ∀ s : Nat, s < 240 →
      edgeB width s (rows.getD s [])
        (rows.getD ((s+1)%240) []) = true := by
    have hh := h
    simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
    intro s hs
    exact (List.all_eq_true.mp hh.2) s (List.mem_range.mpr hs)
  have next_edge (s : Nat) (hs : s+1 < 240) :
      edgeB width s (rows.getD s []) (rows.getD (s+1) []) = true := by
    simpa only [Nat.mod_eq_of_lt hs] using edges s (by omega)
  have prefix_edge (s n : Nat) (hs : s+1 < 240)
      (hn : 0 < n) (hnw : n ≤ width) :
      partialEdgeB s ((rows.getD s []).take n)
        ((rows.getD (s+1) []).take (n-advance s))
        (norm ((rows.getD s []).drop n).reverse (scalarCarry s)).2 = true := by
    exact edge_partial_prefix width s (rows.getD s [])
      (rows.getD (s+1) []) n (next_edge s hs) (by omega) hn hnw
  have head_prefix (s n : Nat) (hs : s < 240) (hn : 0 < n) :
      ((rows.getD s []).take n).getD 0 0 ∈ headDomain s := by
    simpa only [headDigit, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hn] using caps_head_domain width rows h s hs
  have next_time (b : Nat) : (b+80*k.val)+1 = (b+1)+80*k.val := by omega
  have hhead : (rows.getD (53+80*k.val) []).getD 0 0 = 12 := by
    have h80 : (53+80*k.val)%80 = 53 := by omega
    have h8 : (53+80*k.val)%8 = 5 := by omega
    have hcut : cut (53+80*k.val)%20 = 14 := by
      unfold cut
      omega
    have hd := caps_head_domain width rows h (53+80*k.val) (by omega)
    simpa [headDomain, h80, leftRow, h8, hcut, leftRows, headDigit] using hd
  have hlen : (rows.getD (53+80*k.val) []).length = width :=
    (caps_head_data width rows h (53+80*k.val) (by omega)).source_length
  have hb0 : (rows.getD (53+80*k.val) []).all
      (fun x => decide (x ≤ 18)) = true := by
    have he := edges (53+80*k.val) (by omega)
    simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨_hw, _hs⟩, _hd⟩, hb⟩, _hdb⟩, _hlo⟩, _hhi⟩, _hout⟩
    exact hb
  obtain ⟨y, hy, hprefix, hsecond⟩ :
      ∃ y : Nat, y ≤ 18 ∧
        (rows.getD (53+80*k.val) []).take 2 = [12,y] ∧
        (rows.getD (53+80*k.val) []).getD 1 0 = y := by
    cases hrow : rows.getD (53+80*k.val) [] with
    | nil =>
        simp only [hrow, List.length_nil] at hlen
        omega
    | cons a xs =>
        cases xs with
        | nil =>
            simp only [hrow, List.length_cons, List.length_nil] at hlen
            omega
        | cons b ys =>
            have ha : a = 12 := by
              have hh := hhead
              rw [hrow] at hh
              exact hh
            have hb : b ≤ 18 := by
              have hh := hb0
              rw [hrow] at hh
              exact of_decide_eq_true
                ((List.all_eq_true.mp hh) b (by simp))
            refine ⟨b, hb, ?_, ?_⟩
            · simp [ha]
            · rfl
  let p1 : List Nat := (rows.getD (54+80*k.val) []).take 2
  let p2 : List Nat := (rows.getD (55+80*k.val) []).take 2
  let p3 : List Nat := (rows.getD (56+80*k.val) []).take 2
  let p4 : List Nat := (rows.getD (57+80*k.val) []).take 1
  let c0 : Nat :=
    (norm ((rows.getD (53+80*k.val) []).drop 2).reverse
      (scalarCarry (53+80*k.val))).2
  let c1 : Nat :=
    (norm ((rows.getD (54+80*k.val) []).drop 2).reverse
      (scalarCarry (54+80*k.val))).2
  let c2 : Nat :=
    (norm ((rows.getD (55+80*k.val) []).drop 2).reverse
      (scalarCarry (55+80*k.val))).2
  let c3 : Nat :=
    (norm ((rows.getD (56+80*k.val) []).drop 2).reverse
      (scalarCarry (56+80*k.val))).2
  have a0 : advance (53+80*k.val) = 0 := by
    unfold advance
    split <;> omega
  have a1 : advance (54+80*k.val) = 0 := by
    unfold advance
    split <;> omega
  have a2 : advance (55+80*k.val) = 0 := by
    unfold advance
    split <;> omega
  have a3 : advance (56+80*k.val) = 1 := by
    unfold advance
    split <;> omega
  have e0 : partialEdgeB (53+80*k.val) [12,y] p1 c0 = true := by
    have hp := prefix_edge (53+80*k.val) 2 (by omega) (by decide) hw
    simpa only [a0, Nat.sub_zero, next_time 53, p1, c0, hprefix] using hp
  have e1 : partialEdgeB (54+80*k.val) p1 p2 c1 = true := by
    have hp := prefix_edge (54+80*k.val) 2 (by omega) (by decide) hw
    simpa only [a1, Nat.sub_zero, next_time 54, p1, p2, c1] using hp
  have e2 : partialEdgeB (55+80*k.val) p2 p3 c2 = true := by
    have hp := prefix_edge (55+80*k.val) 2 (by omega) (by decide) hw
    simpa only [a2, Nat.sub_zero, next_time 55, p2, p3, c2] using hp
  have e3 : partialEdgeB (56+80*k.val) p3 p4 c3 = true := by
    have hp := prefix_edge (56+80*k.val) 2 (by omega) (by decide) hw
    simpa only [a3, next_time 56, p3, p4, c3] using hp
  have tr := trace_domain_four_edges k y hy p1 p2 p3 p4 c0 c1 c2 c3
    e0 e1 e2 e3
    (head_prefix (54+80*k.val) 2 (by omega) (by decide))
    (head_prefix (55+80*k.val) 2 (by omega) (by decide))
    (head_prefix (56+80*k.val) 2 (by omega) (by decide))
    (head_prefix (57+80*k.val) 1 (by omega) (by decide))
  have pm := middle_prefixes_four_edges k y hy p1 p2 p3 p4 c0 c1 c2 c3
    e0 e1 e2 e3
    (head_prefix (54+80*k.val) 2 (by omega) (by decide))
    (head_prefix (55+80*k.val) 2 (by omega) (by decide))
    (head_prefix (56+80*k.val) 2 (by omega) (by decide))
    (head_prefix (57+80*k.val) 1 (by omega) (by decide))
  have hg : c2=0 ∧ ((y=10 ∧ c0=0) ∨ (y=14 ∧ c0=1)) ∧
      p2=[7,6] ∧ p3=[14,12] := ⟨tr.1,tr.2,pm.1,pm.2⟩
  simpa only [p2,p3,c0,c2,hsecond] using hg

theorem caps_second_domain (width : Nat) (rows : List (List Nat))
    (hw : 2 ≤ width) (h : capsB width rows = true) (k : Fin 3) :
    (rows.getD (53 + 80*k.val) []).getD 1 0 = 10 ∨
      (rows.getD (53 + 80*k.val) []).getD 1 0 = 14 := by
  have ht := caps_second_trace width rows hw h k
  rcases ht.2.1 with ⟨hy10,_⟩ | ⟨hy14,_⟩
  · exact Or.inl hy10
  · exact Or.inr hy14

#print axioms caps_second_trace
#print axioms caps_second_domain
end W20ScalarT240.OuterSecond53
