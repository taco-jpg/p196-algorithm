import P196.Boundaries.Scalar240.OuterColumns.OuterThird51Finite
import P196.Boundaries.Scalar240.PrefixWindows.PrefixPhysical
import P196.Boundaries.Scalar240.OuterColumns.HeadDomains

/-! Source-only draft: connect the five-edge obstruction to the original
capsB rows. Every inward carry is the actual omitted reversed-suffix exit.
Compilation and official replay remain with the coordinated root gate. -/
namespace W20ScalarT240.OuterThird51
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_outer_third_ne_nine (width : Nat) (rows : List (List Nat))
    (hw : 3≤width) (h : capsB width rows=true) (k : Fin 3) :
    (rows.getD (51+80*k.val) []).getD 2 0≠9 := by
  intro h9
  have hk := k.isLt
  have edges : ∀ s : Nat, s<240 →
      edgeB width s (rows.getD s [])
        (rows.getD ((s+1)%240) [])=true := by
    have hh := h
    simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
    intro s hs
    exact (List.all_eq_true.mp hh.2) s (List.mem_range.mpr hs)
  have next_edge (s : Nat) (hs : s+1<240) :
      edgeB width s (rows.getD s []) (rows.getD (s+1) [])=true := by
    simpa only [Nat.mod_eq_of_lt hs] using edges s (by omega)
  have prefix_edge (s n : Nat) (hs : s+1<240)
      (hn : 0<n) (hnw : n≤width) :
      partialEdgeB s ((rows.getD s []).take n)
        ((rows.getD (s+1) []).take (n-advance s))
        (norm ((rows.getD s []).drop n).reverse (scalarCarry s)).2=true := by
    exact edge_partial_prefix width s (rows.getD s [])
      (rows.getD (s+1) []) n (next_edge s hs) (by omega) hn hnw
  have head_prefix (s n : Nat) (hs : s<240) (hn : 0<n) :
      ((rows.getD s []).take n).getD 0 0∈headDomain s := by
    simpa only [headDigit, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hn] using caps_head_domain width rows h s hs
  have next_time (b : Nat) : (b+80*k.val)+1=(b+1)+80*k.val := by omega
  have hhead : (rows.getD (51+80*k.val) []).getD 0 0=6 := by
    have h80 : (51+80*k.val)%80=51 := by omega
    have h8 : (51+80*k.val)%8=3 := by omega
    have hcut : cut (51+80*k.val)%20=13 := by
      unfold cut
      omega
    have hd := caps_head_domain width rows h (51+80*k.val) (by omega)
    simpa [headDomain, h80, leftRow, h8, hcut, leftRows, headDigit] using hd
  have hlen : (rows.getD (51+80*k.val) []).length=width :=
    (caps_head_data width rows h (51+80*k.val) (by omega)).source_length
  have hb0 : (rows.getD (51+80*k.val) []).all
      (fun x => decide (x≤18))=true := by
    have he := edges (51+80*k.val) (by omega)
    simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨_hw, _hs⟩, _hd⟩, hb⟩, _hdb⟩, _hlo⟩, _hhi⟩, _hout⟩
    exact hb
  obtain ⟨y,hy,hprefix⟩ :
      ∃ y : Nat, y≤18 ∧ (rows.getD (51+80*k.val) []).take 3=[6,y,9] := by
    cases hrow : rows.getD (51+80*k.val) [] with
    | nil =>
        simp only [hrow, List.length_nil] at hlen
        omega
    | cons a xs =>
        cases xs with
        | nil =>
            simp only [hrow, List.length_cons, List.length_nil] at hlen
            omega
        | cons b ys =>
            cases ys with
            | nil =>
                simp only [hrow, List.length_cons, List.length_nil] at hlen
                omega
            | cons c zs =>
                have ha : a=6 := by
                  have hh := hhead
                  rw [hrow] at hh
                  exact hh
                have hc : c=9 := by
                  have hh := h9
                  rw [hrow] at hh
                  exact hh
                have hb : b≤18 := by
                  have hh := hb0
                  rw [hrow] at hh
                  exact of_decide_eq_true
                    ((List.all_eq_true.mp hh) b (by simp))
                refine ⟨b,hb,?_⟩
                simp [ha,hc]
  let p1 : List Nat := (rows.getD (52+80*k.val) []).take 3
  let p2 : List Nat := (rows.getD (53+80*k.val) []).take 2
  let p3 : List Nat := (rows.getD (54+80*k.val) []).take 2
  let p4 : List Nat := (rows.getD (55+80*k.val) []).take 2
  let p5 : List Nat := (rows.getD (56+80*k.val) []).take 2
  let c0 : Nat :=
    (norm ((rows.getD (51+80*k.val) []).drop 3).reverse
      (scalarCarry (51+80*k.val))).2
  let c1 : Nat :=
    (norm ((rows.getD (52+80*k.val) []).drop 3).reverse
      (scalarCarry (52+80*k.val))).2
  let c2 : Nat :=
    (norm ((rows.getD (53+80*k.val) []).drop 2).reverse
      (scalarCarry (53+80*k.val))).2
  let c3 : Nat :=
    (norm ((rows.getD (54+80*k.val) []).drop 2).reverse
      (scalarCarry (54+80*k.val))).2
  let c4 : Nat :=
    (norm ((rows.getD (55+80*k.val) []).drop 2).reverse
      (scalarCarry (55+80*k.val))).2
  have a0 : advance (51+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a1 : advance (52+80*k.val)=1 := by
    unfold advance
    split <;> omega
  have a2 : advance (53+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a3 : advance (54+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a4 : advance (55+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have e0 : partialEdgeB (51+80*k.val) [6,y,9] p1 c0=true := by
    have hp := prefix_edge (51+80*k.val) 3 (by omega) (by decide) hw
    simpa only [a0, Nat.sub_zero, next_time 51, p1, c0, hprefix] using hp
  have e1 : partialEdgeB (52+80*k.val) p1 p2 c1=true := by
    have hp := prefix_edge (52+80*k.val) 3 (by omega) (by decide) hw
    simpa only [a1, next_time 52, p1, p2, c1] using hp
  have e2 : partialEdgeB (53+80*k.val) p2 p3 c2=true := by
    have hp := prefix_edge (53+80*k.val) 2 (by omega) (by decide) (by omega)
    simpa only [a2, Nat.sub_zero, next_time 53, p2, p3, c2] using hp
  have e3 : partialEdgeB (54+80*k.val) p3 p4 c3=true := by
    have hp := prefix_edge (54+80*k.val) 2 (by omega) (by decide) (by omega)
    simpa only [a3, Nat.sub_zero, next_time 54, p3, p4, c3] using hp
  have e4 : partialEdgeB (55+80*k.val) p4 p5 c4=true := by
    have hp := prefix_edge (55+80*k.val) 2 (by omega) (by decide) (by omega)
    simpa only [a4, Nat.sub_zero, next_time 55, p4, p5, c4] using hp
  exact no_third_nine_five_edges k y hy p1 p2 p3 p4 p5 c0 c1 c2 c3 c4
    e0 e1 e2 e3 e4
    (head_prefix (52+80*k.val) 3 (by omega) (by decide))
    (head_prefix (53+80*k.val) 2 (by omega) (by decide))
    (head_prefix (54+80*k.val) 2 (by omega) (by decide))
    (head_prefix (55+80*k.val) 2 (by omega) (by decide))
    (head_prefix (56+80*k.val) 2 (by omega) (by decide))

#print axioms caps_outer_third_ne_nine
end W20ScalarT240.OuterThird51
