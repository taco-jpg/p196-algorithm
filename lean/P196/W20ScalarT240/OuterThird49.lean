import P196.W20ScalarT240.OuterThird49Finite
import P196.W20ScalarT240.PrefixPhysical
import P196.W20ScalarT240.HeadDomains

/-! Draft actual-row consumer of the eight-edge phase49 obstruction.
The omitted-suffix carries come from the same original rows.
Compilation and official replay belong to the coordinated root gate. -/
namespace W20ScalarT240.OuterThird49
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_phase49_prefix_ne_10_6_2 (width : Nat) (rows : List (List Nat))
    (hw : 5≤width) (h : capsB width rows=true) (k : Fin 3) :
    (rows.getD (49+80*k.val) []).take 3≠[10,6,2] := by
  intro hstart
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
  have hlen : (rows.getD (49+80*k.val) []).length=width :=
    (caps_head_data width rows h (49+80*k.val) (by omega)).source_length
  have hb0 : (rows.getD (49+80*k.val) []).all
      (fun x => decide (x≤18))=true := by
    have he := edges (49+80*k.val) (by omega)
    simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨_hw, _hs⟩, _hd⟩, hb⟩, _hdb⟩, _hlo⟩, _hhi⟩, _hout⟩
    exact hb
  obtain ⟨w,v,hwv,hvv,hprefix⟩ :
      ∃ w v : Nat, w≤18 ∧ v≤18 ∧
        (rows.getD (49+80*k.val) []).take 5=[10,6,2,w,v] := by
    cases hrow : rows.getD (49+80*k.val) [] with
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
                cases zs with
                | nil =>
                    simp only [hrow, List.length_cons, List.length_nil] at hlen
                    omega
                | cons d us =>
                    cases us with
                    | nil =>
                        simp only [hrow, List.length_cons, List.length_nil] at hlen
                        omega
                    | cons e vs =>
                        have hfirst : [a,b,c]=[10,6,2] := by
                          have hh := hstart
                          rw [hrow] at hh
                          exact hh
                        have ha : a=10 := (List.cons.inj hfirst).1
                        have hb : b=6 := (List.cons.inj (List.cons.inj hfirst).2).1
                        have hc : c=2 :=
                          (List.cons.inj (List.cons.inj (List.cons.inj hfirst).2).2).1
                        have hd : d≤18 := by
                          have hh := hb0
                          rw [hrow] at hh
                          exact of_decide_eq_true
                            ((List.all_eq_true.mp hh) d (by simp))
                        have he : e≤18 := by
                          have hh := hb0
                          rw [hrow] at hh
                          exact of_decide_eq_true
                            ((List.all_eq_true.mp hh) e (by simp))
                        refine ⟨d,e,hd,he,?_⟩
                        simp [hrow,ha,hb,hc]
  let p1 : List Nat := (rows.getD (50+80*k.val) []).take 5
  let p2 : List Nat := (rows.getD (51+80*k.val) []).take 5
  let p3 : List Nat := (rows.getD (52+80*k.val) []).take 5
  let p4 : List Nat := (rows.getD (53+80*k.val) []).take 4
  let p5 : List Nat := (rows.getD (54+80*k.val) []).take 4
  let p6 : List Nat := (rows.getD (55+80*k.val) []).take 4
  let p7 : List Nat := (rows.getD (56+80*k.val) []).take 4
  let p8 : List Nat := (rows.getD (57+80*k.val) []).take 3
  let c0 : Nat :=
    (norm ((rows.getD (49+80*k.val) []).drop 5).reverse
      (scalarCarry (49+80*k.val))).2
  let c1 : Nat :=
    (norm ((rows.getD (50+80*k.val) []).drop 5).reverse
      (scalarCarry (50+80*k.val))).2
  let c2 : Nat :=
    (norm ((rows.getD (51+80*k.val) []).drop 5).reverse
      (scalarCarry (51+80*k.val))).2
  let c3 : Nat :=
    (norm ((rows.getD (52+80*k.val) []).drop 5).reverse
      (scalarCarry (52+80*k.val))).2
  let c4 : Nat :=
    (norm ((rows.getD (53+80*k.val) []).drop 4).reverse
      (scalarCarry (53+80*k.val))).2
  let c5 : Nat :=
    (norm ((rows.getD (54+80*k.val) []).drop 4).reverse
      (scalarCarry (54+80*k.val))).2
  let c6 : Nat :=
    (norm ((rows.getD (55+80*k.val) []).drop 4).reverse
      (scalarCarry (55+80*k.val))).2
  let c7 : Nat :=
    (norm ((rows.getD (56+80*k.val) []).drop 4).reverse
      (scalarCarry (56+80*k.val))).2
  have a0 : advance (49+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a1 : advance (50+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a2 : advance (51+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a3 : advance (52+80*k.val)=1 := by
    unfold advance
    split <;> omega
  have a4 : advance (53+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a5 : advance (54+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a6 : advance (55+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a7 : advance (56+80*k.val)=1 := by
    unfold advance
    split <;> omega
  have e0 : partialEdgeB (49+80*k.val) [10,6,2,w,v] p1 c0=true := by
    have hp := prefix_edge (49+80*k.val) 5 (by omega) (by decide) hw
    simpa only [a0, Nat.sub_zero, next_time 49, p1, c0, hprefix] using hp
  have e1 : partialEdgeB (50+80*k.val) p1 p2 c1=true := by
    have hp := prefix_edge (50+80*k.val) 5 (by omega) (by decide) hw
    simpa only [a1, Nat.sub_zero, next_time 50, p1, p2, c1] using hp
  have e2 : partialEdgeB (51+80*k.val) p2 p3 c2=true := by
    have hp := prefix_edge (51+80*k.val) 5 (by omega) (by decide) hw
    simpa only [a2, Nat.sub_zero, next_time 51, p2, p3, c2] using hp
  have e3 : partialEdgeB (52+80*k.val) p3 p4 c3=true := by
    have hp := prefix_edge (52+80*k.val) 5 (by omega) (by decide) hw
    simpa only [a3, next_time 52, p3, p4, c3] using hp
  have e4 : partialEdgeB (53+80*k.val) p4 p5 c4=true := by
    have hp := prefix_edge (53+80*k.val) 4 (by omega) (by decide) (by omega)
    simpa only [a4, Nat.sub_zero, next_time 53, p4, p5, c4] using hp
  have e5 : partialEdgeB (54+80*k.val) p5 p6 c5=true := by
    have hp := prefix_edge (54+80*k.val) 4 (by omega) (by decide) (by omega)
    simpa only [a5, Nat.sub_zero, next_time 54, p5, p6, c5] using hp
  have e6 : partialEdgeB (55+80*k.val) p6 p7 c6=true := by
    have hp := prefix_edge (55+80*k.val) 4 (by omega) (by decide) (by omega)
    simpa only [a6, Nat.sub_zero, next_time 55, p6, p7, c6] using hp
  have e7 : partialEdgeB (56+80*k.val) p7 p8 c7=true := by
    have hp := prefix_edge (56+80*k.val) 4 (by omega) (by decide) (by omega)
    simpa only [a7, next_time 56, p7, p8, c7] using hp
  exact no_third_two_eight_edges k w v hwv hvv p1 p2 p3 p4 p5 p6 p7 p8
    c0 c1 c2 c3 c4 c5 c6 c7 e0 e1 e2 e3 e4 e5 e6 e7
    (head_prefix (50+80*k.val) 5 (by omega) (by decide))
    (head_prefix (51+80*k.val) 5 (by omega) (by decide))
    (head_prefix (52+80*k.val) 5 (by omega) (by decide))
    (head_prefix (53+80*k.val) 4 (by omega) (by decide))
    (head_prefix (54+80*k.val) 4 (by omega) (by decide))
    (head_prefix (55+80*k.val) 4 (by omega) (by decide))
    (head_prefix (56+80*k.val) 4 (by omega) (by decide))
    (head_prefix (57+80*k.val) 3 (by omega) (by decide))

#print axioms caps_phase49_prefix_ne_10_6_2
end W20ScalarT240.OuterThird49
