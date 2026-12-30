import P196.Boundaries.Scalar240.OuterColumns.OuterThird53PortsFinite
import P196.Boundaries.Scalar240.OuterColumns.OuterJoint53To61
import P196.Boundaries.Scalar240.OuterColumns.OuterSecond53
import P196.Boundaries.Scalar240.OuterColumns.OuterSecond57
import P196.Boundaries.Scalar240.Core.JointPhysical

/-!
UNCOMPILED research source. Original capsB consumers of the depth3 high-port
history and the resulting conditional fourth-coefficient obstruction.
No equality of distinct rows or privately selected carry is assumed.
-/
namespace W20ScalarT240.OuterThird53Ports
open ExceptionalPrefix
open JointChargeSupport (highCarry)
open OuterJoint53To61 (JointPair)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_high_port_history (width : Nat) (rows : List (List Nat))
    (hw : 3≤width) (h : capsB width rows=true) (k : Fin 3) :
    CarryHistory ((rows.getD (53+80*k.val) []).getD 2 0)
      (highCarry (53+80*k.val) (rows.getD (53+80*k.val) []) 3)
      (highCarry (55+80*k.val) (rows.getD (55+80*k.val) []) 3)
      (highCarry (56+80*k.val) (rows.getD (56+80*k.val) []) 3) := by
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
      ((rows.getD s []).take n).getD 0 0 ∈ headDomain s := by
    simpa only [headDigit, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hn] using caps_head_domain width rows h s hs
  have next_time (b : Nat) : (b+80*k.val)+1=(b+1)+80*k.val := by omega
  have hhead : (rows.getD (53+80*k.val) []).getD 0 0=12 := by
    have h80 : (53+80*k.val)%80=53 := by omega
    have h8 : (53+80*k.val)%8=5 := by omega
    have hcut : cut (53+80*k.val)%20=14 := by
      unfold cut
      omega
    have hd := caps_head_domain width rows h (53+80*k.val) (by omega)
    simpa [headDomain,h80,leftRow,h8,hcut,leftRows,headDigit] using hd
  have second_dom := OuterSecond53.caps_second_domain width rows (by omega) h k
  have hlen : (rows.getD (53+80*k.val) []).length=width :=
    (caps_head_data width rows h (53+80*k.val) (by omega)).source_length
  have hb0 : (rows.getD (53+80*k.val) []).all
      (fun x => decide (x≤18))=true := by
    have he := edges (53+80*k.val) (by omega)
    simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨_hw, _hs⟩, _hd⟩, hb⟩, _hdb⟩, _hlo⟩, _hhi⟩, _hout⟩
    exact hb
  obtain ⟨y,z,hy,hz,hprefix,hyActual,hzActual⟩ :
      ∃ y z : Nat, (y=10 ∨ y=14) ∧ z≤18 ∧
        (rows.getD (53+80*k.val) []).take 3=[12,y,z] ∧
        (rows.getD (53+80*k.val) []).getD 1 0=y ∧
        (rows.getD (53+80*k.val) []).getD 2 0=z := by
    cases hrow : rows.getD (53+80*k.val) [] with
    | nil =>
        simp only [hrow,List.length_nil] at hlen
        omega
    | cons a xs =>
        cases xs with
        | nil =>
            simp only [hrow,List.length_cons,List.length_nil] at hlen
            omega
        | cons b ys =>
            cases ys with
            | nil =>
                simp only [hrow,List.length_cons,List.length_nil] at hlen
                omega
            | cons c zs =>
                have ha : a=12 := by
                  have hh := hhead
                  rw [hrow] at hh
                  exact hh
                have hc : c≤18 := by
                  have hh := hb0
                  rw [hrow] at hh
                  exact of_decide_eq_true
                    ((List.all_eq_true.mp hh) c (by simp))
                have hb : b=10 ∨ b=14 := by
                  have hh := second_dom
                  rw [hrow] at hh
                  exact hh
                refine ⟨b,c,hb,hc,?_,?_,?_⟩
                · simp [ha]
                · rfl
                · rfl
  have hpair : JointPair y z := by
    simpa only [hyActual,hzActual] using
      OuterJoint53To61.caps_pair_domain width rows hw h k
  let p1 : List Nat := (rows.getD (54+80*k.val) []).take 3
  let p2 : List Nat := (rows.getD (55+80*k.val) []).take 3
  let p3 : List Nat := (rows.getD (56+80*k.val) []).take 3
  let p4 : List Nat := (rows.getD (57+80*k.val) []).take 2
  let c0 : Nat :=
    (norm ((rows.getD (53+80*k.val) []).drop 3).reverse
      (scalarCarry (53+80*k.val))).2
  let c1 : Nat :=
    (norm ((rows.getD (54+80*k.val) []).drop 3).reverse
      (scalarCarry (54+80*k.val))).2
  let c2 : Nat :=
    (norm ((rows.getD (55+80*k.val) []).drop 3).reverse
      (scalarCarry (55+80*k.val))).2
  let c3 : Nat :=
    (norm ((rows.getD (56+80*k.val) []).drop 3).reverse
      (scalarCarry (56+80*k.val))).2
  have a0 : advance (53+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a1 : advance (54+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a2 : advance (55+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have a3 : advance (56+80*k.val)=1 := by
    unfold advance
    split <;> omega
  have e0 : partialEdgeB (53+80*k.val) [12,y,z] p1 c0=true := by
    have hp := prefix_edge (53+80*k.val) 3 (by omega) (by decide) hw
    simpa only [a0,Nat.sub_zero,next_time 53,p1,c0,hprefix] using hp
  have e1 : partialEdgeB (54+80*k.val) p1 p2 c1=true := by
    have hp := prefix_edge (54+80*k.val) 3 (by omega) (by decide) hw
    simpa only [a1,Nat.sub_zero,next_time 54,p1,p2,c1] using hp
  have e2 : partialEdgeB (55+80*k.val) p2 p3 c2=true := by
    have hp := prefix_edge (55+80*k.val) 3 (by omega) (by decide) hw
    simpa only [a2,Nat.sub_zero,next_time 55,p2,p3,c2] using hp
  have e3 : partialEdgeB (56+80*k.val) p3 p4 c3=true := by
    have hp := prefix_edge (56+80*k.val) 3 (by omega) (by decide) hw
    simpa only [a3,next_time 56,p3,p4,c3] using hp
  have middle := OuterSecond53.caps_second_trace width rows (by omega) h k
  have m2 : p2.take 2=[7,6] := by
    simpa [p2,List.take_take] using middle.2.2.1
  have m3 : p3.take 2=[14,12] := by
    simpa [p3,List.take_take] using middle.2.2.2
  have last_actual := OuterSecond57.caps_outer_second57 width rows (by omega) h k
  dsimp only at last_actual
  have last : p4.getD 1 0=2 ∨ p4.getD 1 0=7 ∨ p4.getD 1 0=9 := by
    simpa only [p4,List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 1<2)] using last_actual
  have result := history_of_four_edges k y z hpair hz
    p1 p2 p3 p4 c0 c1 c2 c3 e0 e1 e2 e3
    (head_prefix (54+80*k.val) 3 (by omega) (by decide))
    (head_prefix (55+80*k.val) 3 (by omega) (by decide))
    (head_prefix (56+80*k.val) 3 (by omega) (by decide))
    (head_prefix (57+80*k.val) 2 (by omega) (by decide))
    m2 m3 last
  change CarryHistory ((rows.getD (53+80*k.val) []).getD 2 0) c0 c2 c3
  simpa only [hzActual] using result

/- The following normalization identity reuses the original JointPhysical
proof. It exposes the actual next coefficient, not a new carry model. -/
private theorem getD_at (Q : List Nat) (j : Nat) (hj : j<Q.length) :
    Q.getD j 0=Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hj]

private theorem high_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j<Q.length) :
    highCarry t Q j=(Q.getD j 0+highCarry t Q (j+1))/10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj,List.reverse_cons,norm_append_eq,
    getD_at Q j hj]
  rfl

/-- Direct fourth-coefficient obstruction. The boundary value9 retains its
actual inward-bit requirement; it is not silently removed. -/
theorem caps_fourth_obstructions (width : Nat) (rows : List (List Nat))
    (hw : 4≤width) (h : capsB width rows=true) (k : Fin 3) :
    let Q := rows.getD (53+80*k.val) []
    let z := Q.getD 2 0
    let x := Q.getD 3 0
    let inward := highCarry (53+80*k.val) Q 4
    ((z%10=4 ∨ z%10=6) → 9≤x ∧ (x=9 → inward=1)) ∧
    ((z%10=1 ∨ z%10=7) → x≤9 ∧ (x=9 → inward=0)) := by
  dsimp only
  have hk := k.isLt
  have hh := caps_high_port_history width rows (by omega) h k
  have hlen : (rows.getD (53+80*k.val) []).length=width :=
    (caps_head_data width rows h (53+80*k.val) (by omega)).source_length
  have hs := high_step (53+80*k.val)
    (rows.getD (53+80*k.val) []) 3 (by omega)
  change highCarry (53+80*k.val) (rows.getD (53+80*k.val) []) 3 =
    ((rows.getD (53+80*k.val) []).getD 3 0 +
      highCarry (53+80*k.val) (rows.getD (53+80*k.val) []) 4) / 10 at hs
  have all_edges := h
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at all_edges
  have he := (List.all_eq_true.mp all_edges.2) (53+80*k.val)
    (List.mem_range.mpr (by omega))
  have hp := edge_partial_prefix width (53+80*k.val)
    (rows.getD (53+80*k.val) [])
    (rows.getD (((53+80*k.val)+1)%240) []) 4 he
    (by omega) (by decide) hw
  have hc4 : highCarry (53+80*k.val)
      (rows.getD (53+80*k.val) []) 4≤1 := by
    simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact hp.1.1.2
  constructor
  · intro hz
    have hu := high_port_of_history _ _ _ _ hh hz
    constructor
    · omega
    · intro hx
      omega
  · intro hz
    have hu := low_port_of_history _ _ _ _ hh hz
    constructor
    · omega
    · intro hx
      omega

#print axioms caps_high_port_history
#print axioms caps_fourth_obstructions
end W20ScalarT240.OuterThird53Ports
