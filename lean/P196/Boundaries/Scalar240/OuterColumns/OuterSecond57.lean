import P196.Boundaries.Scalar240.OuterColumns.OuterThird49
import P196.Boundaries.Scalar240.PrefixWindows.PrefixPhysical
import P196.Boundaries.Scalar240.OuterColumns.HeadDomains

/-!
DRAFT, NOT COMPILED. Distinct four-edge phase57 window.
Base: cc760e060228f5e24a70ed529f7098fd2b67f00a.
The accepted OuterThird49.prefixChainB is reused unchanged.
The local chain adapter below is the same elementary interface as the
private helper in that module; it is not a new mathematical result.
Actual source and target rows, high exits, moving crop, and head domains
are retained. No actual cap witness or period-80 equality is asserted.
-/
namespace W20ScalarT240.OuterSecond57
open ExceptionalPrefix
open OuterThird51 (prefixNext)
open OuterThird49 (prefixChainB)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem checked57 : ∀ y : Fin 19,
    prefixChainB 4 57 [8,y.val]=true →
      y.val=2 ∨ y.val=7 ∨ y.val=9 := by
  decide +kernel

private theorem checked137 : ∀ y : Fin 19,
    prefixChainB 4 137 [8,y.val]=true →
      y.val=2 ∨ y.val=7 ∨ y.val=9 := by
  decide +kernel

private theorem checked217 : ∀ y : Fin 19,
    prefixChainB 4 217 [8,y.val]=true →
      y.val=2 ∨ y.val=7 ∨ y.val=9 := by
  decide +kernel

theorem second_of_chain (k : Fin 3) (y : Nat) (hy : y≤18)
    (h : prefixChainB 4 (57+80*k.val) [8,y]=true) :
    y=2 ∨ y=7 ∨ y=9 := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact checked57 ⟨y,by omega⟩ h
  · exact checked137 ⟨y,by omega⟩ h
  · exact checked217 ⟨y,by omega⟩ h

private theorem step (n a b c : Nat) (src dst : List Nat)
    (h : partialEdgeB (a+b) src dst c=true)
    (g : dst.getD 0 0 ∈ headDomain (a+1+b))
    (hn : prefixChainB n (a+1+b) dst=true) :
    prefixChainB (n+1) (a+b) src=true := by
  have hc : c≤1 := by
    have hh := h
    simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.1.2
  have he : prefixNext (a+b) src c=dst := by
    by_cases hm : advance (a+b)=1
    · have hh := h
      simp only [partialEdgeB, hm, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hh
      simpa only [prefixNext, hm, ↓reduceIte] using hh.2.2
    · have hh := h
      simp only [partialEdgeB, hm, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hh
      simpa only [prefixNext, hm, ↓reduceIte] using hh.2
  have hc_cases : c=0 ∨ c=1 := by omega
  simp only [prefixChainB]
  apply List.any_eq_true.mpr
  refine ⟨c, ?_, ?_⟩
  · rcases hc_cases with rfl | rfl <;> simp
  · rw [he]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨h,?_⟩,?_⟩
    · simpa only [Nat.add_right_comm a b 1] using g
    · simpa only [Nat.add_right_comm a b 1] using hn

theorem second_of_four_edges (k : Fin 3) (y : Nat) (hy : y≤18)
    (p1 p2 p3 p4 : List Nat) (c0 c1 c2 c3 : Nat)
    (h0 : partialEdgeB (57+80*k.val) [8,y] p1 c0=true)
    (h1 : partialEdgeB (58+80*k.val) p1 p2 c1=true)
    (h2 : partialEdgeB (59+80*k.val) p2 p3 c2=true)
    (h3 : partialEdgeB (60+80*k.val) p3 p4 c3=true)
    (g1 : p1.getD 0 0∈headDomain (58+80*k.val))
    (g2 : p2.getD 0 0∈headDomain (59+80*k.val))
    (g3 : p3.getD 0 0∈headDomain (60+80*k.val))
    (g4 : p4.getD 0 0∈headDomain (61+80*k.val)) :
    y=2 ∨ y=7 ∨ y=9 := by
  have s3 := step 0 60 (80*k.val) c3 p3 p4 h3 g4 rfl
  have s2 := step 1 59 (80*k.val) c2 p2 p3 h2 g3 s3
  have s1 := step 2 58 (80*k.val) c1 p1 p2 h1 g2 s2
  have s0 := step 3 57 (80*k.val) c0 [8,y] p1 h0 g1 s1
  exact second_of_chain k y hy s0

theorem caps_outer_second57 (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (k : Fin 3) :
    let y := (rows.getD (57+80*k.val) []).getD 1 0
    y=2 ∨ y=7 ∨ y=9 := by
  dsimp only
  have hk := k.isLt
  have edges : ∀ s : Nat, s<240 →
      edgeB width s (rows.getD s [])
        (rows.getD ((s+1)%240) [])=true := by
    have hh := h
    simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
    intro s hs
    exact (List.all_eq_true.mp hh.2) s (List.mem_range.mpr hs)
  have prefix_edge (s n : Nat) (hs : s+1<240)
      (hn : 0<n) (hnw : n≤width) :
      partialEdgeB s ((rows.getD s []).take n)
        ((rows.getD (s+1) []).take (n-advance s))
        (norm ((rows.getD s []).drop n).reverse (scalarCarry s)).2=true := by
    have he : edgeB width s (rows.getD s []) (rows.getD (s+1) [])=true := by
      simpa only [Nat.mod_eq_of_lt hs] using edges s (by omega)
    exact edge_partial_prefix width s (rows.getD s [])
      (rows.getD (s+1) []) n he (by omega) hn hnw
  have head_prefix (s n : Nat) (hs : s<240) (hn : 0<n) :
      ((rows.getD s []).take n).getD 0 0∈headDomain s := by
    simpa only [headDigit, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hn] using caps_head_domain width rows h s hs
  have next_time (b : Nat) : (b+80*k.val)+1=(b+1)+80*k.val := by omega
  have hhead : (rows.getD (57+80*k.val) []).getD 0 0=8 := by
    have h80 : (57+80*k.val)%80=57 := by omega
    have h8 : (57+80*k.val)%8=1 := by omega
    have hcut : cut (57+80*k.val)%20=15 := by
      unfold cut
      omega
    have hd := caps_head_domain width rows h (57+80*k.val) (by omega)
    simpa [headDomain,h80,leftRow,h8,hcut,leftRows,headDigit] using hd
  have hlen : (rows.getD (57+80*k.val) []).length=width :=
    (caps_head_data width rows h (57+80*k.val) (by omega)).source_length
  have hb0 : (rows.getD (57+80*k.val) []).all
      (fun x => decide (x≤18))=true := by
    have he := edges (57+80*k.val) (by omega)
    simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨_hw, _hs⟩, _hd⟩, hb⟩, _hdb⟩, _hlo⟩, _hhi⟩, _hout⟩
    exact hb
  let y := (rows.getD (57+80*k.val) []).getD 1 0
  have hyhp : y≤18 ∧ (rows.getD (57+80*k.val) []).take 2=[8,y] := by
    cases hrow : rows.getD (57+80*k.val) [] with
    | nil =>
      simp only [hrow,List.length_nil] at hlen
      omega
    | cons a xs =>
      cases xs with
      | nil =>
        simp only [hrow,List.length_cons,List.length_nil] at hlen
        omega
      | cons b ys =>
        have ha : a=8 := by
          have hh := hhead
          rw [hrow] at hh
          exact hh
        have hb : b≤18 := by
          have hh := hb0
          rw [hrow] at hh
          exact of_decide_eq_true ((List.all_eq_true.mp hh) b (by simp))
        have hyb : y=b := by
          exact congrArg (fun q : List Nat => q.getD 1 0) hrow
        constructor
        · rw [hyb]
          exact hb
        · simp [ha,hyb]
  let p1 := (rows.getD (58+80*k.val) []).take 2
  let p2 := (rows.getD (59+80*k.val) []).take 2
  let p3 := (rows.getD (60+80*k.val) []).take 2
  let p4 := (rows.getD (61+80*k.val) []).take 1
  let c0 := (norm ((rows.getD (57+80*k.val) []).drop 2).reverse
      (scalarCarry (57+80*k.val))).2
  let c1 := (norm ((rows.getD (58+80*k.val) []).drop 2).reverse
      (scalarCarry (58+80*k.val))).2
  let c2 := (norm ((rows.getD (59+80*k.val) []).drop 2).reverse
      (scalarCarry (59+80*k.val))).2
  let c3 := (norm ((rows.getD (60+80*k.val) []).drop 2).reverse
      (scalarCarry (60+80*k.val))).2
  have a0 : advance (57+80*k.val)=0 := by unfold advance; split <;> omega
  have a1 : advance (58+80*k.val)=0 := by unfold advance; split <;> omega
  have a2 : advance (59+80*k.val)=0 := by unfold advance; split <;> omega
  have a3 : advance (60+80*k.val)=1 := by unfold advance; split <;> omega
  have e0 : partialEdgeB (57+80*k.val) [8,y] p1 c0=true := by
    have hp := prefix_edge (57+80*k.val) 2 (by omega) (by decide) hw
    simpa only [a0,Nat.sub_zero,next_time 57,p1,c0,hyhp.2] using hp
  have e1 : partialEdgeB (58+80*k.val) p1 p2 c1=true := by
    have hp := prefix_edge (58+80*k.val) 2 (by omega) (by decide) hw
    simpa only [a1,Nat.sub_zero,next_time 58,p1,p2,c1] using hp
  have e2 : partialEdgeB (59+80*k.val) p2 p3 c2=true := by
    have hp := prefix_edge (59+80*k.val) 2 (by omega) (by decide) hw
    simpa only [a2,Nat.sub_zero,next_time 59,p2,p3,c2] using hp
  have e3 : partialEdgeB (60+80*k.val) p3 p4 c3=true := by
    have hp := prefix_edge (60+80*k.val) 2 (by omega) (by decide) hw
    simpa only [a3,next_time 60,p3,p4,c3] using hp
  exact second_of_four_edges k y hyhp.1 p1 p2 p3 p4 c0 c1 c2 c3 e0 e1 e2 e3
    (head_prefix (58+80*k.val) 2 (by omega) (by decide))
    (head_prefix (59+80*k.val) 2 (by omega) (by decide))
    (head_prefix (60+80*k.val) 2 (by omega) (by decide))
    (head_prefix (61+80*k.val) 1 (by omega) (by decide))

#print axioms second_of_chain
#print axioms second_of_four_edges
#print axioms caps_outer_second57
end W20ScalarT240.OuterSecond57
