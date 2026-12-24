import P196.W20ScalarT240.OuterFourth53Finite
import P196.W20ScalarT240.OuterThird53Ports
import P196.W20ScalarT240.OuterJoint53To61
import P196.W20ScalarT240.PrefixPhysical

/-! UNCOMPILED original-caps consumer. The fourth coefficient is transported
through the SAME actual rows53,54,55; all three depth4 inlets are actual
normalization exits. The imported depth3 history retains the original four
edges, middle prefixes and second57 domain. No constructor mask is assumed. -/
namespace W20ScalarT240.OuterFourth53
open ExceptionalPrefix
open JointChargeSupport (highCarry)
open OuterThird51 (prefixNext)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/- These two normalization proof bodies are the unchanged private helpers
from JointPhysical. They are exposed locally because the original declarations
are private; they carry no new-result credit. -/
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

private theorem take_four (Q : List Nat) (h : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  cases Q with
  | nil => simp at h
  | cons a Q =>
      cases Q with
      | nil => simp at h
      | cons b Q =>
          cases Q with
          | nil => simp at h
          | cons c Q =>
              cases Q with
              | nil => simp at h
              | cons d Q => rfl

private theorem carry_bound (t c : Nat) (src dst : List Nat)
    (h : partialEdgeB t src dst c=true) : c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2

private theorem next_of_edge (t c : Nat) (src dst : List Nat)
    (h : partialEdgeB t src dst c=true) : prefixNext t src c=dst := by
  by_cases hm : advance t=1
  · simp only [partialEdgeB,hm,↓reduceIte,Bool.and_eq_true,
      decide_eq_true_eq] at h
    simpa only [prefixNext,hm,↓reduceIte] using h.2.2
  · simp only [partialEdgeB,hm,↓reduceIte,Bool.and_eq_true,
      decide_eq_true_eq] at h
    simpa only [prefixNext,hm,↓reduceIte] using h.2

/-- A coherent actual extension obstruction for third53=6 or16, including
the precise actual inward bits at retained boundary values. -/
theorem caps_six_fourth_domain (width : Nat) (rows : List (List Nat))
    (hw : 4≤width) (h : capsB width rows=true) (k : Fin 3) (beta : Fin 2)
    (hz : (rows.getD (53+80*k.val) []).getD 2 0=6+10*beta.val) :
    let x := (rows.getD (53+80*k.val) []).getD 3 0
    let a := highCarry (53+80*k.val) (rows.getD (53+80*k.val) []) 4
    let c := highCarry (55+80*k.val) (rows.getD (55+80*k.val) []) 4
    SixFourth beta.val x ∧ BoundaryBits beta.val x a c := by
  dsimp only
  have hk := k.isLt
  have edges : ∀ s : Nat, s<240 →
      edgeB width s (rows.getD s [])
        (rows.getD ((s+1)%240) [])=true := by
    have hh := h
    simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
    intro s hs
    exact (List.all_eq_true.mp hh.2) s (List.mem_range.mpr hs)
  have next_edge (s : Nat) (hs : s+1<240) :
      edgeB width s (rows.getD s []) (rows.getD (s+1) [])=true := by
    simpa only [Nat.mod_eq_of_lt hs] using edges s (by omega)
  have prefix_edge (s : Nat) (hs : s+1<240) :
      partialEdgeB s ((rows.getD s []).take 4)
        ((rows.getD (s+1) []).take (4-advance s))
        (highCarry s (rows.getD s []) 4)=true := by
    exact edge_partial_prefix width s (rows.getD s [])
      (rows.getD (s+1) []) 4 (next_edge s hs) (by omega) (by decide) hw
  have next_time (b : Nat) : (b+80*k.val)+1=(b+1)+80*k.val := by omega
  have hlen (s : Nat) (hs : s<240) : (rows.getD s []).length=width :=
    (caps_head_data width rows h s hs).source_length
  have hhead : (rows.getD (53+80*k.val) []).getD 0 0=12 := by
    have h80 : (53+80*k.val)%80=53 := by omega
    have h8 : (53+80*k.val)%8=5 := by omega
    have hcut : cut (53+80*k.val)%20=14 := by unfold cut; omega
    have hd := caps_head_domain width rows h (53+80*k.val) (by omega)
    simpa [headDomain,h80,leftRow,h8,hcut,leftRows,headDigit] using hd
  have hy : (rows.getD (53+80*k.val) []).getD 1 0=10+4*beta.val := by
    have hp := OuterJoint53To61.caps_pair_domain width rows (by omega) h k
    simp only [OuterJoint53To61.JointPair,OuterJoint53To61.third10,
      OuterJoint53To61.third14,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at hp
    have hb := beta.isLt
    omega
  let x : Nat := (rows.getD (53+80*k.val) []).getD 3 0
  let a : Nat := highCarry (53+80*k.val) (rows.getD (53+80*k.val) []) 4
  let b : Nat := highCarry (54+80*k.val) (rows.getD (54+80*k.val) []) 4
  let c : Nat := highCarry (55+80*k.val) (rows.getD (55+80*k.val) []) 4
  let p1 : List Nat := (rows.getD (54+80*k.val) []).take 4
  let p2 : List Nat := (rows.getD (55+80*k.val) []).take 4
  have hprefix : (rows.getD (53+80*k.val) []).take 4=
      [12,10+4*beta.val,6+10*beta.val,x] := by
    rw [take_four _ (by have := hlen (53+80*k.val) (by omega); omega)]
    rw [hhead,hy,hz]
  have hb0 : (rows.getD (53+80*k.val) []).all
      (fun q => decide (q≤18))=true := by
    have he := edges (53+80*k.val) (by omega)
    simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at he
    rcases he with ⟨⟨⟨⟨⟨⟨⟨_hw,_hs⟩,_hd⟩,hb⟩,_hdb⟩,_hlo⟩,_hhi⟩,_hout⟩
    exact hb
  have hx : x≤18 := by
    have hm : x∈(rows.getD (53+80*k.val) []).take 4 := by
      rw [hprefix]
      simp
    exact of_decide_eq_true
      ((List.all_eq_true.mp hb0) x (List.mem_of_mem_take hm))
  have hports :
      highCarry (53+80*k.val) (rows.getD (53+80*k.val) []) 3=1 ∧
      highCarry (55+80*k.val) (rows.getD (55+80*k.val) []) 3=1 := by
    have hp := OuterThird53Ports.caps_high_port_history width rows (by omega) h k
    rw [hz] at hp
    unfold OuterThird53Ports.CarryHistory at hp
    have hb := beta.isLt
    omega
  have hs0 := high_step (53+80*k.val) (rows.getD (53+80*k.val) []) 3
    (by have := hlen (53+80*k.val) (by omega); omega)
  have hu : (x+a)/10=1 := by
    change ((rows.getD (53+80*k.val) []).getD 3 0+
      highCarry (53+80*k.val) (rows.getD (53+80*k.val) []) 4)/10=1
    rw [← hs0]
    exact hports.1
  have adv0 : advance (53+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have adv1 : advance (54+80*k.val)=0 := by
    unfold advance
    split <;> omega
  have e0 : partialEdgeB (53+80*k.val)
      [12,10+4*beta.val,6+10*beta.val,x] p1 a=true := by
    have hp := prefix_edge (53+80*k.val) (by omega)
    simpa only [adv0,Nat.sub_zero,next_time 53,p1,a,hprefix] using hp
  have e1 : partialEdgeB (54+80*k.val) p1 p2 b=true := by
    have hp := prefix_edge (54+80*k.val) (by omega)
    simpa only [adv1,Nat.sub_zero,next_time 54,p1,p2,b] using hp
  have e2 := prefix_edge (55+80*k.val) (by omega)
  have ha : a≤1 := carry_bound _ _ _ _ e0
  have hb : b≤1 := carry_bound _ _ _ _ e1
  have hc : c≤1 := carry_bound _ _ _ _ e2
  have hp2 : p2=[7,6,6,next55 beta.val x a b] := by
    have hf := two_prefix_formula k beta x a b hx ha hb hu
    unfold twoPrefix at hf
    rw [next_of_edge _ _ _ _ e0,next_of_edge _ _ _ _ e1] at hf
    exact hf
  have hx55 : (rows.getD (55+80*k.val) []).getD 3 0=
      next55 beta.val x a b := by
    have hh := congrArg (fun Q : List Nat => Q.getD 3 0) hp2
    simpa only [p2,List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 3<4)] using hh
  have hs2 := high_step (55+80*k.val) (rows.getD (55+80*k.val) []) 3
    (by have := hlen (55+80*k.val) (by omega); omega)
  have hv : (next55 beta.val x a b+c)/10=1 := by
    rw [hx55] at hs2
    change highCarry (55+80*k.val) (rows.getD (55+80*k.val) []) 3=
      (next55 beta.val x a b+c)/10 at hs2
    rw [← hs2]
    exact hports.2
  exact six_fourth_arithmetic beta x a b c hx ha hb hc hu hv

#print axioms caps_six_fourth_domain
end W20ScalarT240.OuterFourth53
