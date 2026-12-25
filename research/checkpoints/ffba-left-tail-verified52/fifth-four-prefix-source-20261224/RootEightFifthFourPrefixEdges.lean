import P196.UniformCapGluing.Core
import P196.N152CarrySeparation.NeutralRunInverse

/-! The actual phase-three and phase-four whole-prefix maps for the
fifth-four branch. Both prefix scans and every physical border are kept. -/
namespace UniformCapLeftTailDynamics.FifthFourPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase4Prefix (C : List Nat) (v : Nat) : List Nat :=
  List.zipWith (·+·) (digits C 0++[(v+exitCarry C 0)%10])
    ((1+exitCarry C.reverse ((v+1)/10))::
      (digits C.reverse ((v+1)/10)).reverse)

private theorem carry_bit (v a : Nat) (hv : v≤18) (ha : a≤1) :
    (v+a)/10≤1 := by omega

private theorem nine_high (v : Nat) (hlo : 9≤v) (hhi : v≤18) :
    (v+1)/10=1 := by omega

private theorem fourteen_normalization (q : Nat) (hq : q≤1) :
    (14+q)%10=4+q ∧ (14+q)/10=1 := by omega

/-- The real outlet across v is one. The reverse scan also enters the
same prefix P at one; the physical phase-three guard fixes its exit. -/
theorem phase3_sixteen_prefix (P W : List Nat) (v : Nat)
    (hvlo : 9≤v) (hvhi : v≤18)
    (hout : (v+exitCarry P 1)/10=1)
    (h : Accept (leftFrame (tableFrame 3) 1 7 14)
      (P++[v,16,16,16,16,16]) (W++[14,14])) :
    W=N152CarrySeparation.NeutralRunInverse.aligned P 1 1++
      [(v+exitCarry P 1)%10+(v+1)%10,14,14,14] ∧
    exitCarry P.reverse 1=1 := by
  have hP : bounded P := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hc : exitCarry P.reverse 1≤1 :=
    exit_bound P.reverse 1 (by decide) (by simpa [bounded] using hP)
  have hhigh := nine_high v hvlo hvhi
  have hl : (tableFrame 3).lowIn=1 := rfl
  have hH0 : (tableFrame 3).highLeft0=[] := rfl
  have hH1 : (tableFrame 3).highLeft1=[] := rfl
  have hR : (tableFrame 3).highRight0.length=1 := rfl
  have hTL : (tableFrame 3).targetLeft=[] := rfl
  have hTR : (tableFrame 3).targetRight.length=1 := rfl
  have hp0 : (tableFrame 3).prefix0=false := rfl
  have hp1 : (tableFrame 3).prefix1=true := rfl
  have hex : exitCarry (P++[v,16,16,16,16,16]).reverse 1 =
      exitCarry P.reverse 1 := by
    simp [List.reverse_append,exitCarry,hhigh]
  have hw : window (P++[v,16,16,16,16,16]) 1 1 [7] [] [7]=
      W++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (P++[v,16,16,16,16,16]) 1 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned P 1 1++
        [(v+exitCarry P 1)%10+(v+1)%10,14,14,14,14,14,14] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hout,hhigh]
  have he : (N152CarrySeparation.NeutralRunInverse.aligned P 1 1++
      [(v+exitCarry P 1)%10+(v+1)%10,14,14,14])++[14,14,14]=
      W++[14,14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have hguard : exitCarry P.reverse 1=1 := by
    have hg : (if exitCarry P.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry P.reverse 1≠0 := by
      intro hz
      simp [hz] at hg
    exact Nat.le_antisymm hc (Nat.pos_of_ne_zero hn)
  exact ⟨(List.append_cancel_right he).symm,hguard⟩

/-- The phase-four map keeps its genuine reverse inlet (v+1)/10,
its selected pad, and the final low digit from the same C. -/
theorem phase4_fourteen_prefix (C W : List Nat) (v : Nat)
    (hv : v≤18)
    (h : Accept (leftFrame (tableFrame 4) 1 5 10)
      (C++[v,14,14,14,14,14]) (W++[10,10])) :
    W=phase4Prefix C v++
      [4+(v+exitCarry C 0)/10+(v+1)%10,10,10] := by
  have hC : bounded C := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have ha : exitCarry C 0≤1 := exit_bound C 0 (by decide) hC
  have hq : (v+exitCarry C 0)/10≤1 := carry_bit v (exitCarry C 0) hv ha
  have hh : (v+1)/10≤1 := carry_bit v 1 hv (by decide)
  have hc : exitCarry C.reverse ((v+1)/10)≤1 :=
    exit_bound C.reverse ((v+1)/10) hh (by simpa [bounded] using hC)
  have hn := fourteen_normalization ((v+exitCarry C 0)/10) hq
  have hlo : digits (C++[v,14,14,14,14,14]) 0 =
      digits C 0++[(v+exitCarry C 0)%10,
        4+(v+exitCarry C 0)/10,5,5,5,5] := by
    simp [digits_append,digits,hn.1,hn.2]
  have hhi : (digits (C++[v,14,14,14,14,14]).reverse 1).reverse =
      (digits C.reverse ((v+1)/10)).reverse++[(v+1)%10,5,5,5,5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (C++[v,14,14,14,14,14]).reverse 1 =
      exitCarry C.reverse ((v+1)/10) := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 4).lowIn=0 := rfl
  have hH0 : (tableFrame 4).highLeft0=[1] := rfl
  have hH1 : (tableFrame 4).highLeft1=[2] := rfl
  have hR : (tableFrame 4).highRight0=[] := rfl
  have hTL : (tableFrame 4).targetLeft=[] := rfl
  have hTR : (tableFrame 4).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (C++[v,14,14,14,14,14]).reverse 1=0 then
        (tableFrame 4).highLeft0 else (tableFrame 4).highLeft1) =
      [1+exitCarry C.reverse ((v+1)/10)] := by
    rw [hex]
    by_cases hz : exitCarry C.reverse ((v+1)/10)=0
    · simp [hz,hH0]
    · have h1 : exitCarry C.reverse ((v+1)/10)=1 :=
        Nat.le_antisymm hc (Nat.pos_of_ne_zero hz)
      simp [h1,hH1]
  have hw : window (C++[v,14,14,14,14,14]) 0 1 [5]
      [1+exitCarry C.reverse ((v+1)/10)] []=W++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits C 0++[(v+exitCarry C 0)%10]).length =
      ((1+exitCarry C.reverse ((v+1)/10))::
        (digits C.reverse ((v+1)/10)).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4+(v+exitCarry C 0)/10,5,5,5,5,5])
    (l₂' := [(v+1)%10,5,5,5,5,5]) hlen
  have hraw : window (C++[v,14,14,14,14,14]) 0 1 [5]
      [1+exitCarry C.reverse ((v+1)/10)] [] =
      phase4Prefix C v++[4+(v+exitCarry C 0)/10+(v+1)%10,10,10,10,10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase4Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (phase4Prefix C v++
      [4+(v+exitCarry C 0)/10+(v+1)%10,10,10])++[10,10,10]=
      W++[10,10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

#print axioms phase3_sixteen_prefix
#print axioms phase4_fourteen_prefix
end UniformCapLeftTailDynamics.FifthFourPrefix

