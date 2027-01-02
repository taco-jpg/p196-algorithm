import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Complete actual prefixes in the double-high fifth-six opening.
The phase-four target retains its appended low digit nine. -/
namespace UniformCapLeftTailDynamics.ClosingSixDoubleHigh
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phaseTwoPrefix (A : List Nat) : List Nat :=
  List.zipWith (·+·) (digits A 0++[0])
    ((4+exitCarry A.reverse 1)::(digits A.reverse 1).reverse)

def ninePrefix (P : List Nat) (p : Nat) : List Nat :=
  List.zipWith (·+·) (digits P 0++[9])
    (p::(digits P.reverse 0).reverse)

theorem phase2_nine_nine_prefix (A W : List Nat)
    (hin : exitCarry A 0=1)
    (h : Accept (leftFrame (tableFrame 2) 0 8 16)
      (A++[9,9,13,17,8,17,8,8]) (W++[16,16])) :
    W=phaseTwoPrefix A++[0,4,12,16,16] := by
  have hA : bounded A := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hc : exitCarry A.reverse 1≤1 :=
    exit_bound A.reverse 1 (by decide) (by simpa [bounded] using hA)
  have hlo : digits (A++[9,9,13,17,8,17,8,8]) 0 =
      digits A 0++[0,0,4,8,9,7,9,8] := by
    simp [digits_append,digits,hin]
  have hhi : (digits (A++[9,9,13,17,8,17,8,8]).reverse 0).reverse =
      (digits A.reverse 1).reverse++[0,0,4,7,9,7,8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[9,9,13,17,8,17,8,8]).reverse 0 =
      exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 2).lowIn=0 := rfl
  have hH0 : (tableFrame 2).highLeft0=[4] := rfl
  have hH1 : (tableFrame 2).highLeft1=[5] := rfl
  have hR : (tableFrame 2).highRight0=[] := rfl
  have hTL : (tableFrame 2).targetLeft=[] := rfl
  have hTR : (tableFrame 2).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (A++[9,9,13,17,8,17,8,8]).reverse 0=0 then
        (tableFrame 2).highLeft0 else (tableFrame 2).highLeft1) =
      [4+exitCarry A.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry A.reverse 1=0
    · simp [hz,hH0]
    · have h1 : exitCarry A.reverse 1=1 := by omega
      simp [h1,hH1]
  have hw : window (A++[9,9,13,17,8,17,8,8]) 0 0 [8]
      [4+exitCarry A.reverse 1] []=W++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 0++[0]).length =
      ((4+exitCarry A.reverse 1)::(digits A.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [0,4,8,9,7,9,8,8]) (l₂' := [0,0,4,7,9,7,8,8]) hlen
  have hraw : window (A++[9,9,13,17,8,17,8,8]) 0 0 [8]
      [4+exitCarry A.reverse 1] [] =
      phaseTwoPrefix A++[0,4,12,16,16,16,16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phaseTwoPrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (phaseTwoPrefix A++[0,4,12,16,16])++[16,16,16] =
      W++[16,16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

theorem phase3_zero_four_prefix (C W : List Nat)
    (hin : exitCarry C 1=0)
    (h : Accept (leftFrame (tableFrame 3) 1 7 14)
      (C++[0,4,12,16,16,16,16]) (W++[14,14])) :
    W=N152CarrySeparation.NeutralRunInverse.aligned C 1 0++
      [0,9,5,14,14] ∧ exitCarry C.reverse 0=1 := by
  have hC : bounded C := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hc : exitCarry C.reverse 0≤1 :=
    exit_bound C.reverse 0 (by decide) (by simpa [bounded] using hC)
  have hl : (tableFrame 3).lowIn=1 := rfl
  have hH0 : (tableFrame 3).highLeft0=[] := rfl
  have hH1 : (tableFrame 3).highLeft1=[] := rfl
  have hR : (tableFrame 3).highRight0.length=1 := rfl
  have hTL : (tableFrame 3).targetLeft=[] := rfl
  have hTR : (tableFrame 3).targetRight.length=1 := rfl
  have hp0 : (tableFrame 3).prefix0=false := rfl
  have hp1 : (tableFrame 3).prefix1=true := rfl
  have hex : exitCarry (C++[0,4,12,16,16,16,16]).reverse 1 =
      exitCarry C.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hw : window (C++[0,4,12,16,16,16,16]) 1 1 [7] [] [7] =
      W++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (C++[0,4,12,16,16,16,16]) 1 1 [7] [] [7] =
      N152CarrySeparation.NeutralRunInverse.aligned C 1 0++
        [0,9,5,14,14,14,14,14] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hin]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned C 1 0++
        [0,9,5,14,14])++[14,14,14]=W++[14,14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have hguard : exitCarry C.reverse 0=1 := by
    have hg : (if exitCarry C.reverse 0=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry C.reverse 0≠0 := by
      intro hz
      simp [hz] at hg
    omega
  exact ⟨(List.append_cancel_right he).symm,hguard⟩

theorem phase4_zero_nine_prefix (P W : List Nat)
    (hin : exitCarry P 0=0)
    (h : Accept (leftFrame (tableFrame 4) 1 5 10)
      (P++[9,5,14,14,14,14]) (W++[10,10])) :
    W=ninePrefix P (1+exitCarry P.reverse 0)++[14,10,10] := by
  have hP : bounded P := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hc : exitCarry P.reverse 0≤1 :=
    exit_bound P.reverse 0 (by decide) (by simpa [bounded] using hP)
  have hlo : digits (P++[9,5,14,14,14,14]) 0 =
      digits P 0++[9,5,4,5,5,5] := by
    simp [digits_append,digits,hin]
  have hhi : (digits (P++[9,5,14,14,14,14]).reverse 1).reverse =
      (digits P.reverse 0).reverse++[9,6,5,5,5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (P++[9,5,14,14,14,14]).reverse 1 =
      exitCarry P.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 4).lowIn=0 := rfl
  have hH0 : (tableFrame 4).highLeft0=[1] := rfl
  have hH1 : (tableFrame 4).highLeft1=[2] := rfl
  have hR : (tableFrame 4).highRight0=[] := rfl
  have hTL : (tableFrame 4).targetLeft=[] := rfl
  have hTR : (tableFrame 4).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (P++[9,5,14,14,14,14]).reverse 1=0 then
        (tableFrame 4).highLeft0 else (tableFrame 4).highLeft1) =
      [1+exitCarry P.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry P.reverse 0=0
    · simp [hz,hH0]
    · have h1 : exitCarry P.reverse 0=1 := by omega
      simp [h1,hH1]
  have hw : window (P++[9,5,14,14,14,14]) 0 1 [5]
      [1+exitCarry P.reverse 0] []=W++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits P 0++[9]).length =
      ((1+exitCarry P.reverse 0)::(digits P.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,4,5,5,5,5]) (l₂' := [9,6,5,5,5,5]) hlen
  have hraw : window (P++[9,5,14,14,14,14]) 0 1 [5]
      [1+exitCarry P.reverse 0] [] =
      ninePrefix P (1+exitCarry P.reverse 0)++[14,10,10,10,10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [ninePrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he :
      (ninePrefix P (1+exitCarry P.reverse 0)++[14,10,10])++[10,10,10] =
      W++[10,10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

#print axioms phase2_nine_nine_prefix
#print axioms phase3_zero_four_prefix
#print axioms phase4_zero_nine_prefix
end UniformCapLeftTailDynamics.ClosingSixDoubleHigh
