import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Complete physical phase20--22 maps through the next consumed head. -/
namespace UniformCapLeftTailDynamics.PhaseTwentyPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase20Prefix (U : List Nat) : List Nat :=
  List.zipWith (·+·) (digits U 0++[8+exitCarry U 0])
    ((0+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)

theorem phase20_eight_prefix (U A : List Nat)
    (h : Accept (leftFrame (tableFrame 20) 0 8 16)
      (U++[8,8]) (A++[16,16])) :
    phase20Prefix U=A++[16] := by
  have hU : bounded U := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry U 0≤1 := exit_bound U 0 (by decide) hU
  have hr : exitCarry U.reverse 0≤1 :=
    exit_bound U.reverse 0 (by decide) (by simpa [bounded] using hU)
  have hcq : (8+exitCarry U 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hcm : (8+exitCarry U 0)%10=8+exitCarry U 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (U++[8,8]) 0=digits U 0++[8+exitCarry U 0,8] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (U++[8,8]).reverse 0).reverse=
      (digits U.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (U++[8,8]).reverse 0=exitCarry U.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 20).lowIn=0 := rfl
  have hH0 : (tableFrame 20).highLeft0=[0] := rfl
  have hH1 : (tableFrame 20).highLeft1=[1] := rfl
  have hR : (tableFrame 20).highRight0=[] := rfl
  have hTL : (tableFrame 20).targetLeft=[] := rfl
  have hTR : (tableFrame 20).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (U++[8,8]).reverse 0=0 then
        (tableFrame 20).highLeft0 else (tableFrame 20).highLeft1)=
      [0+exitCarry U.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry U.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry U.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (U++[8,8]) 0 0 [8]
      [0+exitCarry U.reverse 0] []=A++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits U 0++[8+exitCarry U 0]).length=
      ((0+exitCarry U.reverse 0)::(digits U.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (U++[8,8]) 0 0 [8]
      [0+exitCarry U.reverse 0] []=phase20Prefix U++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase20Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase20Prefix U++[16,16]=(A++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

theorem phase21_sixteen_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 21) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 ∧
      exitCarry A 0=1 ∧ exitCarry A.reverse 1=0 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hcq : (16+exitCarry A 0)/10=1 := by omega
  have hcm : (16+exitCarry A 0)%10=6+exitCarry A 0 := by omega
  have hl : (tableFrame 21).lowIn=0 := rfl
  have hH0 : (tableFrame 21).highLeft0=[] := rfl
  have hH1 : (tableFrame 21).highLeft1=[] := rfl
  have hR : (tableFrame 21).highRight0.length=1 := rfl
  have hTL : (tableFrame 21).targetLeft=[] := rfl
  have hTR : (tableFrame 21).targetRight.length=1 := rfl
  have hp0 : (tableFrame 21).prefix0=true := rfl
  have hp1 : (tableFrame 21).prefix1=false := rfl
  have hex : exitCarry (A++[16,16]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (A++[16,16]) 0 1 [7] [] [7]=Z++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw0 : window (A++[16,16]) 0 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
      [(6+exitCarry A 0)+7,14,14] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hcq,hcm,List.append_assoc]
  have hadd : (6+exitCarry A 0)+7=13+exitCarry A 0 := by omega
  have hraw : window (A++[16,16]) 0 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
      [13+exitCarry A 0,14,14] := by
    simpa only [hadd] using hraw0
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
        [13+exitCarry A 0])++[14,14]=(Z++[14])++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hcut := List.append_cancel_right he
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hcut
  simp only [List.getLastD_concat] at hlast
  have hc1 : exitCarry A 0=1 := by omega
  rw [hc1] at hcut
  change N152CarrySeparation.NeutralRunInverse.aligned A 0 1++[14]=
    Z++[14] at hcut
  have hr0 : exitCarry A.reverse 1=0 := by
    have hg : (if exitCarry A.reverse 1=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry A.reverse 1=0
    · exact hz
    · simp [hz] at hg
  exact ⟨(List.append_cancel_right hcut).symm,hc1,hr0⟩

def phase22Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 0++[4+exitCarry D 0])
    ((4+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)

theorem phase22_fourteen_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 22) 1 5 10)
      (D++[14,14]) (Z++[10,10])) :
    phase22Prefix D=10::Z := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
  have hr : exitCarry D.reverse 1≤1 :=
    exit_bound D.reverse 1 (by decide) (by simpa [bounded] using hD)
  have hcq : (14+exitCarry D 0)/10=1 := by omega
  have hcm : (14+exitCarry D 0)%10=4+exitCarry D 0 := by omega
  have hlo : digits (D++[14,14]) 0=
      digits D 0++[4+exitCarry D 0,5] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[14,14]).reverse 1).reverse=
      (digits D.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[14,14]).reverse 1=exitCarry D.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 22).lowIn=0 := rfl
  have hH0 : (tableFrame 22).highLeft0=[4] := rfl
  have hH1 : (tableFrame 22).highLeft1=[5] := rfl
  have hR : (tableFrame 22).highRight0=[] := rfl
  have hTL : (tableFrame 22).targetLeft=[10] := rfl
  have hTR : (tableFrame 22).targetRight.length=0 := rfl
  have hpad :
      (if exitCarry (D++[14,14]).reverse 1=0 then
        (tableFrame 22).highLeft0 else (tableFrame 22).highLeft1)=
      [4+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[14,14]) 0 1 [5]
      [4+exitCarry D.reverse 1] []=(10::Z)++[10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 0++[4+exitCarry D 0]).length=
      ((4+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (D++[14,14]) 0 1 [5]
      [4+exitCarry D.reverse 1] []=phase22Prefix D++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase22Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  exact List.append_cancel_right (hraw.symm.trans hwnd)


#print axioms phase20_eight_prefix
#print axioms phase21_sixteen_prefix
#print axioms phase22_fourteen_prefix
end UniformCapLeftTailDynamics.PhaseTwentyPrefix
