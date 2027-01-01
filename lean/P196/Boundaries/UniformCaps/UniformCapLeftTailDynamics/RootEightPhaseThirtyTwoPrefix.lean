import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix

/-! Complete SAME-word phase31--36 prefix maps. Actual padding, both
carry scans, reverse guards and every terminal coordinate are retained. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyTwoPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase31_four_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 31) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 0 ∧
      exitCarry A 0=0 ∧ exitCarry A.reverse 0=0 := by
  have he : leftFrame (tableFrame 31) 0 4 8=
      leftFrame (tableFrame 13) 0 4 8 := rfl
  rw [he] at h
  exact PhaseTwelvePrefix.phase13_four_prefix A Z h

def phase32Prefix (U : List Nat) : List Nat :=
  List.zipWith (·+·) (digits U 1++[8+exitCarry U 1])
    ((3+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)

theorem phase32_eight_prefix (U A : List Nat)
    (h : Accept (leftFrame (tableFrame 32) 0 8 16)
      (U++[8,8]) (A++[16,16])) :
    phase32Prefix U=A++[16] := by
  have hU : bounded U := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry U 1≤1 := exit_bound U 1 (by decide) hU
  have hr : exitCarry U.reverse 0≤1 :=
    exit_bound U.reverse 0 (by decide) (by simpa [bounded] using hU)
  have hcq : (8+exitCarry U 1)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hcm : (8+exitCarry U 1)%10=8+exitCarry U 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (U++[8,8]) 1=digits U 1++[8+exitCarry U 1,8] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (U++[8,8]).reverse 0).reverse=
      (digits U.reverse 0).reverse++[8,8] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (U++[8,8]).reverse 0=exitCarry U.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 32).lowIn=1 := rfl
  have hH0 : (tableFrame 32).highLeft0=[3] := rfl
  have hH1 : (tableFrame 32).highLeft1=[4] := rfl
  have hR : (tableFrame 32).highRight0=[] := rfl
  have hTL : (tableFrame 32).targetLeft=[] := rfl
  have hTR : (tableFrame 32).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (U++[8,8]).reverse 0=0 then
        (tableFrame 32).highLeft0 else (tableFrame 32).highLeft1)=
      [3+exitCarry U.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry U.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry U.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (U++[8,8]) 1 0 [8]
      [3+exitCarry U.reverse 0] []=A++[16,16,16] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits U 1++[8+exitCarry U 1]).length=
      ((3+exitCarry U.reverse 0)::(digits U.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [8,8]) (l₂' := [8,8]) hlen
  have hraw : window (U++[8,8]) 1 0 [8]
      [3+exitCarry U.reverse 0] []=phase32Prefix U++[16,16] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase32Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase32Prefix U++[16,16]=(A++[16])++[16,16] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

theorem phase33_sixteen_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 33) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 ∧
      exitCarry A 0=1 ∧ exitCarry A.reverse 1=1 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 0≤1 := exit_bound A 0 (by decide) hA
  have hcq : (16+exitCarry A 0)/10=1 := by omega
  have hcm : (16+exitCarry A 0)%10=6+exitCarry A 0 := by omega
  have hl : (tableFrame 33).lowIn=0 := rfl
  have hH0 : (tableFrame 33).highLeft0=[] := rfl
  have hH1 : (tableFrame 33).highLeft1=[] := rfl
  have hR : (tableFrame 33).highRight0.length=1 := rfl
  have hTL : (tableFrame 33).targetLeft=[] := rfl
  have hTR : (tableFrame 33).targetRight.length=1 := rfl
  have hp0 : (tableFrame 33).prefix0=false := rfl
  have hp1 : (tableFrame 33).prefix1=true := rfl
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
  change
    (N152CarrySeparation.NeutralRunInverse.aligned A 0 1++
      [13+exitCarry A 0]).getLastD 0=(Z++[14]).getLastD 0 at hlast
  simp only [List.getLastD_concat] at hlast
  have hc1 : exitCarry A 0=1 := by omega
  rw [hc1] at hcut
  change N152CarrySeparation.NeutralRunInverse.aligned A 0 1++[14]=
    Z++[14] at hcut
  have hr1 : exitCarry A.reverse 1=1 := by
    have hg : (if exitCarry A.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hrb := exit_bound A.reverse 1 (by decide)
      (by simpa [bounded] using hA)
    have hn : exitCarry A.reverse 1≠0 := by
      intro hz
      simp [hz] at hg
    omega
  exact ⟨(List.append_cancel_right hcut).symm,hc1,hr1⟩

def phase34Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    ((1+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)

theorem phase34_fourteen_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 34) 1 5 10)
      (D++[14,14]) (Z++[10,10])) :
    phase34Prefix D=Z++[10] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 1≤1 :=
    exit_bound D.reverse 1 (by decide) (by simpa [bounded] using hD)
  have hcq : (14+exitCarry D 1)/10=1 := by omega
  have hcm : (14+exitCarry D 1)%10=4+exitCarry D 1 := by omega
  have hlo : digits (D++[14,14]) 1=
      digits D 1++[4+exitCarry D 1,5] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[14,14]).reverse 1).reverse=
      (digits D.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[14,14]).reverse 1=exitCarry D.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 34).lowIn=1 := rfl
  have hH0 : (tableFrame 34).highLeft0=[1] := rfl
  have hH1 : (tableFrame 34).highLeft1=[2] := rfl
  have hR : (tableFrame 34).highRight0=[] := rfl
  have hTL : (tableFrame 34).targetLeft=[] := rfl
  have hTR : (tableFrame 34).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[14,14]).reverse 1=0 then
        (tableFrame 34).highLeft0 else (tableFrame 34).highLeft1)=
      [1+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[14,14]) 1 1 [5]
      [1+exitCarry D.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[4+exitCarry D 1]).length=
      ((1+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (D++[14,14]) 1 1 [5]
      [1+exitCarry D.reverse 1] []=phase34Prefix D++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase34Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase34Prefix D++[10,10]=(Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he


theorem phase35_ten_prefix (E Z : List Nat)
    (h : Accept (leftFrame (tableFrame 35) 1 1 2)
      (E++[10,10]) (Z++[2,2])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned E 0 1 ∧
      exitCarry E 0=1 ∧ exitCarry E.reverse 1=0 := by
  have hE : bounded E := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry E 0≤1 := exit_bound E 0 (by decide) hE
  have hcq : (10+exitCarry E 0)/10=1 := by omega
  have hcm : (10+exitCarry E 0)%10=exitCarry E 0 := by omega
  have hl : (tableFrame 35).lowIn=0 := rfl
  have hH0 : (tableFrame 35).highLeft0=[] := rfl
  have hH1 : (tableFrame 35).highLeft1=[] := rfl
  have hR : (tableFrame 35).highRight0.length=1 := rfl
  have hTL : (tableFrame 35).targetLeft=[] := rfl
  have hTR : (tableFrame 35).targetRight.length=1 := rfl
  have hp0 : (tableFrame 35).prefix0=true := rfl
  have hp1 : (tableFrame 35).prefix1=false := rfl
  have hex : exitCarry (E++[10,10]).reverse 1=exitCarry E.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (E++[10,10]) 0 1 [1] [] [1]=Z++[2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (E++[10,10]) 0 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned E 0 1++
      [exitCarry E 0+1,2,2] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hcq,hcm,List.append_assoc]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned E 0 1++
        [exitCarry E 0+1])++[2,2]=(Z++[2])++[2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hcut := List.append_cancel_right he
  have hlast := congrArg (fun A : List Nat => A.getLastD 0) hcut
  change
    (N152CarrySeparation.NeutralRunInverse.aligned E 0 1++
      [exitCarry E 0+1]).getLastD 0=(Z++[2]).getLastD 0 at hlast
  simp only [List.getLastD_concat] at hlast
  have hc1 : exitCarry E 0=1 := by omega
  rw [hc1] at hcut
  change N152CarrySeparation.NeutralRunInverse.aligned E 0 1++[2]=
    Z++[2] at hcut
  have hr0 : exitCarry E.reverse 1=0 := by
    have hg : (if exitCarry E.reverse 1=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry E.reverse 1=0
    · exact hz
    · simp [hz] at hg
  exact ⟨(List.append_cancel_right hcut).symm,hc1,hr0⟩

theorem phase36_two_prefix (U A : List Nat)
    (h : Accept (leftFrame (tableFrame 36) 0 2 4)
      (U++[2,2]) (A++[4,4])) :
    PhaseEighteenPrefix.phase18Prefix U=A++[4] := by
  have he : leftFrame (tableFrame 36) 0 2 4=
      leftFrame (tableFrame 18) 0 2 4 := rfl
  rw [he] at h
  exact PhaseEighteenPrefix.phase18_two_prefix U A h

#print axioms phase31_four_prefix
#print axioms phase32_eight_prefix
#print axioms phase33_sixteen_prefix
#print axioms phase34_fourteen_prefix
#print axioms phase35_ten_prefix
#print axioms phase36_two_prefix
end UniformCapLeftTailDynamics.PhaseThirtyTwoPrefix
