import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Complete physical phase27--30 maps. The phase30 consumed head6 and
the phase29 actual reverse-one guard are retained. -/
namespace UniformCapLeftTailDynamics.PhaseTwentyEightPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase27_sixteen_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 27) 1 7 14)
      (A++[16,16]) (Z++[14,14])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 ∧
      exitCarry A 1=1 ∧ exitCarry A.reverse 1=0 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hcq : (16+exitCarry A 1)/10=1 := by omega
  have hcm : (16+exitCarry A 1)%10=6+exitCarry A 1 := by omega
  have hl : (tableFrame 27).lowIn=1 := rfl
  have hH0 : (tableFrame 27).highLeft0=[] := rfl
  have hH1 : (tableFrame 27).highLeft1=[] := rfl
  have hR : (tableFrame 27).highRight0.length=1 := rfl
  have hTL : (tableFrame 27).targetLeft=[] := rfl
  have hTR : (tableFrame 27).targetRight.length=1 := rfl
  have hp0 : (tableFrame 27).prefix0=true := rfl
  have hp1 : (tableFrame 27).prefix1=false := rfl
  have hex : exitCarry (A++[16,16]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (A++[16,16]) 1 1 [7] [] [7]=Z++[14,14,14] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw0 : window (A++[16,16]) 1 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned A 1 1++
      [(6+exitCarry A 1)+7,14,14] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hcq,hcm,List.append_assoc]
  have hadd : (6+exitCarry A 1)+7=13+exitCarry A 1 := by omega
  have hraw : window (A++[16,16]) 1 1 [7] [] [7]=
      N152CarrySeparation.NeutralRunInverse.aligned A 1 1++
      [13+exitCarry A 1,14,14] := by
    simpa only [hadd] using hraw0
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1++
        [13+exitCarry A 1])++[14,14]=(Z++[14])++[14,14] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hcut := List.append_cancel_right he
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hcut
  simp only [List.getLastD_concat] at hlast
  have hc1 : exitCarry A 1=1 := by omega
  rw [hc1] at hcut
  change N152CarrySeparation.NeutralRunInverse.aligned A 1 1++[14]=
    Z++[14] at hcut
  have hr0 : exitCarry A.reverse 1=0 := by
    have hg : (if exitCarry A.reverse 1=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry A.reverse 1=0
    · exact hz
    · simp [hz] at hg
  exact ⟨(List.append_cancel_right hcut).symm,hc1,hr0⟩

def phase28Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 0++[4+exitCarry D 0])
    ((7+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)

theorem phase28_fourteen_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 28) 1 5 10)
      (D++[14,14]) (Z++[10,10])) :
    phase28Prefix D=Z++[10] := by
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
  have hl : (tableFrame 28).lowIn=0 := rfl
  have hH0 : (tableFrame 28).highLeft0=[7] := rfl
  have hH1 : (tableFrame 28).highLeft1=[8] := rfl
  have hR : (tableFrame 28).highRight0=[] := rfl
  have hTL : (tableFrame 28).targetLeft=[] := rfl
  have hTR : (tableFrame 28).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[14,14]).reverse 1=0 then
        (tableFrame 28).highLeft0 else (tableFrame 28).highLeft1)=
      [7+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[14,14]) 0 1 [5]
      [7+exitCarry D.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 0++[4+exitCarry D 0]).length=
      ((7+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (D++[14,14]) 0 1 [5]
      [7+exitCarry D.reverse 1] []=phase28Prefix D++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase28Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase28Prefix D++[10,10]=(Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he


theorem phase29_ten_prefix (E Z : List Nat)
    (h : Accept (leftFrame (tableFrame 29) 1 1 2)
      (E++[10,10]) (Z++[2,2])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned E 0 1 ∧
      exitCarry E 0=1 ∧ exitCarry E.reverse 1=1 := by
  have hE : bounded E := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry E 0≤1 := exit_bound E 0 (by decide) hE
  have hcq : (10+exitCarry E 0)/10=1 := by omega
  have hcm : (10+exitCarry E 0)%10=exitCarry E 0 := by omega
  have hl : (tableFrame 29).lowIn=0 := rfl
  have hH0 : (tableFrame 29).highLeft0=[] := rfl
  have hH1 : (tableFrame 29).highLeft1=[] := rfl
  have hR : (tableFrame 29).highRight0.length=1 := rfl
  have hTL : (tableFrame 29).targetLeft=[] := rfl
  have hTR : (tableFrame 29).targetRight.length=1 := rfl
  have hp0 : (tableFrame 29).prefix0=false := rfl
  have hp1 : (tableFrame 29).prefix1=true := rfl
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
  have hr1 : exitCarry E.reverse 1=1 := by
    have hg : (if exitCarry E.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hrb := exit_bound E.reverse 1 (by decide)
      (by simpa [bounded] using hE)
    have hn : exitCarry E.reverse 1≠0 := by
      intro hz
      simp [hz] at hg
    omega
  exact ⟨(List.append_cancel_right hcut).symm,hc1,hr1⟩

def phase30Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
    ((5+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

theorem phase30_two_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 30) 0 2 4)
      (D++[2,2]) (Z++[4,4])) :
    phase30Prefix D=6::Z := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 :=
    exit_bound D.reverse 0 (by decide) (by simpa [bounded] using hD)
  have hcq : (2+exitCarry D 1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hcm : (2+exitCarry D 1)%10=2+exitCarry D 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (D++[2,2]) 1=digits D 1++[2+exitCarry D 1,2] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[2,2]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[2,2]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 30).lowIn=1 := rfl
  have hH0 : (tableFrame 30).highLeft0=[5] := rfl
  have hH1 : (tableFrame 30).highLeft1=[6] := rfl
  have hR : (tableFrame 30).highRight0=[] := rfl
  have hTL : (tableFrame 30).targetLeft=[6] := rfl
  have hTR : (tableFrame 30).targetRight.length=0 := rfl
  have hpad :
      (if exitCarry (D++[2,2]).reverse 0=0 then
        (tableFrame 30).highLeft0 else (tableFrame 30).highLeft1)=
      [5+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[2,2]) 1 0 [2]
      [5+exitCarry D.reverse 0] []=(6::Z)++[4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[2+exitCarry D 1]).length=
      ((5+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (D++[2,2]) 1 0 [2]
      [5+exitCarry D.reverse 0] []=phase30Prefix D++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase30Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  exact List.append_cancel_right (hraw.symm.trans hwnd)


#print axioms phase27_sixteen_prefix
#print axioms phase28_fourteen_prefix
#print axioms phase29_ten_prefix
#print axioms phase30_two_prefix
end UniformCapLeftTailDynamics.PhaseTwentyEightPrefix
