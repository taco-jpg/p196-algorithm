import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Complete phase16/17 edges after a genuine phase15 moving-head crop.
Both normalization inlets and both terminal collar equations are retained. -/
namespace UniformCapLeftTailDynamics.PhaseSixteenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase16Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 0++[4+exitCarry D 0])
    ((3+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)

theorem phase16_fourteen_prefix (D E : List Nat)
    (h : Accept (leftFrame (tableFrame 16) 1 5 10)
      (D++[14,14,14]) (E++[10,10])) :
    E=phase16Prefix D := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
  have hr : exitCarry D.reverse 1≤1 :=
    exit_bound D.reverse 1 (by decide) (by simpa [bounded] using hD)
  have hcq : (14+exitCarry D 0)/10=1 := by omega
  have hcm : (14+exitCarry D 0)%10=4+exitCarry D 0 := by omega
  have hlo : digits (D++[14,14,14]) 0=
      digits D 0++[4+exitCarry D 0,5,5] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[14,14,14]).reverse 1).reverse=
      (digits D.reverse 1).reverse++[5,5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[14,14,14]).reverse 1=exitCarry D.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 16).lowIn=0 := rfl
  have hH0 : (tableFrame 16).highLeft0=[3] := rfl
  have hH1 : (tableFrame 16).highLeft1=[4] := rfl
  have hR : (tableFrame 16).highRight0=[] := rfl
  have hTL : (tableFrame 16).targetLeft=[] := rfl
  have hTR : (tableFrame 16).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[14,14,14]).reverse 1=0 then
        (tableFrame 16).highLeft0 else (tableFrame 16).highLeft1)=
      [3+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[14,14,14]) 0 1 [5]
      [3+exitCarry D.reverse 1] []=E++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 0++[4+exitCarry D 0]).length=
      ((3+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5,5]) (l₂' := [5,5,5]) hlen
  have hraw : window (D++[14,14,14]) 0 1 [5]
      [3+exitCarry D.reverse 1] []=phase16Prefix D++[10,10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase16Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  exact (List.append_cancel_right (hraw.symm.trans hwnd)).symm

theorem phase17_ten_prefix (E Z : List Nat)
    (h : Accept (leftFrame (tableFrame 17) 1 1 2)
      (E++[10,10]) (Z++[2,2])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned E 1 1 ∧
      exitCarry E 1=1 ∧ exitCarry E.reverse 1=0 := by
  have hE : bounded E := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry E 1≤1 := exit_bound E 1 (by decide) hE
  have hcq : (10+exitCarry E 1)/10=1 := by omega
  have hcm : (10+exitCarry E 1)%10=exitCarry E 1 := by omega
  have hl : (tableFrame 17).lowIn=1 := rfl
  have hH0 : (tableFrame 17).highLeft0=[] := rfl
  have hH1 : (tableFrame 17).highLeft1=[] := rfl
  have hR : (tableFrame 17).highRight0.length=1 := rfl
  have hTL : (tableFrame 17).targetLeft=[] := rfl
  have hTR : (tableFrame 17).targetRight.length=1 := rfl
  have hp0 : (tableFrame 17).prefix0=true := rfl
  have hp1 : (tableFrame 17).prefix1=false := rfl
  have hex : exitCarry (E++[10,10]).reverse 1=exitCarry E.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (E++[10,10]) 1 1 [1] [] [1]=Z++[2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (E++[10,10]) 1 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned E 1 1++
      [exitCarry E 1+1,2,2] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hcq,hcm,List.append_assoc]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1++
        [exitCarry E 1+1])++[2,2]=(Z++[2])++[2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hcut := List.append_cancel_right he
  have hlast := congrArg (fun A : List Nat => A.getLastD 0) hcut
  change
    (N152CarrySeparation.NeutralRunInverse.aligned E 1 1++
      [exitCarry E 1+1]).getLastD 0=(Z++[2]).getLastD 0 at hlast
  simp only [List.getLastD_concat] at hlast
  have hc1 : exitCarry E 1=1 := by omega
  rw [hc1] at hcut
  change N152CarrySeparation.NeutralRunInverse.aligned E 1 1++[2]=
    Z++[2] at hcut
  have hr0 : exitCarry E.reverse 1=0 := by
    have hg : (if exitCarry E.reverse 1=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry E.reverse 1=0
    · exact hz
    · simp [hz] at hg
  exact ⟨(List.append_cancel_right hcut).symm,hc1,hr0⟩

#print axioms phase16_fourteen_prefix
#print axioms phase17_ten_prefix
end UniformCapLeftTailDynamics.PhaseSixteenPrefix
