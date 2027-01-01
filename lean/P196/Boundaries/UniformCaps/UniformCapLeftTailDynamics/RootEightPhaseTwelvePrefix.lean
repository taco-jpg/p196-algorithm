import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Complete physical phase12/13 prefix transport. The phase13 forward
exit is fixed by the original two collar cells, and its reverse exit is
fixed by the original physical prefix guard. -/
namespace UniformCapLeftTailDynamics.PhaseTwelvePrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase12Prefix (U : List Nat) : List Nat :=
  List.zipWith (·+·) (digits U 0++[2+exitCarry U 0])
    ((2+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)

theorem phase12_two_prefix (U Z : List Nat)
    (h : Accept (leftFrame (tableFrame 12) 0 2 4)
      (U++[2,2,2]) (Z++[4,4])) :
    Z=phase12Prefix U := by
  have hU : bounded U := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry U 0≤1 := exit_bound U 0 (by decide) hU
  have hr : exitCarry U.reverse 0≤1 :=
    exit_bound U.reverse 0 (by decide) (by simpa [bounded] using hU)
  have hcq : (2+exitCarry U 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hcm : (2+exitCarry U 0)%10=2+exitCarry U 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (U++[2,2,2]) 0=digits U 0++[2+exitCarry U 0,2,2] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (U++[2,2,2]).reverse 0).reverse=
      (digits U.reverse 0).reverse++[2,2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (U++[2,2,2]).reverse 0=exitCarry U.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 12).lowIn=0 := rfl
  have hH0 : (tableFrame 12).highLeft0=[2] := rfl
  have hH1 : (tableFrame 12).highLeft1=[3] := rfl
  have hR : (tableFrame 12).highRight0=[] := rfl
  have hTL : (tableFrame 12).targetLeft=[] := rfl
  have hTR : (tableFrame 12).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (U++[2,2,2]).reverse 0=0 then
        (tableFrame 12).highLeft0 else (tableFrame 12).highLeft1)=
      [2+exitCarry U.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry U.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry U.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (U++[2,2,2]) 0 0 [2]
      [2+exitCarry U.reverse 0] []=Z++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits U 0++[2+exitCarry U 0]).length=
      ((2+exitCarry U.reverse 0)::(digits U.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2,2]) (l₂' := [2,2,2]) hlen
  have hraw : window (U++[2,2,2]) 0 0 [2]
      [2+exitCarry U.reverse 0] []=phase12Prefix U++[4,4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase12Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  exact (List.append_cancel_right (hraw.symm.trans hwnd)).symm

theorem phase13_four_prefix (V Z : List Nat)
    (h : Accept (leftFrame (tableFrame 13) 0 4 8)
      (V++[4,4]) (Z++[8,8])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 ∧
      exitCarry V 0=0 ∧ exitCarry V.reverse 0=0 := by
  have hV : bounded V := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry V 0≤1 := exit_bound V 0 (by decide) hV
  have hcq : (4+exitCarry V 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hcm : (4+exitCarry V 0)%10=4+exitCarry V 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hl : (tableFrame 13).lowIn=0 := rfl
  have hH0 : (tableFrame 13).highLeft0=[] := rfl
  have hH1 : (tableFrame 13).highLeft1=[] := rfl
  have hR : (tableFrame 13).highRight0.length=1 := rfl
  have hTL : (tableFrame 13).targetLeft=[] := rfl
  have hTR : (tableFrame 13).targetRight.length=1 := rfl
  have hp0 : (tableFrame 13).prefix0=true := rfl
  have hp1 : (tableFrame 13).prefix1=false := rfl
  have hex : exitCarry (V++[4,4]).reverse 0=exitCarry V.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (V++[4,4]) 0 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (V++[4,4]) 0 0 [4] [] [4]=
      N152CarrySeparation.NeutralRunInverse.aligned V 0 0++
      [(4+exitCarry V 0)+4,8,8] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hcq,hcm,List.append_assoc]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0++
        [(4+exitCarry V 0)+4])++[8,8]=(Z++[8])++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hcut := List.append_cancel_right he
  have hlast := congrArg (fun A : List Nat => A.getLastD 0) hcut
  change
    (N152CarrySeparation.NeutralRunInverse.aligned V 0 0++
      [(4+exitCarry V 0)+4]).getLastD 0=(Z++[8]).getLastD 0 at hlast
  simp only [List.getLastD_concat] at hlast
  have hc0 : exitCarry V 0=0 := by omega
  rw [hc0] at hcut
  change N152CarrySeparation.NeutralRunInverse.aligned V 0 0++[8]=
    Z++[8] at hcut
  have hr0 : exitCarry V.reverse 0=0 := by
    have hg : (if exitCarry V.reverse 0=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry V.reverse 0=0
    · exact hz
    · simp [hz] at hg
  exact ⟨(List.append_cancel_right hcut).symm,hc0,hr0⟩

#print axioms phase12_two_prefix
#print axioms phase13_four_prefix
end UniformCapLeftTailDynamics.PhaseTwelvePrefix
