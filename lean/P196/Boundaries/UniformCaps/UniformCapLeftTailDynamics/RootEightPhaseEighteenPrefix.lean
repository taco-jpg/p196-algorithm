import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Complete physical phase18/19 prefix maps, preserving both actual carry scans. -/
namespace UniformCapLeftTailDynamics.PhaseEighteenPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase18Prefix (U : List Nat) : List Nat :=
  List.zipWith (·+·) (digits U 0++[2+exitCarry U 0])
    ((3+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)

theorem phase18_two_prefix (U A : List Nat)
    (h : Accept (leftFrame (tableFrame 18) 0 2 4)
      (U++[2,2]) (A++[4,4])) :
    phase18Prefix U=A++[4] := by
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
  have hlo : digits (U++[2,2]) 0=digits U 0++[2+exitCarry U 0,2] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (U++[2,2]).reverse 0).reverse=
      (digits U.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (U++[2,2]).reverse 0=exitCarry U.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 18).lowIn=0 := rfl
  have hH0 : (tableFrame 18).highLeft0=[3] := rfl
  have hH1 : (tableFrame 18).highLeft1=[4] := rfl
  have hR : (tableFrame 18).highRight0=[] := rfl
  have hTL : (tableFrame 18).targetLeft=[] := rfl
  have hTR : (tableFrame 18).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (U++[2,2]).reverse 0=0 then
        (tableFrame 18).highLeft0 else (tableFrame 18).highLeft1)=
      [3+exitCarry U.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry U.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry U.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (U++[2,2]) 0 0 [2]
      [3+exitCarry U.reverse 0] []=A++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits U 0++[2+exitCarry U 0]).length=
      ((3+exitCarry U.reverse 0)::(digits U.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (U++[2,2]) 0 0 [2]
      [3+exitCarry U.reverse 0] []=phase18Prefix U++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase18Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase18Prefix U++[4,4]=(A++[4])++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

theorem phase19_four_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 19) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned A 1 0 ∧
      exitCarry A 1=0 ∧ exitCarry A.reverse 0=1 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hr : exitCarry A.reverse 0≤1 :=
    exit_bound A.reverse 0 (by decide) (by simpa [bounded] using hA)
  have hcq : (4+exitCarry A 1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hcm : (4+exitCarry A 1)%10=4+exitCarry A 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hl : (tableFrame 19).lowIn=1 := rfl
  have hH0 : (tableFrame 19).highLeft0=[] := rfl
  have hH1 : (tableFrame 19).highLeft1=[] := rfl
  have hR : (tableFrame 19).highRight0.length=1 := rfl
  have hTL : (tableFrame 19).targetLeft=[] := rfl
  have hTR : (tableFrame 19).targetRight.length=1 := rfl
  have hp0 : (tableFrame 19).prefix0=false := rfl
  have hp1 : (tableFrame 19).prefix1=true := rfl
  have hex : exitCarry (A++[4,4]).reverse 0=exitCarry A.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (A++[4,4]) 1 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw0 : window (A++[4,4]) 1 0 [4] [] [4]=
      N152CarrySeparation.NeutralRunInverse.aligned A 1 0++
      [(4+exitCarry A 1)+4,8,8] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hcq,hcm,List.append_assoc]
  have hadd : (4+exitCarry A 1)+4=8+exitCarry A 1 := by omega
  have hraw : window (A++[4,4]) 1 0 [4] [] [4]=
      N152CarrySeparation.NeutralRunInverse.aligned A 1 0++
      [8+exitCarry A 1,8,8] := by
    simpa only [hadd] using hraw0
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 0++
        [8+exitCarry A 1])++[8,8]=(Z++[8])++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hcut := List.append_cancel_right he
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hcut
  simp only [List.getLastD_concat] at hlast
  have hc0 : exitCarry A 1=0 := by omega
  rw [hc0] at hcut
  change N152CarrySeparation.NeutralRunInverse.aligned A 1 0++[8]=
    Z++[8] at hcut
  have hr1 : exitCarry A.reverse 0=1 := by
    have hg : (if exitCarry A.reverse 0=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry A.reverse 0=0
    · simp [hz] at hg
    · omega
  exact ⟨(List.append_cancel_right hcut).symm,hc0,hr1⟩

#print axioms phase18_two_prefix
#print axioms phase19_four_prefix
end UniformCapLeftTailDynamics.PhaseEighteenPrefix
