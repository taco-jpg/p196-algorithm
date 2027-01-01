import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! The actual phase37 consumed head17 fixes the SAME source head8. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyEightPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem phase37_four_prefix (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 37) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    (N152CarrySeparation.NeutralRunInverse.aligned A 1 0++
      [8+exitCarry A 1]=17::Z) ∧
    exitCarry A.reverse 0=0 ∧ A≠[] ∧ A.headD 0=8 ∧
      exitCarry A.tail.reverse 0=0 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hcq : (4+exitCarry A 1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hcm : (4+exitCarry A 1)%10=4+exitCarry A 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hl : (tableFrame 37).lowIn=1 := rfl
  have hH0 : (tableFrame 37).highLeft0=[] := rfl
  have hH1 : (tableFrame 37).highLeft1=[] := rfl
  have hR : (tableFrame 37).highRight0.length=1 := rfl
  have hTL : (tableFrame 37).targetLeft=[17] := rfl
  have hTR : (tableFrame 37).targetRight.length=0 := rfl
  have hp0 : (tableFrame 37).prefix0=true := rfl
  have hp1 : (tableFrame 37).prefix1=false := rfl
  have hex : exitCarry (A++[4,4]).reverse 0=exitCarry A.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hr : exitCarry A.reverse 0=0 := by
    have hg : (if exitCarry A.reverse 0=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry A.reverse 0=0
    · exact hz
    · simp [hz] at hg
  have hwnd : window (A++[4,4]) 1 0 [4] [] [4]=(17::Z)++[8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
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
        [8+exitCarry A 1])++[8,8]=(17::Z)++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hm := List.append_cancel_right he
  have hhead : A≠[] ∧ A.headD 0=8 ∧ exitCarry A.tail.reverse 0=0 := by
    cases A with
    | nil =>
      simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] at hm
    | cons a T =>
      have ha : a≤18 := hA a (by simp)
      have hT : bounded T := by
        intro x hx
        exact hA x (List.mem_cons_of_mem a hx)
      have hb : exitCarry T.reverse 0≤1 := exit_bound T.reverse 0 (by decide)
        (by simpa [bounded] using hT)
      have hq : (a+exitCarry T.reverse 0)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hr
      have hh := congrArg (fun L : List Nat => L.headD 0) hm
      rw [aligned_cons] at hh
      change (a+1)%10+(a+exitCarry T.reverse 0)%10=17 at hh
      obtain ⟨ha8,hb0⟩ := nonnine_cell_unique a 8 1
        (exitCarry T.reverse 0) 0 ha (by decide) (by decide) hb (by decide)
        (by simpa using hq) (by simpa using hh) (by rw [hh]; decide)
      exact ⟨by simp,ha8,hb0⟩
  exact ⟨hm,hr,hhead⟩

#print axioms phase37_four_prefix
end UniformCapLeftTailDynamics.PhaseThirtyEightPrefix
