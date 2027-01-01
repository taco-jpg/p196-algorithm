import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! The complete phase-one prefix for the actual fifth-six/sixth-twelve
opening. The high scan enters this prefix at zero. -/
namespace UniformCapLeftTailDynamics.ClosingSixCoupling
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem phase1_nine_six_prefix (R W : List Nat)
    (hin : exitCarry R 1=1)
    (h : Accept (leftFrame (tableFrame 1) 0 4 8)
      (R++[9,6,8,14,8,4,4]) (W++[8,8])) :
    W=N152CarrySeparation.NeutralRunInverse.aligned R 1 0++
      [9,13,17,8,17] ∧ exitCarry R.reverse 0=1 := by
  have hR : bounded R := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hb : exitCarry R.reverse 0≤1 :=
    exit_bound R.reverse 0 (by decide) (by simpa [bounded] using hR)
  have hl : (tableFrame 1).lowIn=1 := rfl
  have hH0 : (tableFrame 1).highLeft0=[] := rfl
  have hH1 : (tableFrame 1).highLeft1=[] := rfl
  have hRight : (tableFrame 1).highRight0.length=1 := rfl
  have hTL : (tableFrame 1).targetLeft=[] := rfl
  have hTR : (tableFrame 1).targetRight.length=1 := rfl
  have hp0 : (tableFrame 1).prefix0=false := rfl
  have hp1 : (tableFrame 1).prefix1=true := rfl
  have hex : exitCarry (R++[9,6,8,14,8,4,4]).reverse 0 =
      exitCarry R.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hw : window (R++[9,6,8,14,8,4,4]) 1 0 [4] [] [4] =
      W++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hRight,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (R++[9,6,8,14,8,4,4]) 1 0 [4] [] [4] =
      N152CarrySeparation.NeutralRunInverse.aligned R 1 0++
        [9,13,17,8,17,8,8,8] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hin]
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 0++
        [9,13,17,8,17])++[8,8,8]=W++[8,8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have hguard : exitCarry R.reverse 0=1 := by
    have hg : (if exitCarry R.reverse 0=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry R.reverse 0≠0 := by
      intro hz
      simp [hz] at hg
    omega
  exact ⟨(List.append_cancel_right he).symm,hguard⟩

#print axioms phase1_nine_six_prefix
end UniformCapLeftTailDynamics.ClosingSixCoupling
