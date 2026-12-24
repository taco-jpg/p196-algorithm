import P196.UniformCapGluing.Core
import P196.N152CarrySeparation.NeutralRunInverse
import P196.UniformCapLeftTailDynamics.OpeningSixthProjection

/-! The fifth output at the actual phase-seven moving border.
The target head17 and both bulk pads are retained before cancellation. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSixFourteenMoving
theorem phase7_eighteen_eleven_prefix (P W : List Nat) (hne : P≠[])
    (h : Accept (leftFrame (tableFrame 7) 0 4 8)
      (P++[18,11,2,2,4,4]) (W++[8,8])) :
    ∃V : List Nat, W=V++[17+exitCarry P 0,3,5,4,8] := by
  have hP : bounded P := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hc : exitCarry P 0≤1 := exit_bound P 0 (by decide) hP
  have hl : (tableFrame 7).lowIn=0 := rfl
  have hH0 : (tableFrame 7).highLeft0=[] := rfl
  have hH1 : (tableFrame 7).highLeft1=[] := rfl
  have hR : (tableFrame 7).highRight0.length=1 := rfl
  have hTL : (tableFrame 7).targetLeft=[17] := rfl
  have hTR : (tableFrame 7).targetRight.length=0 := rfl
  have hw : window (P++[18,11,2,2,4,4]) 0 0 [4] [] [4] =
      17::(W++[8,8]) := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (P++[18,11,2,2,4,4]) 0 0 [4] [] [4] =
      N152CarrySeparation.NeutralRunInverse.aligned P 0 1++
        [17+exitCarry P 0,3,5,4,8,8,8] := by
    rw [odd_window,aligned_append]
    have hc01 : exitCarry P 0=0 ∨ exitCarry P 0=1 := by omega
    rcases hc01 with hc0 | hc1
    · simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hc0]
    · simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hc1]
  have he0 :
      (N152CarrySeparation.NeutralRunInverse.aligned P 0 1++
        [17+exitCarry P 0,3,5,4,8])++[8,8]=(17::W)++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have he := List.append_cancel_right he0
  cases P with
  | nil => exact False.elim (hne rfl)
  | cons a T =>
      simp only [aligned_cons,List.cons_append] at he
      refine ⟨N152CarrySeparation.NeutralRunInverse.aligned T ((a+0)/10) 1,?_⟩
      exact ((List.cons.inj he).2).symm
end ClosingSixFourteenMoving

theorem returning_phase7_eighteen_eleven_fifth
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hne : P≠[]) (hrow : Q 7=P++[18,11,2,2]) :
    tail4 (Q 8)=17+exitCarry P 0 := by
  have h7 := h 7 (by decide)
  change Accept (leftFrame (tableFrame 7) 0 4 8)
    (Q 7++[4,4]) (Q 8++[8,8]) at h7
  rw [hrow] at h7
  obtain ⟨V,hV⟩ := ClosingSixFourteenMoving.phase7_eighteen_eleven_prefix
    P (Q 8) hne
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7)
  rw [hV]
  simp [tail4,prefix4,prefix3,List.dropLast_append_cons,List.dropLast_cons₂,
    List.dropLast_single,List.append_nil]

#print axioms ClosingSixFourteenMoving.phase7_eighteen_eleven_prefix
#print axioms returning_phase7_eighteen_eleven_fifth
end UniformCapLeftTailDynamics
