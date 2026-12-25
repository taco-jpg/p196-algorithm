import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveGeneric
import P196.N152CarrySeparation.NeutralRunInverse

/-! The complete actual phase-five prefix for the pair ten/ten.
The reverse scan starts at one, including when the forward prefix exit is zero. -/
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

namespace PhaseFiveTenTenPrefix

/-- The prefix E is unchanged between the physical input and both scans.
The complete border and three-cell target collar are retained. -/
theorem phase5_ten_ten_whole_prefix (E Z : List Nat) (w : Nat)
    (hwlo : 9≤w) (hwhi : w≤18)
    (hout : (w+exitCarry E 1)/10=1)
    (h : Accept (leftFrame (tableFrame 5) 1 1 2)
      (E++[w,10,10,10,10]) (Z++[2,2])) :
    Z=N152CarrySeparation.NeutralRunInverse.aligned E 1 1++
      [(w+exitCarry E 1)%10+(w+1)%10,2,2] ∧
    exitCarry E.reverse 1=0 := by
  have hhigh : (w+1)/10=1 := by omega
  have hl : (tableFrame 5).lowIn=1 := rfl
  have hH0 : (tableFrame 5).highLeft0=[] := rfl
  have hH1 : (tableFrame 5).highLeft1=[] := rfl
  have hR : (tableFrame 5).highRight0.length=1 := rfl
  have hTL : (tableFrame 5).targetLeft=[] := rfl
  have hTR : (tableFrame 5).targetRight.length=1 := rfl
  have hp0 : (tableFrame 5).prefix0=true := rfl
  have hp1 : (tableFrame 5).prefix1=false := rfl
  have hex : exitCarry (E++[w,10,10,10,10]).reverse 1 =
      exitCarry E.reverse 1 := by
    simp [List.reverse_append,exitCarry,hhigh]
  have hw : window (E++[w,10,10,10,10]) 1 1 [1] [] [1]=
      Z++[2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (E++[w,10,10,10,10]) 1 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned E 1 1++
        [(w+exitCarry E 1)%10+(w+1)%10,2,2,2,2,2] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hout,hhigh]
  have he : (N152CarrySeparation.NeutralRunInverse.aligned E 1 1++
      [(w+exitCarry E 1)%10+(w+1)%10,2,2])++[2,2,2]=Z++[2,2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have hguard : exitCarry E.reverse 1=0 := by
    have hg : (if exitCarry E.reverse 1=0 then true else false)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    by_cases hz : exitCarry E.reverse 1=0
    · exact hz
    · simp [hz] at hg
  exact ⟨(List.append_cancel_right he).symm,hguard⟩

end PhaseFiveTenTenPrefix

private theorem outlet_one_lower (w c : Nat) (hc : c≤1)
    (hout : (w+c)/10=1) : 9≤w := by omega

/-- A full-word consequence in the same original return. The actual
phase-six prefix is the aligned image, with no independent inlet choice. -/
theorem returning_phase5_ten_ten_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hz4 : tail1 (Q 4)=14) (hx4 : tail0 (Q 4)=14)
    (hz5 : tail1 (Q 5)=10) (hx5 : tail0 (Q 5)=10) :
    Q 6=N152CarrySeparation.NeutralRunInverse.aligned (prefix3 (Q 5)) 1 1++
      [tail2 (Q 6),2,2] ∧
    prefix3 (Q 6)=N152CarrySeparation.NeutralRunInverse.aligned (prefix3 (Q 5)) 1 1 ∧
    exitCarry (prefix3 (Q 5)).reverse 1=0 := by
  let E := prefix3 (Q 5)
  let w := tail2 (Q 5)
  have hQ5 : 3≤(Q 5).length := by
    rw [returning_left_constant_width 0 Q h 5 (by decide)]
    omega
  have hs := opening_split_three (Q 5) hQ5
  rw [hz5,hx5] at hs
  change Q 5=E++[w,10,10] at hs
  have hg := (returning_phase4_fourteen_phase5 Q h (by omega) hz4 hx4).1
  change (w+exitCarry E 1)/10=1 at hg
  have hp := returning_left_two_tail 0 Q h (by omega) 5 (by decide)
  have hwB : w≤18 := hp.2.2.2.1
  have hcB : exitCarry E 1≤1 := hp.2.2.2.2.1
  have hwlo := outlet_one_lower w (exitCarry E 1) hcB hg
  have h5 := h 5 (by decide)
  change Accept (leftFrame (tableFrame 5) 1 1 2)
    (Q 5++[10,10]) (Q 6++[2,2]) at h5
  rw [hs] at h5
  have hr := PhaseFiveTenTenPrefix.phase5_ten_ten_whole_prefix E (Q 6) w
    hwlo hwB hg
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h5)
  let A := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
  let u := (w+exitCarry E 1)%10+(w+1)%10
  have hrow : Q 6=A++[u,2,2] := hr.1
  have ht := opening_append_tails A u 2 2
  have hu : tail2 (Q 6)=u := by rw [hrow]; exact ht.2.1
  refine ⟨?_,?_,hr.2⟩
  · change Q 6=A++[tail2 (Q 6),2,2]
    rw [hu]
    exact hrow
  · change prefix3 (Q 6)=A
    rw [hrow]
    exact ht.1

#print axioms PhaseFiveTenTenPrefix.phase5_ten_ten_whole_prefix
#print axioms returning_phase5_ten_ten_prefix
end UniformCapLeftTailDynamics
