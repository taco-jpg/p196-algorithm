import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenTenSources

/-! The v7/t10/u7 row keeps its complete phase20 and phase22 residuals.
One more existing normal step gives the same B head upper11. The
existing odd-state inverse then rules out the fifth10 supplier's
K-head12/16 alternatives. No phase24 scalar classifier is duplicated.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySevenTenTwoCellBounds PhaseTwentyTwentyFourSixTenTenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourSixTenTenSevenExclusion

theorem phase20_seven_ten_seven_ten_seven_head_upper
    (W B : List Nat) (hW : bounded W)
    (h20 : phase20Prefix W=(7::10::7::10::7::B)++[16]) :
    phase20Prefix W=(7::10::7::10::7::B)++[16] ∧
      (B++[16]).headD 0≤11 := by
  obtain ⟨_,F,i,p,hF,hi,hstate,hcut⟩ :=
    phase20_seven_ten_two_complete_cut W (7::B) 7 10 hW
      (by decide) (by decide) (by decide) (by decide) h20
  have hs : p+i=6+exitCarry F.reverse 0 := by
    simpa only [Nat.reduceSub] using hstate
  have hmap : phase38Scan F i p=7::(B++[16]) := by
    simpa only [List.cons_append] using hcut.symm
  have hne : B++[16]≠[] := by
    intro hn
    have hl := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨a,G,hFshape,hG,hi1,hcut1,hstate1⟩ :=
    o17_scan_normal_step F (B++[16]) i p 6 7 hF hi hne hs
      (by decide) (by decide) hmap
  have hs1 : (a+exitCarry G.reverse 0)%10+(a+i)/10=
      1+exitCarry G.reverse 0 := by
    simpa only [Nat.reduceSub] using hstate1
  have hu := seven_ten_scan_head_upper G ((a+i)/10)
    ((a+exitCarry G.reverse 0)%10) 1 hG hs1
  exact ⟨h20,by simpa only [←hcut1,Nat.reduceAdd] using hu⟩

private theorem small_reflected_one_aligned_upper
    (b q : Nat) (hb : b≤11) (hq : q≤1) (hquot : (b+q)/10=1) :
    b%10+(b+q)%10≤11 := by
  have hmod : b%10<10 := Nat.mod_lt b (by decide)
  have hsplit := Nat.mod_add_div (b+q) 10
  simp only [hquot,Nat.mul_one] at hsplit
  omega

theorem phase20_phase22_six_ten_ten_seven_impossible
    (W B M K : List Nat) (hW : bounded W)
    (hB : bounded B) (hM : bounded M)
    (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 0 1)
    (hKmap : K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4)
    (hKheads : K.headD 0=12 ∨ K.headD 0=16)
    (h20 : phase20Prefix W=(7::10::7::10::7::B)++[16]) : False := by
  have hBound := (phase20_seven_ten_seven_ten_seven_head_upper W B hW h20).2
  cases B with
  | nil =>
    have hbad : (16:Nat)≤11 := by
      simpa only [List.nil_append,List.headD_cons] using hBound
    exact (by decide : ¬(16:Nat)≤11) hbad
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hb11 : b≤11 := by
      simpa only [List.cons_append,List.headD_cons] using hBound
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    let q := exitCarry C.reverse 1
    have hq : q≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hquot : (b+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hBr
    let a := b%10+(b+q)%10
    let N := aligned C (b/10) 1
    have hMshape : M=a::N := by
      simpa only [aligned_cons,Nat.add_zero,a,N,q] using hMword
    have ha : a≤18 := hM a (by rw [hMshape]; exact List.mem_cons_self)
    have ha11 : a≤11 := small_reflected_one_aligned_upper b q hb11 hq hquot
    have hN : bounded N := by
      intro x hx
      apply hM x
      rw [hMshape]
      exact List.mem_cons_of_mem a hx
    let r := exitCarry N.reverse 1
    have hr : r≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    have hhead : (a+1)%10+(6+(a+r)/10)=K.headD 0 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hKmap.symm
      simpa only [hMshape,padded_scan_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,r] using hh
    rcases hKheads with hk12|hk16
    · have hs : (a+1)%10+(a+r)/10=5+1 :=
        Nat.add_left_cancel
          ((Nat.add_left_comm 6 ((a+1)%10) ((a+r)/10)).trans (hhead.trans hk12))
      have hc := six_ten_ten_odd_choices a r 1 5 ha hr (by decide)
        (Or.inr (Or.inr (Or.inl rfl))) hs
      rcases hc.1 with ha5|haHigh
      · have hn : a≠9 := by rw [ha5]; decide
        have hsource := nonnine_cell_unique b 12 0 q 1 hb (by decide) (by decide) hq
          (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
          (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using ha5) hn
        have hbad : (12:Nat)≤11 := by simpa only [hsource.1] using hb11
        exact (by decide : ¬(12:Nat)≤11) hbad
      · have ha14 : a=14 := by simpa only [Nat.reduceAdd] using haHigh
        have hbad : (14:Nat)≤11 := by simpa only [ha14] using ha11
        exact (by decide : ¬(14:Nat)≤11) hbad
    · have hs : (a+1)%10+(a+r)/10=9+1 :=
        Nat.add_left_cancel
          ((Nat.add_left_comm 6 ((a+1)%10) ((a+r)/10)).trans (hhead.trans hk16))
      have hc := six_ten_ten_odd_choices a r 1 9 ha hr (by decide)
        (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hs
      rcases hc.1 with ha9|haHigh
      · have hbad : (0:Nat)=10 := by
          simpa only [hc.2,ha9,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
        exact (by decide : (0:Nat)≠10) hbad
      · have ha18 : a=18 := by simpa only [Nat.reduceAdd] using haHigh
        have hbad : (18:Nat)≤11 := by simpa only [ha18] using ha11
        exact (by decide : ¬(18:Nat)≤11) hbad

#print axioms phase20_seven_ten_seven_ten_seven_head_upper
#print axioms small_reflected_one_aligned_upper
#print axioms phase20_phase22_six_ten_ten_seven_impossible
end PhaseTwentyTwentyFourSixTenTenSevenExclusion
end UniformCapLeftTailDynamics
