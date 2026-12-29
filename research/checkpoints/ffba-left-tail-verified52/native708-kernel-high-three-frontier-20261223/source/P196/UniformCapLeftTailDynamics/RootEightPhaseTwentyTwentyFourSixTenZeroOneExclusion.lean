import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSixTenZeroThreeSevenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenTwoCellBounds

/-! Exclude the v3/t0/u1 row on the SAME phase20 source and K scan.
Its base1 next head is11 or16. The upper bound removes16; the full11
excess cut contradicts the accepted reflected0 zero-scan obstruction.
Terminal16 is retained. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseThirtyNinePrefixFilters
open PhaseThirtyEightZeroScanReverseObstruction
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwoSixTenZeroThreeSevenSources PhaseTwentySevenTenTwoCellBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourSixTenZeroOneExclusion

theorem phase20_phase22_six_ten_zero_one_impossible
    (W B M K : List Nat) (hW : bounded W) (hB : bounded B) (hM : bounded M)
    (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 0 1)
    (hKmap : K=paddedScan M 0 1 (3+exitCarry M.reverse 1) 4)
    (hKhead : K.headD 0=6)
    (h20 : phase20Prefix W=(7::10::3::0::1::B)++[16]) : False := by
  obtain ⟨_,F,i,p,hF,hi,hs,hm⟩ :=
    phase20_seven_ten_two_complete_cut W (1::B) 3 0 hW
      (by decide) (by decide) (by decide) (by decide) h20
  have hstate0 : p+i=0+exitCarry F.reverse 0 := by
    simpa only [Nat.sub_self] using hs
  have hBpadNe : B++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hscan : phase38Scan F i p=1::(B++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨a0,F1,hFshape,hF1,hi1,hrest,hstate1⟩ :=
    o17_scan_normal_step F (B++[16]) i p 0 1 hF hi hBpadNe
      hstate0 (by decide) (by decide) hscan
  let i1 := (a0+i)/10
  let p1 := (a0+exitCarry F1.reverse 0)%10
  have hstate : p1+i1=1+exitCarry F1.reverse 0 := hstate1
  have hcutB : B++[16]=phase38Scan F1 i1 p1 := hrest
  have hupper : (B++[16]).headD 0≤11 := by
    have hh := seven_ten_scan_head_upper F1 i1 p1 1 hF1 hstate
    simpa only [←hcutB,Nat.reduceAdd] using hh
  have hBne : B≠[] := by
    intro hn
    have hh : (16:Nat)≤11 := by
      simpa only [hn,List.nil_append,List.headD_cons] using hupper
    omega
  obtain ⟨b,E,hBshape⟩ : ∃ b E, B=b::E := by
    cases B with
    | nil => exact False.elim (hBne rfl)
    | cons b E => exact ⟨b,E,rfl⟩
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hb11 : b≤11 := by
    simpa only [hBshape,List.cons_append,List.headD_cons] using hupper
  have hE : bounded E := by
    intro x hx
    apply hB x
    rw [hBshape]
    exact List.mem_cons_of_mem b hx
  let q := exitCarry E.reverse 1
  have hq : q≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hquot : (b+q)/10=1 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry,q] using hBr
  let a := b%10+(b+q)%10
  let N := aligned E (b/10) 1
  have hMshape : M=a::N := by
    simpa only [hBshape,aligned_cons,Nat.add_zero,a,N,q] using hMword
  have ha : a≤18 := hM a (by rw [hMshape]; exact List.mem_cons_self)
  have hN : bounded N := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem a hx
  let r := exitCarry N.reverse 1
  have hr : r≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hraw : (6:Nat)=a%10+(3+(a+r)/10) := by
    simpa only [hKhead,hMshape,padded_scan_cons,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_zero,r] using
      congrArg (fun X : List Nat => X.headD 0) hKmap
  have hhead : a%10+(a+r)/10=3 := by omega
  have hChoices := six_ten_zero_odd_choices a r 0 3 ha hr (by decide)
    (Or.inr (Or.inl rfl)) (by simpa only [Nat.add_zero] using hhead)
  rcases hChoices.1 with ha3|haHigh
  · have hn : a≠9 := by rw [ha3]; decide
    have hsource := nonnine_cell_unique b 11 0 q 1 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using ha3) hn
    have hEr : exitCarry E.reverse 1=1 := hsource.2
    have hEpadNe : E++[16]≠[] := by
      intro hz
      have hl := congrArg List.length hz
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      omega
    have hExcess : phase38Scan F1 i1 p1=(1+10)::(E++[16]) := by
      simpa only [hBshape,hsource.1,List.cons_append,Nat.reduceAdd] using hcutB.symm
    obtain ⟨G,hG,hGr,hGmap⟩ :=
      o17_scan_excess_ten_step F1 (E++[16]) i1 p1 1 hF1 hi1
        hEpadNe hstate hExcess
    have hEpad : bounded (E++[16]) := by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hE x hx
      · have heq : x=16 := List.mem_singleton.mp hx
        rw [heq]
        all_goals decide
    have hEpadReverse : exitCarry (E++[16]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hEr
    have hImage : bounded (phase38Scan G 0 0) := by
      simpa only [hGmap] using hEpad
    have hImageReverse : exitCarry (phase38Scan G 0 0).reverse 1=1 := by
      simpa only [hGmap] using hEpadReverse
    exact phase38_zero_scan_reverse_one_impossible G hG hImage hGr hImageReverse
  · have ha12 : a=12 := by simpa only [Nat.reduceAdd] using haHigh
    have hn : a≠9 := by rw [ha12]; decide
    have hsource := nonnine_cell_unique b 16 0 q 0 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using ha12) hn
    have hbad : (16:Nat)≤11 := by simpa only [hsource.1] using hb11
    exact (by decide : ¬((16:Nat)≤11)) hbad

#print axioms phase20_phase22_six_ten_zero_one_impossible
end PhaseTwentyTwentyFourSixTenZeroOneExclusion
end UniformCapLeftTailDynamics
