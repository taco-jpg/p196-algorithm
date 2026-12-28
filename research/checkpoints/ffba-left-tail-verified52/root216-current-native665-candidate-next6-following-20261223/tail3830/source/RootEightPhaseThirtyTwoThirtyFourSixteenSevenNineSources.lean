import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoSeventeenNineFollowingUpper
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourSixteenSevenAlignedSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion

/-! The complete source16/output8 continuation selects the phase33 source14 arm.
The phase32 terminal16 bound excludes the source9 arm after the SAME phase34
residual has output9. The surviving inverse reuses the existing complete
aligned reverse-zero/eighteen theorem. SOURCE_ONLY: peer/native pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyFiveOnePullback
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyTwoSeventeenNineFollowingUpper
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyTwoThirtyFourSixteenSevenNineSources

theorem phase34_zero_low_nine_aligned_lower
    (A J B : List Nat) (hA : bounded A) (hJ : bounded J)
    (hAr : exitCarry A.reverse 1=1)
    (hJword : J=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hCut : paddedScan J 0 1 (exitCarry J.reverse 1) 4=(9::B)++[10]) :
    paddedScan J 0 1 (exitCarry J.reverse 1) 4=(9::B)++[10] ∧
      14≤A.headD 0 := by
  refine ⟨hCut,?_⟩
  cases A with
  | nil =>
    have hJnil : J=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hJword
    have hBad : (5:Nat)=9 := by
      simpa only [hJnil,paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.headD_cons,Nat.reduceAdd] using
        congrArg (fun L : List Nat => L.headD 0) hCut
    omega
  | cons a E =>
    have ha : a≤18 := hA a List.mem_cons_self
    have hE : bounded E := fun x hx => hA x (List.mem_cons_of_mem a hx)
    have hr : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hSource : (a+exitCarry E.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
    let v := (a+1)%10+(a+exitCarry E.reverse 1)%10
    let Y := N152CarrySeparation.NeutralRunInverse.aligned E ((a+1)/10) 1
    have hJshape : J=v::Y := by
      simpa only [aligned_cons,v,Y] using hJword
    have hY : bounded Y := fun x hx => hJ x
      (by rw [hJshape]; exact List.mem_cons_of_mem v hx)
    have hs : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
    change 14≤a
    by_cases hLower : 14≤a
    · exact hLower
    · have ha13 : a≤13 := by omega
      have hLinear := nine_eight_aligned_linear a (exitCarry E.reverse 1)
        ha hr hSource
      have hv8 : v≤8 := by
        rcases hLinear with hNine | hHigh
        · have hv0 : v=0 := by
            simpa only [v,Nat.add_comm] using hNine.2.2
          omega
        · have hvEq : v=2*a+exitCarry E.reverse 1-19 := by
            simpa only [v,Nat.add_comm] using hHigh.2
          have ha10 := hHigh.1
          omega
      have hq : (v+exitCarry Y.reverse 1)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      have hJr : exitCarry J.reverse 1=0 := by
        simpa only [hJshape,List.reverse_cons,exit_append,exitCarry] using hq
      have hZero : paddedScan J 0 1 0 4=(9::B)++[10] := by
        simpa only [hJr] using hCut
      have hvMod : v%10=v := Nat.mod_eq_of_lt (by omega)
      have hHead : v=9 := by
        simpa only [hJshape,padded_scan_cons,List.cons_append,
          List.headD_cons,Nat.add_zero,hvMod] using
          congrArg (fun L : List Nat => L.headD 0) hZero
      omega

theorem phase32_phase34_seventeen_nine_nine_impossible
    (L A J B : List Nat) (u i : Nat)
    (hL : bounded L) (hA : bounded A) (hJ : bounded J)
    (hui : (u=1 ∧ i=0) ∨ (u=10 ∧ i=1))
    (hAr : exitCarry A.reverse 1=1)
    (hJword : J=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (h32 : phase32AfterSecond L u i=(10::18::17::9::A)++[16])
    (h34 : paddedScan J 0 1 (exitCarry J.reverse 1) 4=(9::B)++[10]) :
    False := by
  have hLower := (phase34_zero_low_nine_aligned_lower A J B
    hA hJ hAr hJword h34).2
  have hAne : A≠[] := by
    intro hn
    have hBad : 14≤0 := by simpa only [hn,List.headD_nil] using hLower
    omega
  have hUpper := (phase32_ten_eighteen_seventeen_nine_following_upper
    L A u i hL hAne hui h32).2
  omega

theorem phase34_one_low_nine_aligned_sources
    (A J B : List Nat) (hA : bounded A) (hJ : bounded J)
    (hAr : exitCarry A.reverse 1=0) (hJr : exitCarry J.reverse 1=1)
    (hJword : J=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hCut : paddedScan J 1 1 0 4=(9::B)++[10]) :
    paddedScan J 1 1 0 4=(9::B)++[10] ∧
      ∃ E U : List Nat, A=8::E ∧ J=18::U ∧
        bounded E ∧ bounded U ∧ exitCarry E.reverse 1=1 ∧
        U=N152CarrySeparation.NeutralRunInverse.aligned E 0 1 ∧
        phase34AfterCell 18 U=B++[10] := by
  refine ⟨hCut,?_⟩
  have hJ18 : J.headD 0=18 := by
    cases J with
    | nil =>
      have hBad : (5:Nat)=9 := by
        simpa only [paddedScan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.cons_append,List.headD_cons,Nat.reduceAdd] using
          congrArg (fun L : List Nat => L.headD 0) hCut
      omega
    | cons j Y =>
      have hj : j≤18 := hJ j List.mem_cons_self
      have hY : bounded Y := fun x hx => hJ x (List.mem_cons_of_mem j hx)
      have hs : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
      have hOut : (j+exitCarry Y.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hJr
      have hHead : (j+1)%10=9 := by
        simpa only [padded_scan_cons,List.cons_append,List.headD_cons,
          Nat.add_zero] using congrArg (fun L : List Nat => L.headD 0) hCut
      have hj9 : 9≤j := by omega
      have hm : (j+1)%10=j-9 := by omega
      simp only [List.headD_cons]
      omega
  have hInv := aligned_reverse_zero_eighteen_preimage A J hA hJword hAr hJ18
  obtain ⟨a,E,hAshape⟩ := List.exists_cons_of_ne_nil hInv.1
  have ha8 : a=8 := by
    simpa only [hAshape,List.headD_cons] using hInv.2.1
  have hEr : exitCarry E.reverse 1=1 := by
    simpa only [hAshape,List.tail_cons] using hInv.2.2
  have hE : bounded E := fun x hx => hA x
    (by rw [hAshape]; exact List.mem_cons_of_mem a hx)
  let U := N152CarrySeparation.NeutralRunInverse.aligned E 0 1
  have hJshape : J=18::U := by
    simpa only [hAshape,aligned_cons,ha8,hEr,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,U] using hJword
  have hU : bounded U := fun x hx => hJ x
    (by rw [hJshape]; exact List.mem_cons_of_mem 18 hx)
  have hRest : paddedScan U 1 1 ((18+exitCarry U.reverse 1)%10) 4=B++[10] := by
    have ht := congrArg List.tail hCut
    simpa only [hJshape,padded_scan_cons,List.cons_append,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv] using ht
  have h34 : phase34AfterCell 18 U=B++[10] := by
    change paddedScan U 1 1 ((18+exitCarry U.reverse 1)%10) 4=B++[10]
    exact hRest
  refine ⟨E,U,?_,hJshape,hE,hU,hEr,rfl,h34⟩
  simpa only [ha8] using hAshape

#print axioms phase34_zero_low_nine_aligned_lower
#print axioms phase32_phase34_seventeen_nine_nine_impossible
#print axioms phase34_one_low_nine_aligned_sources

end PhaseThirtyTwoThirtyFourSixteenSevenNineSources
end UniformCapLeftTailDynamics
