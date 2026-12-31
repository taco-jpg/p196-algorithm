import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenB581Row107Residual
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The source-one obstruction at the actual row107 phase12 residual.
The terminal suffixes [10,13] and [4,10], both target reverse ports,
and the complete padded map remain attached. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseFourteenB581Row107Residual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseTwelveOneHeadExclusion

theorem phase12_source_one_row107_impossible
    (D R : List Nat)
    (hSourceState : Terminal16State ((1::D)++[10,13]) 1)
    (hMap : AlignedPaddedState (1::D) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R)
    (hRImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0=1) :
    False := by
  have hNonempty : ∀ Z : List Nat, Z++[4]≠[] := by
    intro Z hz
    have hh := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hRne : R≠[] := by
    intro hr
    have hc : (0:Nat)=1 := by
      simpa only [hr,List.reverse_nil,exitCarry] using hRReverse
    omega
  obtain ⟨r,A,hRword⟩ : ∃ r A, R=r::A := by
    cases R with
    | nil => exact False.elim (hRne rfl)
    | cons r A => exact ⟨r,A,rfl⟩
  have hD : bounded D := fun z hz =>
    hMap.source_bounded z (List.mem_cons_of_mem 1 hz)
  let s := exitCarry D.reverse 1
  have hs : s≤1 := exit_bound D.reverse 1 (by decide)
    (fun z hz => hD z (List.mem_reverse.mp hz))
  let G := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  have hDMod : (1+exitCarry D.reverse 1)%10=1+s := by
    change (1+s)%10=1+s
    omega
  have hAdd : 1+(1+s)=2+s := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (1::D) 0 1=(2+s)::G := by
    simp only [aligned_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hDMod,hAdd,G]
  have hG : bounded G := fun z hz => hMap.image_bounded z
    (by rw [hImage]; exact List.mem_cons_of_mem (2+s) hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hDiv : (2+s+exitCarry G.reverse 0)/10=0 := by
    change (2+s+u)/10=0
    omega
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hMap.scan
  have hBalanceSix : p+i=6 := by
    simpa only [hImage,List.reverse_cons,exit_append,exitCarry,
      hDiv,Nat.add_zero] using hBalance
  have hMod : (2+s+i)%10=2+s+i := by omega
  have hHead : (2+s+i)%10+p=r := by
    have hh := congrArg (fun Z : List Nat => Z.headD 0) hScan
    simpa only [hImage,padded_scan_cons,hRword,List.cons_append,List.headD_cons] using hh
  have hrValue : r=8+s := by omega
  have hA : bounded A := fun z hz => hR z
    (by rw [hRword]; exact List.mem_cons_of_mem r hz)
  let v := exitCarry A.reverse 0
  have hv : v≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  have hReverseCell : (r+v)/10=1 := by
    simpa only [hRword,List.reverse_cons,exit_append,exitCarry,v] using hRReverse
  have hsOne : s=1 := by omega
  have hvOne : v=1 := by omega
  have hrNine : r=9 := by omega
  have hAReverse : exitCarry A.reverse 0=1 := hvOne
  have hTargetImage :
      N152CarrySeparation.NeutralRunInverse.aligned R 0 0=
        9::N152CarrySeparation.NeutralRunInverse.aligned A 0 0 := by
    simp only [hRword,hrNine,aligned_cons,hAReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) :=
    fun z hz => hRImage z
      (by rw [hTargetImage]; exact List.mem_cons_of_mem 9 hz)
  have hAImageBit : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0≤1 :=
    exit_bound _ 0 (by decide)
      (fun z hz => hAImage z (List.mem_reverse.mp hz))
  have hAImageCell :
      (9+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0)/10=1 := by
    simpa only [hTargetImage,List.reverse_cons,exit_append,exitCarry] using hRImageReverse
  have hAImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=1 := by omega
  have hStateNine : Terminal16State (9::(A++[4,10])) 6 := by
    simpa only [hRword,hrNine,List.cons_append] using hRState
  have hAState : Terminal16State (A++[4,10]) 3 :=
    terminal16_normal_step (A++[4,10]) 6 9 hStateNine (by decide) (by decide)
  have hANine := (row107_state_three_source_image_nine A hA hAImage
    hAState hAReverse hAImageReverse).1
  have hATarget : A++[4]=9::(A.tail++[4]) := by
    simpa only [List.cons_append] using congrArg (fun Z : List Nat => Z++[4]) hANine
  have hMapNine :
      AlignedPaddedState (1::D) (9::(A++[4])) 0 1 0 6 2 0 := by
    simpa only [hRword,hrNine,List.cons_append] using hMap
  obtain ⟨x,E,s2,k,hShape,hx,hs2,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step (1::D) (A++[4]) 0 1 0 6 2 0 3
      hMapNine (hNonempty A) (by decide) (by decide)
  have hTail : D=E := (List.cons.inj hShape).2
  have hNextD : AlignedPaddedState D (A++[4]) 0 1 0 3 2 s2 := by
    rw [hTail]
    exact hNext
  have hs2One : s2=1 := hNextD.source_reverse.symm.trans hsOne
  have hNextNine :
      AlignedPaddedState D (9::(A.tail++[4])) 0 1 0 3 2 1 := by
    simpa only [hs2One,hATarget] using hNextD
  have hStateOne : Terminal16State (1::(D++[10,13])) 1 := by
    simpa only [List.cons_append] using hSourceState
  have hDState : Terminal16State (D++[10,13]) 0 :=
    terminal16_normal_step (D++[10,13]) 1 1 hStateOne (by decide) (by decide)
  obtain ⟨z,F,s3,k3,hDword,hz,hs3,hk3,hLast,hLastNext⟩ :=
    aligned_padded_normal_step D (A.tail++[4]) 0 1 0 3 2 1 6
      hNextNine (hNonempty A.tail) (by decide) (by decide)
  have hzTen : z≤10 := by
    have hh := (terminal16_head_bounds (D++[10,13]) 0 hDState).2
    simpa only [hDword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  omega

end B581Row107PhaseTwelveOneHeadExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseTwelveOneHeadExclusion.phase12_source_one_row107_impossible
