import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenB581Row107Residual
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Generic complete phase12 transport for source head6 at the row107 residual.
The exact source/target suffixes and both actual target reverse ports remain.
This is the shared first part of the coupled Q9 exclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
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
namespace B581Row107PhaseTwelveSixHeadTransport

theorem phase12_source_six_row107_transport
    (D R : List Nat)
    (hSourceState : Terminal16State ((6::D)++[10,13]) 1)
    (hPhase12 : AlignedPaddedState (6::D) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R)
    (hRImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0=1) :
    ∃ J, D=7::J ∧ Terminal16State (J++[10,13]) 2 ∧
      AlignedPaddedState J (R.tail.tail++[4]) 0 1 0 6 2 1 := by
  have hNonempty : ∀ (Z : List Nat) (t : Nat), Z++[t]≠[] := by
    intro Z t hz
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
    hPhase12.source_bounded z (List.mem_cons_of_mem 6 hz)
  let s := exitCarry D.reverse 1
  have hs : s≤1 := exit_bound D.reverse 1 (by decide)
    (fun z hz => hD z (List.mem_reverse.mp hz))
  let G := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  have hDMod : (6+exitCarry D.reverse 1)%10=6+s := by
    change (6+s)%10=6+s
    omega
  have hAdd : 6+(6+s)=12+s := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (6::D) 0 1=(12+s)::G := by
    simp only [aligned_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hDMod,hAdd,G]
  have hG : bounded G := fun z hz => hPhase12.image_bounded z
    (by rw [hImage]; exact List.mem_cons_of_mem (12+s) hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hDiv : (12+s+exitCarry G.reverse 0)/10=1 := by
    change (12+s+u)/10=1
    omega
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hPhase12.scan
  have hBalanceSeven : p+i=7 := by
    simpa only [hImage,List.reverse_cons,exit_append,exitCarry,hDiv,Nat.reduceAdd]
      using hBalance
  have hMod : (12+s+i)%10=2+s+i := by omega
  have hHead : (12+s+i)%10+p=r := by
    have hh := congrArg (fun Z : List Nat => Z.headD 0) hScan
    simpa only [hImage,padded_scan_cons,hRword,List.cons_append,List.headD_cons] using hh
  have hrValue : r=9+s := by omega
  have hA : bounded A := fun z hz => hR z
    (by rw [hRword]; exact List.mem_cons_of_mem r hz)
  let v := exitCarry A.reverse 0
  let g := r%10+(r+v)%10
  let JImage := N152CarrySeparation.NeutralRunInverse.aligned A (r/10) 0
  have hv : v≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  have hTargetForm :
      N152CarrySeparation.NeutralRunInverse.aligned R 0 0=g::JImage := by
    simp only [hRword,aligned_cons,Nat.add_zero,g,JImage,v]
  have hJImage : bounded JImage := fun z hz => hRImage z
    (by rw [hTargetForm]; exact List.mem_cons_of_mem g hz)
  let w := exitCarry JImage.reverse 0
  have hw : w≤1 := exit_bound JImage.reverse 0 (by decide)
    (fun z hz => hJImage z (List.mem_reverse.mp hz))
  have hSourceCell : (r+v)/10=1 := by
    simpa only [hRword,List.reverse_cons,exit_append,exitCarry,v] using hRReverse
  have hImageCell : (g+w)/10=1 := by
    simpa only [hTargetForm,List.reverse_cons,exit_append,exitCarry,w]
      using hRImageReverse
  obtain ⟨hrNine,hvOne,hgNine,hwOne⟩ :=
    row107_positive_head_scalar r v g w (by omega) hv hw hSourceCell rfl hImageCell
  have hsZero : s=0 := by omega
  have hAReverse : exitCarry A.reverse 0=1 := hvOne
  have hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) := by
    simpa only [JImage,hrNine,Nat.reduceDiv] using hJImage
  have hAImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=1 := by
    simpa only [w,JImage,hrNine,Nat.reduceDiv] using hwOne
  have hStateNine : Terminal16State (9::(A++[4,10])) 6 := by
    simpa only [hRword,hrNine,List.cons_append] using hRState
  have hAState : Terminal16State (A++[4,10]) 3 :=
    terminal16_normal_step (A++[4,10]) 6 9 hStateNine (by decide) (by decide)
  have hANine := (row107_state_three_source_image_nine A hA hAImage
    hAState hAReverse hAImageReverse).1
  have hATarget : A++[4]=9::(A.tail++[4]) := by
    simpa only [List.cons_append] using congrArg (fun Z : List Nat => Z++[4]) hANine
  have hMapNine :
      AlignedPaddedState (6::D) (9::(A++[4])) 0 1 0 6 2 0 := by
    simpa only [hRword,hrNine,List.cons_append] using hPhase12
  obtain ⟨x,E,s2,k,hShape,hx,hs2,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step (6::D) (A++[4]) 0 1 0 6 2 0 3
      hMapNine (hNonempty A 4) (by decide) (by decide)
  have hTail : D=E := (List.cons.inj hShape).2
  have hNextD : AlignedPaddedState D (A++[4]) 0 1 0 3 2 s2 := by
    rw [hTail]
    exact hNext
  have hs2Zero : s2=0 := hNextD.source_reverse.symm.trans hsZero
  have hNextNine :
      AlignedPaddedState D (9::(A.tail++[4])) 0 1 0 3 2 0 := by
    simpa only [hs2Zero,hATarget] using hNextD
  have hStateSix : Terminal16State (6::(D++[10,13])) 1 := by
    simpa only [List.cons_append] using hSourceState
  have hDState : Terminal16State (D++[10,13]) 5 :=
    terminal16_normal_step (D++[10,13]) 1 6 hStateSix (by decide) (by decide)
  obtain ⟨d,J,s3,k3,hDword,hd,hs3,hk3,hDCell,hNextJ⟩ :=
    aligned_padded_normal_step D (A.tail++[4]) 0 1 0 3 2 0 6
      hNextNine (hNonempty A.tail 4) (by decide) (by decide)
  have hdLower : 5≤d+1 := by
    have hh := (terminal16_head_bounds (D++[10,13]) 5 hDState).1
    simpa only [hDword,List.cons_append,List.headD_cons] using hh
  have hdSeven : d=7 := by omega
  have hs3One : s3=1 := by omega
  have hJReverse : exitCarry J.reverse 1=1 := by
    simpa only [hs3One] using hNextJ.source_reverse
  have hDSeven : D=7::J := by simpa only [hdSeven] using hDword
  have hDSevenState : Terminal16State (7::(J++[10,13])) 5 := by
    simpa only [hDSeven,List.cons_append] using hDState
  have hJState : Terminal16State (J++[10,13]) 2 :=
    terminal16_normal_step (J++[10,13]) 5 7 hDSevenState (by decide) (by decide)
  have hJMap : AlignedPaddedState J (R.tail.tail++[4]) 0 1 0 6 2 1 := by
    simpa only [hRword,List.tail_cons,hs3One] using hNextJ
  exact ⟨J,hDSeven,hJState,hJMap⟩

end B581Row107PhaseTwelveSixHeadTransport
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseTwelveSixHeadTransport.phase12_source_six_row107_transport
