import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Init.Data.List.Nat.TakeDrop

/-! Complete phase20 continuation of the SAME eleven-cell U9 phase19 word.
Both independent reverse carries and the literal final16 remain.
The original forward exits are transported to the physical drop11 tails.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseTwentyResidualCut

def u9PhaseNineteenPrefix : List Nat :=
  [13,5,13,12,5,0,5,13,11,12,16]

def u9PhaseTwentyImage (r : Nat) : List Nat :=
  [7,12,7,5,11,0,11,7,4,6,13+r]

def u9PhaseTwentyOnePrefix (r : Nat) : List Nat :=
  [7,10,10,12,7,2,2,9,11,10,10+r]

theorem phase20_u9_eleven_cell_complete_cut
    (S A T : List Nat)
    (hSWord : S=u9PhaseNineteenPrefix++T)
    (hS : bounded S) (hA : bounded A)
    (hImage : bounded (aligned S 1 0))
    (hSourceForward : exitCarry S 1=0)
    (hTargetForward : exitCarry A 0=1)
    (hMap : paddedScan (aligned S 1 0) 0 0
      (exitCarry (aligned S 1 0).reverse 0) 8=A++[16]) :
    ∃ R, A=u9PhaseTwentyOnePrefix (exitCarry T.reverse 0)++R ∧
      A.drop 11=R ∧ bounded T ∧ bounded R ∧
      exitCarry T.reverse 0≤1 ∧ exitCarry T 1=0 ∧
      exitCarry R 1=1 ∧ T≠[] ∧ R≠[] ∧ R.length=T.length ∧
      Terminal16State (R++[16,16]) (4+exitCarry T.reverse 0) ∧
      AlignedPaddedState T (R++[16]) 1 0 0
        (4+exitCarry T.reverse 0) 8 (exitCarry T.reverse 0) ∧
      paddedScan (aligned T 1 0) 1 0
        (3+exitCarry T.reverse 0+exitCarry (aligned T 1 0).reverse 0) 8=
        R++[16] := by
  have hT : bounded T := fun x hx => hS x
    (by rw [hSWord]; exact List.mem_append.mpr (Or.inr hx))
  let r := exitCarry T.reverse 0
  have hr : r≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  let G := aligned T 1 0
  have hFixedForward : exitCarry u9PhaseNineteenPrefix 1=1 := by rfl
  have hFixedImage : aligned u9PhaseNineteenPrefix 1 r=u9PhaseTwentyImage r := by
    rcases (show r=0 ∨ r=1 from by omega) with hR | hR <;> rw [hR] <;> rfl
  have hImageSplit : aligned S 1 0=u9PhaseTwentyImage r++G := by
    calc
      aligned S 1 0=aligned (u9PhaseNineteenPrefix++T) 1 0 :=
        congrArg (fun W : List Nat => aligned W 1 0) hSWord
      _=u9PhaseTwentyImage r++G := by
        rw [aligned_append,hFixedForward]
        exact congrArg (fun W : List Nat => W++G) hFixedImage
  have hG : bounded G := fun x hx => hImage x
    (by rw [hImageSplit]; exact List.mem_append.mpr (Or.inr hx))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hFixedScan :
      paddedScan (u9PhaseTwentyImage r++G) 0 0
        (exitCarry (u9PhaseTwentyImage r++G).reverse 0) 8=
      u9PhaseTwentyOnePrefix r++paddedScan G 1 0 (3+r+u) 8 := by
    rcases (show r=0 ∨ r=1 from by omega) with hR | hR <;>
      rcases (show u=0 ∨ u=1 from by omega) with hU | hU
    all_goals
      simp only [u9PhaseTwentyImage,u9PhaseTwentyOnePrefix,hR,
        List.cons_append,List.nil_append,padded_scan_cons,List.reverse_cons,
        exit_append,exitCarry,hU,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hFull :
      u9PhaseTwentyOnePrefix r++paddedScan G 1 0 (3+r+u) 8=A++[16] :=
    hFixedScan.symm.trans (by simpa only [hImageSplit] using hMap)
  have hALength : 11≤A.length := by
    have hh := congrArg (fun W : List Nat => W.length) hFull
    simp only [u9PhaseTwentyOnePrefix,List.length_append,List.length_cons,
      List.length_nil,padded_scan_length,Nat.reduceAdd] at hh
    omega
  have hTake : A.take 11=u9PhaseTwentyOnePrefix r := by
    have hh := congrArg (fun W : List Nat => W.take 11) hFull
    rw [List.take_append_of_le_length hALength] at hh
    simpa only [u9PhaseTwentyOnePrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh.symm
  let R := A.drop 11
  have hAWord : A=u9PhaseTwentyOnePrefix r++R :=
    (List.take_append_drop 11 A).symm.trans
      (congrArg (fun P : List Nat => P++R) hTake)
  have hTargetDrop : (A++[16]).drop 11=R++[16] := by
    have hh := congrArg (fun W : List Nat => (W++[16]).drop 11) hAWord
    simpa only [u9PhaseTwentyOnePrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.drop_succ_cons,List.drop_zero] using hh
  have hTail : paddedScan G 1 0 (3+r+u) 8=R++[16] := by
    have hh := congrArg (fun W : List Nat => W.drop 11) hFull
    simpa only [u9PhaseTwentyOnePrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,hTargetDrop] using hh
  have hR : bounded R := fun x hx => hA x
    (by rw [hAWord]; exact List.mem_append.mpr (Or.inr hx))
  have hTForward : exitCarry T 1=0 := by
    have hh : exitCarry (u9PhaseNineteenPrefix++T) 1=0 :=
      Eq.mp (congrArg (fun W : List Nat => exitCarry W 1=0) hSWord)
        hSourceForward
    simpa only [exit_append,hFixedForward] using hh
  have hTargetPrefixForward : exitCarry (u9PhaseTwentyOnePrefix r) 0=1 := by
    rcases (show r=0 ∨ r=1 from by omega) with hR | hR <;> rw [hR] <;> rfl
  have hRForward : exitCarry R 1=1 := by
    have hh : exitCarry (u9PhaseTwentyOnePrefix r++R) 0=1 :=
      Eq.mp (congrArg (fun W : List Nat => exitCarry W 0=1) hAWord)
        hTargetForward
    simpa only [exit_append,hTargetPrefixForward] using hh
  have hTNe : T≠[] := by
    intro hNil
    have hh := hTForward
    rw [hNil] at hh
    change (1 : Nat)=0 at hh
    omega
  have hLength : R.length=T.length := by
    have hh := congrArg (fun W : List Nat => W.length) hTail
    simp only [padded_scan_length,G,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  have hRNe : R≠[] := by
    intro hNil
    cases T with
    | nil => exact hTNe rfl
    | cons t U =>
      have hh := hLength
      simp only [hNil,List.length_nil,List.length_cons] at hh
      omega
  have hState : Terminal16State (R++[16,16]) (4+r) := by
    have hh := padded_terminal16_state G (R++[16]) 1 0 (3+r+u) 8 (4+r)
      hG (by decide) (by decide) (by decide) (by dsimp only [u]; omega)
      hTail.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hFrame : AlignedPaddedState T (R++[16]) 1 0 0 (4+r) 8 r :=
    { source_bounded := hT
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hr
      scan := ⟨1,3+r+u,by decide,by dsimp only [u,G]; omega,hTail⟩ }
  exact ⟨R,hAWord,rfl,hT,hR,hr,hTForward,hRForward,hTNe,hRNe,hLength,
    hState,hFrame,hTail⟩

#print axioms phase20_u9_eleven_cell_complete_cut
end B581U9PhaseTwentyResidualCut
end UniformCapLeftTailDynamics
