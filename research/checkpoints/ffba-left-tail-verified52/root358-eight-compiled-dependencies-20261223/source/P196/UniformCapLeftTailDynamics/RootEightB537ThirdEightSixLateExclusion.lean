import P196.UniformCapLeftTailDynamics.RootEightB537ThirdEightSixFirstCut
import P196.UniformCapLeftTailDynamics.RootEightB537SecondZeroSixNextTwelve
import P196.UniformCapLeftTailDynamics.RootEightZeroStatePositiveReverseScan
import P196.UniformCapLeftTailDynamics.RootEightB537ZeroEightSmallLateExclusion

/-! Exclude the retained eight-six family through its SAME early maps
and the newly forced small phase17 head. Existing first cuts, head6
next12 rigidity, and the state0 positive-reverse obstruction are reused.
The original deficit6/state7 is never replaced by natural state0.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
open B537Q11ZeroResidualTransport B537Q11ZeroTerminalTails
open B537ThirdEightSixFirstCut B537SecondZeroSixNextTwelve
open ZeroStatePositiveReverseScan B537ZeroEightSmallLateExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdEightSixLateExclusion

theorem third_eight_six_small_phase17_impossible
    (L T J Z C V E : List Nat)
    (hHeads : B537ZeroResidualHeads Z C V E)
    (hMaps : B537ZeroResidualTailMaps Z C V E)
    (hTails : B537ZeroTransportedTerminalStates C V E)
    (hZ : bounded Z) (hC : bounded C)
    (hZImage : bounded (aligned Z 1 1))
    (hZState : Terminal16State (Z++[10,13]) 4)
    (hMapZ : paddedScan (aligned Z 1 1) 0 0 0 2=C++[4])
    (hSmall : E.headD 0≤7)
    (hL : bounded L) (hLImage : bounded (aligned L 0 1))
    (hLr : exitCarry L.reverse 1=1)
    (hLMarked : Terminal16State (6::(L++[10,13])) 7)
    (hMapL : paddedScan (aligned L 0 1) 1 0
      (3+exitCarry (aligned L 0 1).reverse 0) 2=T)
    (hT : bounded T) (hTImage : bounded (aligned T 1 0))
    (hTr : exitCarry T.reverse 0=1)
    (hTState : Terminal16State (T++[10]) 4)
    (hMapT : paddedScan (aligned T 1 0) 0 0
      (5+exitCarry (aligned T 1 0).reverse 0) 8=J++[16])
    (hJ : bounded J) (hJImage : bounded (aligned J 1 1))
    (hJr : exitCarry J.reverse 1=0)
    (hJState : Terminal16State (J++[16,16]) 5)
    (hMapJ : paddedScan (aligned J 1 1) 0 1
      (4+exitCarry (aligned J 1 1).reverse 1) 4=Z++[10]) : False := by
  obtain ⟨z,W,hZWord⟩ : ∃ z W, Z=z::W := by
    cases Z with
    | nil => exact False.elim (hHeads.1 rfl)
    | cons z W => exact ⟨z,W,rfl⟩
  have hW : bounded W := fun x hx => hZ x
    (by rw [hZWord]; exact List.mem_cons_of_mem z hx)
  have hBounds : 6≤Z.headD 0 ∧ Z.headD 0≤8 := by
    have hCases := hHeads.2.2.2.2
    rcases hCases with h6|h7a|h7b|h8a|h8b <;> omega
  have hAppendHead : (Z++[10]).headD 0=Z.headD 0 := by
    simp only [hZWord,List.cons_append,List.headD_cons]
  have hFirst := third_eight_six_first_cut L T J (Z++[10])
    hL hLImage hLr hLMarked hMapL hT hTImage hTr hTState hMapT
    hJ hJImage hJr hJState hMapJ
    (by simpa only [hAppendHead] using hBounds.1)
    (by simpa only [hAppendHead] using hBounds.2)
  obtain ⟨A,D,K,hBranches⟩ := hFirst.2
  rcases hBranches with ⟨hTShape,hJShape,hDr,hHead,hLCases⟩ |
    ⟨hTShape,hJShape,hDr,hKr,hHead,hLCases⟩
  · have hK : bounded K := fun x hx => hJ x
      (by rw [hJShape]; exact List.mem_cons_of_mem 5 hx)
    let r := exitCarry K.reverse 1
    have hr : r≤1 := exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    let G := aligned K 0 1
    have hAlign : aligned J 1 1=(11+r)::G := by
      have hBits : r=0 ∨ r=1 := by omega
      rcases hBits with h0|h1
      · have hPort : exitCarry K.reverse 1=0 := h0
        simp only [hJShape,aligned_cons,hPort,h0,G,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      · have hPort : exitCarry K.reverse 1=1 := h1
        simp only [hJShape,aligned_cons,hPort,h1,G,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hG : bounded G := fun x hx => hJImage x
      (by rw [hAlign]; exact List.mem_cons_of_mem (11+r) hx)
    have hu : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hForward : (11+r)/10=1 := by omega
    have hPad : (11+r+exitCarry G.reverse 1)%10=
        1+r+exitCarry G.reverse 1 := by omega
    have hMapK : paddedScan G 1 1 (1+r+exitCarry G.reverse 1) 4=W++[10] := by
      have hh := congrArg List.tail hMapJ
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,hForward,hPad,
        hZWord,List.cons_append,List.tail_cons] using hh
    have hKState : Terminal16State (K++[16,16]) 0 := by
      have hh : Terminal16State (5::(K++[16,16])) 5 := by
        simpa only [hJShape,List.cons_append] using hJState
      exact terminal16_normal_step (K++[16,16]) 5 5 hh (by decide) (by decide)
    have hKNe : K≠[] := by
      intro hn
      have hh := (terminal16_head_bounds (K++[16,16]) 0 hKState).2
      simp only [hn,List.nil_append,List.cons_append,List.headD_cons,Nat.zero_add] at hh
      omega
    have hZCell : z=6+r := by
      simpa only [hZWord,List.cons_append,List.headD_cons,r] using hHead
    have hBits : r=0 ∨ r=1 := by omega
    rcases hBits with hZero|hOne
    · have hZSix : Z.headD 0=6 := by
        simpa only [hZWord,List.headD_cons] using (show z=6 by omega)
      obtain ⟨P,N,hZSixWord,hCWord,hP,hPImage,hPr,hN,hNr,hMarked,hNext⟩ :=
        b537_second_zero_six_next_twelve Z C V E
          hHeads hZ hC hZImage hMapZ hZState hZSix
      have hWWord : W=12::P := by
        have hh := congrArg List.tail (hZWord.symm.trans hZSixWord)
        simpa only [List.tail_cons] using hh
      cases hKWord : K with
      | nil => exact False.elim (hKNe hKWord)
      | cons k U =>
          let g := k%10+(k+exitCarry U.reverse 1)%10
          let H := aligned U (k/10) 1
          have hForm : G=g::H := by
            simp only [G,hKWord,aligned_cons,Nat.add_zero,g,H]
          have hCell : (g+1)%10+(1+exitCarry G.reverse 1)=12 := by
            have hh := congrArg (fun X : List Nat => X.headD 0) hMapK
            simpa only [hZero,Nat.add_zero,hForm,padded_scan_cons,
              hWWord,List.cons_append,List.headD_cons] using hh
          omega
    · have hWPositive : exitCarry W.reverse 1=1 := by
        have hCases := hHeads.2.2.2.2
        simp only [hZWord,List.headD_cons,List.tail_cons] at hCases
        rcases hCases with h6|h7a|h7b|h8a|h8b <;> omega
      have hWNe : W≠[] := by
        intro hn
        have hh := congrArg List.length hMapK
        rw [padded_scan_length] at hh
        change (aligned K 0 1).length+1=(W++[10]).length at hh
        rw [PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
        simp only [hn,List.nil_append,List.length_cons,List.length_nil] at hh
        have hKLength : K.length=0 := by omega
        exact hKNe (List.length_eq_zero_iff.mp hKLength)
      exact terminal_zero_positive_reverse_padded_impossible
        K W [16,16] [10] 1 1 2 4 hK hW hG hKNe hWNe
        (by decide) (by decide) (by decide) hKState hOne hWPositive
        (by simpa only [hOne,Nat.reduceAdd] using hMapK)
  · have hZEight : Z.headD 0=8 := by
      simpa only [hAppendHead] using hHead
    exact b537_zero_head_eight_small_phase17_impossible
      Z C V E hHeads hMaps hTails hZEight hSmall

#print axioms third_eight_six_small_phase17_impossible
end B537ThirdEightSixLateExclusion
end UniformCapLeftTailDynamics
