import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourB537ForwardSources

/-! The complete phase18 residual after the original B537 nine-prefix.
A physical Q17 residual head6 or7 forces the corresponding Q19
residual source port0. The actual aligned low inlet is0, outer
inlet1, reflected inlet0, and the right literal4 is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenTwentyFourB537ForwardSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537LateZeroPhaseEighteen

theorem b537_zero_phase18_residual
    (E S : List Nat)
    (hE : bounded E) (hS : bounded S)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hE9 : E.take 9=b537EPrefix)
    (hEr : exitCarry (E.drop 9).reverse 1=0)
    (hS9 : S.take 9=b537SPrefix 0)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0)
      2=S++[4]) :
    bounded (E.drop 9) ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned (E.drop 9) 0 1) ∧
      bounded (S.drop 9) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (E.drop 9) 0 1)
        1 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (E.drop 9) 0 1).reverse 0)
        2=S.drop 9++[4] := by
  let D := E.drop 9
  let R := S.drop 9
  let G := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  have hEWord : E=b537EPrefix++D := by
    simpa only [hE9,D] using (List.take_append_drop 9 E).symm
  have hSWord : S=b537SPrefix 0++R := by
    simpa only [hS9,R] using (List.take_append_drop 9 S).symm
  have hD : bounded D := fun z hz => hE z
    (by rw [hEWord]; exact List.mem_append.mpr (Or.inr hz))
  have hR : bounded R := fun z hz => hS z
    (by rw [hSWord]; exact List.mem_append.mpr (Or.inr hz))
  have hForward : exitCarry b537EPrefix 1=0 := by rfl
  have hFixed : N152CarrySeparation.NeutralRunInverse.aligned b537EPrefix 1 0=
      b537EImage 0 := by rfl
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned E 1 1=
      b537EImage 0++G := by
    rw [hEWord,aligned_append,hEr,hForward,hFixed]
  have hG : bounded G := fun z hz => hImage z
    (by rw [hAlign]; exact List.mem_append.mpr (Or.inr hz))
  have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hExpanded :
      paddedScan (b537EImage 0++G) 0 0
        (3+exitCarry (b537EImage 0++G).reverse 0) 2=
        b537SPrefix 0++paddedScan G 1 0 (exitCarry G.reverse 0) 2 := by
    have hCases : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    rcases hCases with hPort | hPort <;>
      simp only [b537EImage,b537SPrefix,List.cons_append,List.nil_append,
        padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
        List.singleton_append,exit_append,exitCarry,hPort,
        Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  have hCut : paddedScan G 1 0 (exitCarry G.reverse 0) 2=R++[4] := by
    have hh := hMap
    rw [hAlign,hExpanded,hSWord,List.append_assoc] at hh
    exact List.append_cancel_left hh
  exact ⟨hD,hG,hR,hCut⟩

theorem low_zero_six_seven_phase18_source_zero
    (D R : List Nat)
    (hD : bounded D) (hR : bounded R)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1))
    (hHeadLow : 6≤D.headD 0) (hHeadHigh : D.headD 0≤7)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 1)
      1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 0)
      2=R++[4]) :
    4≤R.headD 0 ∧ R.headD 0≤7 ∧ exitCarry R.reverse 0=0 := by
  have hDNe : D≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hHeadLow
    omega
  have hRNe : R≠[] := by
    intro hn
    have hh := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_append,List.length_cons,List.length_nil] at hh
    have hZero : D.length=0 := by omega
    exact hDNe (List.length_eq_zero.mp hZero)
  obtain ⟨d,A,hDWord⟩ : ∃ d A, D=d::A := by
    cases D with
    | nil => exact False.elim (hDNe rfl)
    | cons d A => exact ⟨d,A,rfl⟩
  obtain ⟨r,V,hRWord⟩ : ∃ r V, R=r::V := by
    cases R with
    | nil => exact False.elim (hRNe rfl)
    | cons r V => exact ⟨r,V,rfl⟩
  have hdLow : 6≤d := by simpa only [hDWord,List.headD_cons] using hHeadLow
  have hdHigh : d≤7 := by simpa only [hDWord,List.headD_cons] using hHeadHigh
  have hA : bounded A := fun z hz => hD z
    (by rw [hDWord]; exact List.mem_cons_of_mem d hz)
  have hV : bounded V := fun z hz => hR z
    (by rw [hRWord]; exact List.mem_cons_of_mem r hz)
  let s := exitCarry A.reverse 1
  have hs : s≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  let g := d%10+(d+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
  have hLow : d/10=0 := by omega
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned D 0 1=g::G := by
    simp only [hDWord,aligned_cons,Nat.add_zero,hLow,g,G,s]
  have hG : bounded G := fun z hz => hImage z
    (by rw [hAlign]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hCell : (g+1)%10+(g+u)/10=r := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hAlign,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,u] using hh
  have hGValue : g=2*d+s := by dsimp only [g]; omega
  have hRBounds : 4≤r ∧ r≤7 := by omega
  have hVBit : exitCarry V.reverse 0≤1 := exit_bound V.reverse 0 (by decide)
    (fun z hz => hV z (List.mem_reverse.mp hz))
  have hRCell : (r+exitCarry V.reverse 0)/10=0 := by omega
  refine ⟨by simpa only [hRWord,List.headD_cons] using hRBounds.1,
    by simpa only [hRWord,List.headD_cons] using hRBounds.2,?_⟩
  simpa only [hRWord,List.reverse_cons,exit_append,exitCarry] using hRCell

#print axioms b537_zero_phase18_residual
#print axioms low_zero_six_seven_phase18_source_zero
end B537LateZeroPhaseEighteen
end UniformCapLeftTailDynamics
