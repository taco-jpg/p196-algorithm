import P196.UniformCapLeftTailDynamics.RootEightB537OpeningOneFourteenTen
import P196.UniformCapLeftTailDynamics.RootEightLowOnePositiveEqualHeadStep

/-! The terminal1 opening family at14,10,3 followed by1/6
forces the actual next target1 and source prefix3,11,9,10.
The terminal excess10/state0 remains literal.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537OpeningOneFourteenTen LowOnePositiveEqualHeadStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningOneThreeSmall

theorem opening_zero_positive_low_one_small
    (X R : List Nat) (e : Nat) (he : e=1 ∨ e=6)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[10,13]) 0)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
        e::R) :
    e=1 ∧ ∃ T, X=10::T ∧ bounded T ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
      exitCarry T.reverse 1=0 ∧ Terminal16State (10::(T++[10,13])) 0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=R := by
  cases X with
  | nil =>
    have hB : bounded ([13] : List Nat) := by
      intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        decide
      · cases hx
    exact False.elim (terminal16_excess_reverse_impossible [13] 0
      hTerminal hB (by decide))
  | cons x T =>
    have hT : bounded T := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry T.reverse 1
    have hs : s≤1 := exit_bound T.reverse 1 (by decide)
      (fun a ha => hT a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hUpper : x≤10 := by
      have hh := (terminal16_head_bounds ((x::T)++[10,13]) 0 hTerminal).2
      simpa only [List.cons_append,List.headD_cons] using hh
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned T ((x+1)/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::T) 1 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : g%10+(g+u)/10=e := by
      have hh := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry,u] using hh
    have hScalar : e=1 ∧ x=10 ∧ s=0 := by
      dsimp [g] at hHead
      rcases he with he | he <;> omega
    have hLow : (x+1)/10=1 := by omega
    have hgOne : g=1 := by
      dsimp [g]
      omega
    have hTImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) := by
      simpa only [G,hLow] using hG
    have hTr : exitCarry T.reverse 1=0 := hScalar.2.2
    have hMarked : Terminal16State (10::(T++[10,13])) 0 := by
      simpa only [hScalar.2.1,List.cons_append] using hTerminal
    have hCut : paddedScan G (g/10) 0 ((g+u)%10) 2=R := by
      have hh := congrArg List.tail hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,u,List.tail_cons] using hh
    have hOut : g/10=0 := by omega
    have hPad : (g+u)%10=1+u := by omega
    have hTail : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=R := by
      have hh : paddedScan G 0 0 (1+u) 2=R := by
        simpa only [hOut,hPad] using hCut
      simpa only [u,G,hLow] using hh
    have hWord : x::T=10::T := by rw [hScalar.2.1]
    exact ⟨hScalar.1,T,hWord,hT,hTImage,hTr,hMarked,hTail⟩

theorem opening_one_fourteen_ten_three_small
    (X R : List Nat) (e : Nat) (he : e=1 ∨ e=6)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        14::10::3::e::R) :
    e=1 ∧ ∃ T, X=3::11::9::10::T ∧ bounded T ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
      exitCarry T.reverse 1=0 ∧ Terminal16State (10::(T++[10,13])) 0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=R := by
  obtain ⟨U,hXWord,hU,hUImage,hUr,hUTerminal,hUMap⟩ :=
    opening_one_zero_fourteen_ten X (3::e::R) (by intro hf; cases hf)
      hX hImage hReverse hTerminal hMap
  obtain ⟨V,hUWord,hV,hVImage,hVr,hVMap⟩ :=
    low_one_positive_equal_head_step U (e::R) 3 0 2
      (by intro hf; cases hf) (by decide) hU hUImage hUr hUMap
  have hNine : Terminal16State (9::(V++[10,13])) 9 := by
    simpa only [hUWord,List.cons_append] using hUTerminal
  have hVTerminal : Terminal16State (V++[10,13]) 0 :=
    terminal16_normal_step (V++[10,13]) 9 9 hNine (by decide) (by decide)
  obtain ⟨heOne,T,hVWord,hT,hTImage,hTr,hMarked,hTail⟩ :=
    opening_zero_positive_low_one_small V R e he hV hVImage hVr hVTerminal hVMap
  have hWord : X=3::11::9::10::T := by rw [hXWord,hUWord,hVWord]
  exact ⟨heOne,T,hWord,hT,hTImage,hTr,hMarked,hTail⟩

#print axioms opening_zero_positive_low_one_small
#print axioms opening_one_fourteen_ten_three_small
end B537OpeningOneThreeSmall
end UniformCapLeftTailDynamics
