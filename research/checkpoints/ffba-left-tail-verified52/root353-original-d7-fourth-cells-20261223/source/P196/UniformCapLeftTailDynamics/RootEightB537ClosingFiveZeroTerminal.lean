import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete closing cuts for the original P13/source5 continuation.
The source10 arm below retains its literal terminal0 excess marker;
it is not assigned a natural residual state. The normal source9
arm retains terminal9 and the actual low1/outer0 map.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ClosingFiveZeroTerminal

def TerminalZeroLowOneCases (M P : List Nat) : Prop :=
  ∃ T U, bounded T ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧ bounded U ∧
    ((M=9::T ∧ P=1::U ∧ exitCarry T.reverse 1=1 ∧
      Terminal16State (T++[10,13]) 9 ∧ Terminal16State (U++[10]) 0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=U) ∨
     (M=10::T ∧ P=2::U ∧ exitCarry T.reverse 1=0 ∧
      Terminal16State (10::(T++[10,13])) 0 ∧ Terminal16State (U++[10]) 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=U))

theorem terminal_zero_low_one_cases
    (M P : List Nat)
    (hM : bounded M)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned M 1 1))
    (hMr : exitCarry M.reverse 1=1)
    (hMTerminal : Terminal16State (M++[10,13]) 0)
    (hP : bounded P) (hPr : exitCarry P.reverse 0=0)
    (hPTerminal : Terminal16State (P++[10]) 1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned M 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned M 1 1).reverse 0) 2=P) :
    TerminalZeroLowOneCases M P := by
  have hMne : M≠[] := by
    intro hn
    have hLiteral : Terminal16State (10::[13]) 0 := by
      simpa only [hn,List.nil_append] using hMTerminal
    have hBound : bounded [13] := by
      intro z hz
      have hz13 : z=13 := by simpa only [List.mem_singleton] using hz
      subst z
      decide
    exact terminal16_excess_reverse_impossible [13] 0 hLiteral hBound (by rfl)
  obtain ⟨m,T,hMWord⟩ : ∃ m T, M=m::T := by
    cases M with
    | nil => exact False.elim (hMne rfl)
    | cons m T => exact ⟨m,T,rfl⟩
  have hT : bounded T := fun z hz => hM z
    (by rw [hMWord]; exact List.mem_cons_of_mem m hz)
  let s := exitCarry T.reverse 1
  have hs : s≤1 := exit_bound T.reverse 1 (by decide)
    (fun z hz => hT z (List.mem_reverse.mp hz))
  have hSource : (m+s)/10=1 := by
    simpa only [hMWord,List.reverse_cons,exit_append,exitCarry,s] using hMr
  have hm : m≤10 := by
    have hh := (terminal16_head_bounds (M++[10,13]) 0 hMTerminal).2
    simpa only [hMWord,List.cons_append,List.headD_cons,Nat.zero_add] using hh
  have hLiteral : Terminal16State (m::(T++[10,13])) 0 := by
    simpa only [hMWord,List.cons_append] using hMTerminal
  have hCases : (m=9 ∧ s=1) ∨ (m=10 ∧ s=0) := by
    have hRaw : (m=9 ∧ s=1) ∨ (m=10 ∧ s=0) ∨ (m=10 ∧ s=1) := by omega
    rcases hRaw with hNine | hTenZero | ⟨hmTen,hsOne⟩
    · exact Or.inl hNine
    · exact Or.inr hTenZero
    · have hBound : bounded (T++[10,13]) := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hT z hz
        · have hValues : z=10 ∨ z=13 := by
            simpa only [List.mem_cons,List.mem_singleton] using hz
          rcases hValues with rfl | rfl <;> decide
      have hPort : exitCarry (T++[10,13]).reverse 1=1 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.cons_append,List.nil_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv,s] using hsOne
      have hExcess : Terminal16State (10::(T++[10,13])) 0 := by
        simpa only [hmTen] using hLiteral
      exact False.elim (terminal16_excess_reverse_impossible
        (T++[10,13]) 0 hExcess hBound hPort)
  have hLow : (m+1)/10=1 := by omega
  let g := (m+1)%10+(m+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned M 1 1=g::G := by
    simp only [hMWord,aligned_cons,hLow,g,G,s]
  have hG : bounded G := fun z hz => hImage z
    (by rw [hAlign]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  rcases hCases with ⟨hmNine,hsOne⟩ | ⟨hmTen,hsZero⟩
  · have hg : g=0 := by
      dsimp only [g]
      omega
    have hReverse : u/10=0 := by omega
    have hPad : u%10=u := by omega
    let U := paddedScan G 0 0 u 2
    have hPWord : P=1::U := by
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hg,u,Nat.zero_add,Nat.add_zero,hReverse,hPad,Nat.reduceDiv,Nat.reduceMod,U]
        using hMap.symm
    have hU : bounded U := fun z hz => hP z
      (by rw [hPWord]; exact List.mem_cons_of_mem 1 hz)
    have hTTerminal : Terminal16State (T++[10,13]) 9 :=
      terminal16_normal_step (T++[10,13]) 0 9
        (by simpa only [hmNine] using hLiteral) (by decide) (by decide)
    have hUTerminal : Terminal16State (U++[10]) 0 :=
      terminal16_normal_step (U++[10]) 1 1
        (by simpa only [hPWord,List.cons_append] using hPTerminal)
        (by decide) (by decide)
    exact ⟨T,U,hT,hG,hU,Or.inl
      ⟨by rw [hMWord,hmNine],hPWord,hsOne,hTTerminal,hUTerminal,rfl⟩⟩
  · have hg : g=1 := by
      dsimp only [g]
      omega
    have hReverse : (1+u)/10=0 := by omega
    have hPad : (1+u)%10=1+u := by omega
    let U := paddedScan G 0 0 (1+u) 2
    have hPWord : P=2::U := by
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hg,u,hReverse,hPad,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,U]
        using hMap.symm
    have hU : bounded U := fun z hz => hP z
      (by rw [hPWord]; exact List.mem_cons_of_mem 2 hz)
    have hMarker : Terminal16State (10::(T++[10,13])) 0 := by
      simpa only [hmTen] using hLiteral
    have hUTerminal : Terminal16State (U++[10]) 1 :=
      terminal16_normal_step (U++[10]) 1 2
        (by simpa only [hPWord,List.cons_append] using hPTerminal)
        (by decide) (by decide)
    exact ⟨T,U,hT,hG,hU,Or.inr
      ⟨by rw [hMWord,hmTen],hPWord,hsZero,hMarker,hUTerminal,rfl⟩⟩

def ClosingFiveCases (L P : List Nat) : Prop :=
  ∃ M, bounded M ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned M 1 1) ∧
    ((L=10::M ∧ exitCarry M.reverse 1=1 ∧
      Terminal16State (M++[10,13]) 0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned M 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned M 1 1).reverse 0) 2=P ∧
      TerminalZeroLowOneCases M P) ∨
     (L=15::M ∧ exitCarry M.reverse 1=0 ∧
      Terminal16State (M++[10,13]) 5 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned M 1 1) 1 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned M 1 1).reverse 0) 2=P))

theorem closing_source_five_cases
    (L P : List Nat)
    (hStart : AlignedPaddedState L (5::P) 0 1 0 4 2 1)
    (hTerminal : Terminal16State (L++[10,13]) 10)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 0 0
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=5::P)
    (hP : bounded P) (hPr : exitCarry P.reverse 0=0)
    (hPTerminal : Terminal16State (P++[10]) 1) :
    ClosingFiveCases L P := by
  have hPne : P≠[] := by
    intro hn
    have hh := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_cons,List.length_nil] at hh
    have hLength : L.length=0 := by omega
    have hLNil : L=[] := List.length_eq_zero.mp hLength
    have hLiteral : Terminal16State (10::[13]) 10 := by
      simpa only [hLNil,List.nil_append] using hTerminal
    have hNext : Terminal16State [13] 0 :=
      terminal16_normal_step [13] 10 10 hLiteral (by decide) (by decide)
    have hBad := (terminal16_head_bounds [13] 0 hNext).2
    simp only [List.cons_append,List.headD_cons,Nat.zero_add] at hBad
    omega
  obtain ⟨l,M,s,k,hLWord,hl,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step L P 0 1 0 4 2 1 1
      hStart hPne (by decide) (by decide)
  have hCases : (l=10 ∧ s=1) ∨ (l=15 ∧ s=0) := by omega
  have hLow : l/10=1 := by omega
  let g := l%10+(l+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned M 1 1
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned L 0 1=g::G := by
    simp only [hLWord,aligned_cons,hAfter.source_reverse,Nat.add_zero,hLow,g,G]
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hAfter.image_bounded z (List.mem_reverse.mp hz))
  have hTail : paddedScan G (g/10) 0 ((g+u)%10) 2=P := by
    have hh := congrArg List.tail hMap
    rw [hAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.tail_cons,u] using hh
  have hLiteral : Terminal16State (l::(M++[10,13])) 10 := by
    simpa only [hLWord,List.cons_append] using hTerminal
  rcases hCases with ⟨hlTen,hsOne⟩ | ⟨hlFifteen,hsZero⟩
  · have hg : g=1 := by
      dsimp only [g]
      omega
    have hPad : (g+u)%10=1+u := by omega
    have hForward : g/10=0 := by omega
    have hNextMap : paddedScan G 0 0 (1+u) 2=P := by
      simpa only [hForward,hPad] using hTail
    have hMr : exitCarry M.reverse 1=1 := hAfter.source_reverse.trans hsOne
    have hMT : Terminal16State (M++[10,13]) 0 :=
      terminal16_normal_step (M++[10,13]) 10 10
        (by simpa only [hlTen] using hLiteral) (by decide) (by decide)
    have hNext := terminal_zero_low_one_cases M P
      hAfter.source_bounded hAfter.image_bounded hMr hMT hP hPr hPTerminal hNextMap
    exact ⟨M,hAfter.source_bounded,hAfter.image_bounded,Or.inl
      ⟨by rw [hLWord,hlTen],hMr,hMT,hNextMap,hNext⟩⟩
  · have hg : g=10 := by
      dsimp only [g]
      omega
    have hPad : (g+u)%10=u := by omega
    have hForward : g/10=1 := by omega
    have hNextMap : paddedScan G 1 0 u 2=P := by
      simpa only [hForward,hPad] using hTail
    have hMr : exitCarry M.reverse 1=0 := hAfter.source_reverse.trans hsZero
    have hMT : Terminal16State (M++[10,13]) 5 :=
      terminal16_normal_step (M++[10,13]) 10 15
        (by simpa only [hlFifteen] using hLiteral) (by decide) (by decide)
    exact ⟨M,hAfter.source_bounded,hAfter.image_bounded,Or.inr
      ⟨by rw [hLWord,hlFifteen],hMr,hMT,hNextMap⟩⟩

#print axioms terminal_zero_low_one_cases
#print axioms closing_source_five_cases
end B537ClosingFiveZeroTerminal
end UniformCapLeftTailDynamics
