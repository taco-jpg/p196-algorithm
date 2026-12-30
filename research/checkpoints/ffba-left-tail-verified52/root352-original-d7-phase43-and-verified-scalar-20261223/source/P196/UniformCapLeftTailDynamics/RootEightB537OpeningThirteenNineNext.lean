import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessNine

/-! Preserve the literal excess13,nine boundary while peeling the fixed
pad9 opening map. The independent zero image port is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningThirteenNineNext

theorem opening_thirteen_nine_fixed_pad_next
    (T R : List Nat) (d : Nat) (hd : d=12 ∨ d=16)
    (hT : bounded T)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hReverse : exitCarry T.reverse 1=0)
    (hImagePort : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0=0)
    (hTerminal : Terminal16State (13::9::(T++[10,13])) 3)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0 9 2=
      d::R) :
    ∃ y C, ((d=12 ∧ y=1) ∨ (d=16 ∧ y=3)) ∧ T=y::C ∧
      bounded C ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) ∧
      exitCarry C.reverse 1=0 ∧ Terminal16State (C++[10,13]) (y+1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) 0 0
        (2*y+1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0) 2=R := by
  cases T with
  | nil => simp only [List.reverse_nil,exitCarry] at hReverse
  | cons y C =>
    have hC : bounded C := fun a ha => hT a (List.mem_cons_of_mem y ha)
    let s := exitCarry C.reverse 1
    have hs : s≤1 := exit_bound C.reverse 1 (by decide)
      (fun a ha => hC a (List.mem_reverse.mp ha))
    have hSource : (y+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (y+1)%10+(y+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned C ((y+1)/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (y::C) 1 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImageCell : (g+u)/10=0 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u] using hImagePort
    have hHead : g%10+9=d := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using he
    have hScalar : s=0 ∧ ((d=12 ∧ y=1) ∨ (d=16 ∧ y=3)) := by
      dsimp [g] at hHead hImageCell
      rcases hd with hd | hd <;> omega
    have hLow : (y+1)/10=0 := by
      rcases hScalar.2 with hCase | hCase <;> omega
    have hGValue : g=2*y+1 := by
      dsimp [g]
      rcases hScalar.2 with hCase | hCase <;> omega
    have hGDiv : g/10=0 := by omega
    have hGMod : (g+u)%10=2*y+1+u := by omega
    have hCImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) := by
      simpa only [G,hLow] using hG
    have hCr : exitCarry C.reverse 1=0 := hScalar.1
    have hLiteral : Terminal16State (13::9::y::(C++[10,13])) 3 := by
      simpa only [List.cons_append] using hTerminal
    have hCTerminal : Terminal16State (C++[10,13]) (y+1) :=
      terminal16_excess_nine_low_step (C++[10,13]) 3 y
        (by rcases hScalar.2 with hCase | hCase <;> omega) hLiteral
    have hCut : paddedScan G (g/10) 0 ((g+u)%10) 2=R := by
      have he := congrArg List.tail hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.tail_cons,u] using he
    have hTail : paddedScan G 0 0 (2*y+1+u) 2=R := by
      simpa only [hGDiv,hGMod] using hCut
    have hFull : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) 0 0
        (2*y+1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0) 2=R := by
      simpa only [u,G,hLow] using hTail
    exact ⟨y,C,hScalar.2,rfl,hC,hCImage,hCr,hCTerminal,hFull⟩

#print axioms opening_thirteen_nine_fixed_pad_next
end B537OpeningThirteenNineNext
end UniformCapLeftTailDynamics
