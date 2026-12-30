import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact phase10 successor at source15 or16, with original low1,
source reverse1, and natural balance3. The actual next inlet is1;
all complete target and reflected1 suffixes remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseTenFifteenSixteenCut

theorem phase10_fifteen_sixteen_complete_cut
    (e : Nat) (C D : List Nat) (he : e=15 ∨ e=16)
    (hMap : AlignedPaddedState (e::C) (D++[10]) 1 1 1 3 4 1) :
    ∃ d J, D=d::J ∧ d=2*e+exitCarry C.reverse 1-25 ∧
      AlignedPaddedState C (J++[10]) 1 1 1 (d-3) 4 (exitCarry C.reverse 1) ∧
      paddedScan (aligned C 1 1) 1 1
        (2*e+exitCarry C.reverse 1-29+exitCarry (aligned C 1 1).reverse 1) 4=
        J++[10] := by
  have hC : bounded C := fun z hz =>
    hMap.source_bounded z (List.mem_cons_of_mem e hz)
  let s := exitCarry C.reverse 1
  have hs : s≤1 := exit_bound C.reverse 1 (by decide)
    (fun z hz => hC z (List.mem_reverse.mp hz))
  let g := 2*e+s-19
  let G := aligned C 1 1
  have hSourceForward : (e+1)/10=1 := by omega
  have hImageHead : (e+1)%10+(e+exitCarry C.reverse 1)%10=g := by
    change (e+1)%10+(e+s)%10=2*e+s-19
    omega
  have hImage : aligned (e::C) 1 1=g::G := by
    simp only [aligned_cons,hSourceForward,hImageHead,G]
  have hG : bounded G := fun z hz => hMap.image_bounded z
    (by rw [hImage]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hg : 11≤g ∧ g≤14 := by dsimp only [g]; omega
  have hImageCell : (g+u)/10=1 := by omega
  have hImageReverse : exitCarry (aligned (e::C) 1 1).reverse 1=1 := by
    simpa only [hImage,List.reverse_cons,exit_append,exitCarry,u] using hImageCell
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hMap.scan
  have hBalanceFour : p+i=4 := by
    simpa only [hImageReverse,Nat.reduceAdd] using hBalance
  have hHeadValue : (g+i)%10+p=2*e+s-25 := by dsimp only [g] at hg ⊢; omega
  have hNextInlet : (g+i)/10=1 := by omega
  have hNextPad : (g+exitCarry G.reverse 1)%10=
      2*e+s-29+exitCarry G.reverse 1 := by
    change (g+u)%10=2*e+s-29+u
    dsimp only [g]
    omega
  obtain ⟨d,J,hDword⟩ : ∃ d J, D=d::J := by
    cases D with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hScan
      have hBad : 2*e+s-25=10 := by
        simpa only [hImage,padded_scan_cons,hHeadValue,List.nil_append,
          List.headD_cons] using hh
      omega
    | cons d J => exact ⟨d,J,rfl⟩
  have hdValue : d=2*e+s-25 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hScan
    have hForward : 2*e+s-25=d := by
      simpa only [hImage,padded_scan_cons,hHeadValue,hDword,List.cons_append,
        List.headD_cons] using hh
    exact hForward.symm
  have hNext : paddedScan (aligned C 1 1) 1 1
      (2*e+exitCarry C.reverse 1-29+exitCarry (aligned C 1 1).reverse 1) 4=
      J++[10] := by
    have hh := congrArg List.tail hScan
    simpa only [hImage,padded_scan_cons,hNextInlet,hNextPad,hDword,
      List.cons_append,List.tail_cons,G,s] using hh
  have hState : AlignedPaddedState C (J++[10]) 1 1 1 (d-3) 4
      (exitCarry C.reverse 1) :=
    { source_bounded := hC
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hs
      scan := ⟨1,2*e+exitCarry C.reverse 1-29+
        exitCarry (aligned C 1 1).reverse 1,by decide,by
          change (2*e+s-29+u)+1=d-3+u
          omega,hNext⟩ }
  exact ⟨d,J,hDword,hdValue,hState,hNext⟩

end B581Row107PhaseTenFifteenSixteenCut
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseTenFifteenSixteenCut.phase10_fifteen_sixteen_complete_cut
