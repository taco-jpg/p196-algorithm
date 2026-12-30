import P196.N152CarrySeparation.NeutralRunInverse
import P196.N152CarrySeparation.SevenFrameLiteralBridge

/-! Exact raw phase43 alignment of the prefix [6,7,9].
The complete arbitrary suffix Z remains aligned at inlets zero/zero.
Its own reflected carry controls both variable output coordinates.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseFortyThreeAlignedImage

theorem phase43_six_seven_nine_aligned_image
    (Z : List Nat) (hZ : bounded Z) :
    let mu := exitCarry Z.reverse 0
    mu≤1 ∧
      aligned ([6,7,9]++Z) 0 0=
        [12,14+mu,18-9*mu]++aligned Z 0 0 := by
  dsimp only
  have hMu : exitCarry Z.reverse 0≤1 :=
    exit_bound Z.reverse 0 (by decide)
      (fun x hx => hZ x (List.mem_reverse.mp hx))
  refine ⟨hMu,?_⟩
  have hReverseNine :
      exitCarry (9::Z).reverse 0=exitCarry Z.reverse 0 := by
    rw [List.reverse_cons, exit_append]
    change (9+exitCarry Z.reverse 0)/10=exitCarry Z.reverse 0
    omega
  have hReverseSeven : exitCarry (7::9::Z).reverse 0=0 := by
    rw [List.reverse_cons, exit_append]
    change (7+exitCarry (9::Z).reverse 0)/10=0
    rw [hReverseNine]
    omega
  have hSecondHead :
      7+(7+exitCarry Z.reverse 0)%10=14+exitCarry Z.reverse 0 := by omega
  have hThirdHead :
      9+(9+exitCarry Z.reverse 0)%10=18-9*exitCarry Z.reverse 0 := by omega

  have hCut1 :
      aligned (6::7::9::Z) 0 0=
        12::aligned (7::9::Z) 0 0 := by
    simpa only [hReverseSeven, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] using
      (aligned_cons 6 (7::9::Z) 0 0)
  have hCut2 :
      aligned (7::9::Z) 0 0=
        (14+exitCarry Z.reverse 0)::aligned (9::Z) 0 0 := by
    simpa only [hReverseNine, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv,
      hSecondHead] using (aligned_cons 7 (9::Z) 0 0)
  have hCut3 :
      aligned (9::Z) 0 0=
        (18-9*exitCarry Z.reverse 0)::aligned Z 0 0 := by
    simpa only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv,
      hThirdHead] using (aligned_cons 9 Z 0 0)
  change aligned (6::7::9::Z) 0 0=
    12::(14+exitCarry Z.reverse 0)::(18-9*exitCarry Z.reverse 0)::
      aligned Z 0 0
  rw [hCut1, hCut2, hCut3]

#print axioms phase43_six_seven_nine_aligned_image
end B581U9SevenPhaseFortyThreeAlignedImage
end UniformCapLeftTailDynamics
