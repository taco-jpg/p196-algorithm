import P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder
import P196.Direct196Nongrowth.TenNinePairInterruption

/-! SOURCE_ONLY_UNCOMPILED. Reuse the mixed-small full13 at the SAME arbitrary even first-exit return. Both return positions and free following reflected ports remain. -/
namespace P196.Direct196Nongrowth.EvenExitIncomingSmallReturn

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def IncomingSmallReturn (p u : Nat → Nat) (N j : Nat) : Prop :=
  (u (j + 1) ≤ 8 ∧ p (j + 1) = u (j + 1) + 10 ∧
    carry p (j + 2) = 1) ∨
  (u (j + 1) = 9 ∧ p (j + 1) = 9 ∧ carry p (j + 2) = 0 ∧
    backCarry p N (j + 2) = 1 ∧ u (j + 2) ≤ 8 ∧
    p (j + 2) = u (j + 2) + 10 ∧ carry p (j + 3) = 1)

theorem even_exit_incoming_small_return
    (p u : Nat → Nat) (N j : Nat)
    (hp : Admissible N p) (hGrow : carry p N = 1)
    (hMap : ∀ i, i < N + 1 → nextColumns p N i = u i)
    (hRoom : 0 < j ∧ j + 2 < N)
    (hPrevious : p j = 9) (hLower : carry p (j + 1) = 0)
    (hBack : backCarry p N j = 1)
    (hNextBack : backCarry p N (j + 1) = 1)
    (hReturn : P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn u (N + 1) j) :
    IncomingSmallReturn p u N j := by
  rcases hReturn with ⟨_, _, hSmall | hDelayed⟩
  · have hProfile :=
      P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder.growing_nine_mixed_small_profile
        p u N (j + 1) hp ⟨by omega, by omega⟩ hGrow (hMap (j + 1) (by omega))
        hPrevious hLower hBack hNextBack hSmall.1
    exact Or.inl ⟨hSmall.1, hProfile.1, hProfile.2⟩
  · rcases hDelayed with ⟨hNine, _, _, hSmall, _⟩
    have hGrowth := next_column_overflow_interior p N (j + 1)
      (by omega) (by omega) hp.2.2.2.1 hGrow
    have hIndex : N - (j + 1) + 1 = N - j := by omega
    rw [hIndex] at hGrowth
    change nextColumns p N (j + 1) +
        10 * (carry p (j + 2) + backCarry p N j) =
      p (j + 1) + p j + carry p (j + 1) + backCarry p N (j + 1) at hGrowth
    rw [hMap (j + 1) (by omega), hNine, hPrevious, hLower, hBack, hNextBack]
      at hGrowth
    have hBound := hp.2.2.1 (j + 1) (by omega)
    have hNinePorts : p (j + 1) = 9 ∧ carry p (j + 2) = 0 := by omega
    have hReflect := back_column_equation p N (j + 1) hp.2.2.2.1 (by omega)
    have hAfterBound := carry_bounded p N hp.2.2.1
      (N - (j + 2)) (Nat.sub_le _ _)
    change backCarry p N (j + 2) ≤ 1 at hAfterBound
    have hAfterBack : backCarry p N (j + 2) = 1 := by
      rw [hNinePorts.1, hNextBack] at hReflect
      omega
    have hProfile :=
      P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder.growing_nine_mixed_small_profile
        p u N (j + 2) hp ⟨by omega, hRoom.2⟩ hGrow (hMap (j + 2) (by omega))
        hNinePorts.1 hNinePorts.2 hNextBack hAfterBack hSmall
    exact Or.inr ⟨hNine, hNinePorts.1, hNinePorts.2, hAfterBack,
      hSmall, hProfile.1, hProfile.2⟩

#print axioms even_exit_incoming_small_return
end P196.Direct196Nongrowth.EvenExitIncomingSmallReturn
