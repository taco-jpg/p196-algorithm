import P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar
import P196.Direct196Nongrowth.Earlier000SevenFourSixthPhysical

/-! SOURCE_ONLY_UNCOMPILED.
Original-row Q->U growth and G->E terminal constraints exclude U5=7.
The K=7 reflected boundary is discharged before any Q index7 emission.
The original G start5 nine-tail theorem is reused unchanged. -/
namespace P196.Direct196Nongrowth.Earlier000SevenSevenSixthPhysical
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar
open P196.Direct196Nongrowth.Earlier000SevenFourSixthScalar
open P196.Direct196Nongrowth.Earlier000SevenFourSixthPhysical
open P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem physical_growing_seven_next_ports
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hK : 7 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hQ0 : q 0 = 10) (hQ4 : q 4 = 0) (hLow5 : carry q 5 = 0) (hU5 : u 5 = 7) :
    (q 5 = 7 ∨ q 5 = 16) ∧ 6 ≤ u 6 ∧
    (u 6 = 6 → 8 ≤ K ∧ q 5 = 16 ∧ q 6 = 9 ∧
      carry q (K - 7) = 0 ∧ 9 ≤ u 7) := by
  have h4K : 4 < K := by omega
  have h5K : 5 < K := by omega
  have h6K : 6 < K := by omega
  have h5L : 5 < L := by omega
  have h6L : 6 < L := by omega
  have hLow6 : carry q 6 = q 5 / 10 := by
    change (q 5 + carry q 5) / 10 = q 5 / 10
    rw [hLow5, Nat.add_zero]
  have hBack : carry q (K - 5) = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hDelay4 : extended q K (K - 5) = carry q (K - 5) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ4, Nat.zero_add] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hInput : 7 = q 5 % 10 + carry q (K - 5) % 10 := by
    simpa only [hDelay4, hLow5, Nat.add_zero, hMap 5 h5L, hU5] using
      folded_emission_overflow q K 5 h5K hGrow
  have hDelay5 : extended q K (K - 6) = (q 5 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hNext : u 6 = (q 6 + q 5 / 10) % 10 + (q 5 + carry q (K - 6)) % 10 := by
    simpa only [hDelay5, hLow6, hMap 6 h6L] using
      folded_emission_overflow q K 6 h6K hGrow
  have hLower := growing_seven_next_lower (q 5) (q 6) (carry q (K - 6))
    (carry q (K - 5)) (u 6) (hq.2.2.1 5 h5K)
    (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
    (carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5))
    hBack hInput hNext
  refine ⟨hLower.1, hLower.2, ?_⟩
  intro hU6
  have hReverse6 : carry q (K - 6) = (q 6 + carry q (K - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 6 h6K hq.2.2.2.1).2
  have hNextSix : 6 = (q 6 + q 5 / 10) % 10 +
      (q 5 + carry q (K - 6)) % 10 := by
    simpa only [hU6] using hNext
  obtain ⟨hQ5, hQ6, _hBack6, hBack7⟩ := seven_then_six_ports
    (q 5) (q 6) (carry q (K - 6)) (carry q (K - 7))
    hLower.1 (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
    hReverse6 hNextSix
  have hKNotSeven : K ≠ 7 := by
    intro hKSeven
    have hSym := hq.2.2.2.1 6 h6K
    have hFalse : (9 : Nat) = 10 := by
      simpa only [hKSeven, Nat.reduceSub, hQ6, hQ0] using hSym
    cases hFalse
  have hK8 : 8 ≤ K := by omega
  have h7K : 7 < K := by omega
  have h7L : 7 < L := by omega
  have hDelay6 : extended q K (K - 7) = 9 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ6, hBack7,
      Nat.add_zero, Nat.reduceMod] using
      folded_delay_update q K 6 h6K hq.2.2.2.1
  have hOutput7 : u 7 = (q 7 + carry q 7) % 10 + 9 := by
    simpa only [hDelay6, hMap 7 h7L] using
      folded_emission_overflow q K 7 h7K hGrow
  exact ⟨hK8, hQ5, hQ6, hBack7, by omega⟩

theorem physical_seven_seven_sixth_impossible
    (u g : Nat → Nat) (L : Nat) (hu : Admissible L u) (hg : Admissible L g)
    (hL : 8 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hMapG : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns u L) L) L i = g i)
    (hGrow : carry g L = 1)
    (hcE : carry (nextColumns g L) (L + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g L) (L + 1)) (L + 1) = 0)
    (hHead : g 0 ≠ 9) (hState : SevenFourSeedState u g L)
    (hEBack5 : carry (nextColumns g L) (L - 4) = 0)
    (hU5 : u 5 = 7) (hU6 : 6 ≤ u 6) (hRaise : u 6 = 6 → 9 ≤ u 7)
    (hD5 : nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) 5 ≤ 9)
    (hD6 : nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) 6 ≤ 9) :
    False := by
  let v := nextColumns u L
  let r := nextColumns v L
  let e := nextColumns g L
  let b := nextColumns e (L + 1)
  let d := nextColumns b (L + 1)
  change carry v L = 0 at hcV
  change carry r L = 0 at hcR
  change carry e (L + 1) = 0 at hcE
  change carry b (L + 1) = 0 at hcB
  change carry e (L - 4) = 0 at hEBack5
  change d 5 ≤ 9 at hD5
  change d 6 ≤ 9 at hD6
  have hMap : ∀ i, i < L → nextColumns r L i = g i := hMapG
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
  have he : Admissible (L + 1) e := by
    simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using admissible_next g L hg
  have hb : Admissible (L + 1) b := by
    simpa only [nextWidth, hcE, if_true] using admissible_next e (L + 1) he
  obtain ⟨hULow5, hVLow5, hRLow5, _hVBack5, hRBack5,
    hG4, hGLow5, hELow5, hBLow5⟩ := hState
  have h4 : 4 < L := by omega
  have h5 : 5 < L := by omega
  have h6 : 6 < L := by omega
  have h7 : 7 < L := by omega
  have h5Next : 5 < L + 1 := by omega
  have h6Next : 6 < L + 1 := by omega
  have hI5 : L + 1 - 1 - 5 = L - 5 := by omega
  have hI6 : L + 1 - 1 - 6 = L - 6 := by omega
  have hBackIndex5 : L + 1 - 5 = L - 4 := by omega
  have hBackIndex6 : L + 1 - 6 = L - 5 := by omega
  have hX6 := carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hY6 := carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hZ6 := carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hRRBack5 : 0 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack5] using
      (folded_carry_transition r L 5 h5 hr.2.2.2.1).2
  have hUV5 : v 5 = 7 % 10 + (7 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hULow5, hU5, Nat.add_zero] using
      folded_emission_no_overflow u L 5 h5 hu.2.2.2.1 hcU
  have hVR5 : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 h5 hv.2.2.2.1 hcV
  have hRG5 : g 5 = (r 5 + 1) % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRLow5, hMap 5 h5] using
      folded_emission_no_overflow r L 5 h5 hr.2.2.2.1 hcR
  have hGBack5Bit := carry_bounded g L hg.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hGBack6Bit := carry_bounded g L hg.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hGReverse5 : carry g (L - 5) = (g 5 + carry g (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g L 5 h5 hg.2.2.2.1).2
  have hEReverse5 : 0 = (e 5 + carry e (L - 5)) / 10 := by
    simpa only [hBackIndex5, hI5, hEBack5] using
      (folded_carry_transition e (L + 1) 5 h5Next he.2.2.2.1).2
  have hDelayG4 : extended g L (L - 5) = (11 + carry g (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
      folded_delay_update g L 4 h4 hg.2.2.2.1
  have hGE5 : e 5 = (g 5 + 1) % 10 + (11 + carry g (L - 5)) % 10 := by
    simpa only [hDelayG4, hGLow5] using folded_emission_overflow g L 5 h5 hGrow
  obtain ⟨hV5, hR5, hG5, hUBack6, hVBack6, hRBack6, hE5⟩ :=
    seven_sixth_seed_ports (v 5) (r 5) (g 5) (e 5)
      (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
      (carry g (L - 5)) (carry g (L - 6)) (carry e (L - 5))
      hX6 hY6 hZ6 hGBack5Bit hGBack6Bit
      hRRBack5 hGReverse5 hEReverse5 hUV5 hVR5 hRG5 hGE5
  have hB5 : b 5 = (e 5 + 1) % 10 + (e 5 + carry e (L - 5)) % 10 := by
    simpa only [hI5, hELow5] using
      folded_emission_no_overflow e (L + 1) 5 h5Next he.2.2.2.1 hcE
  have hD5Eq : d 5 = (b 5 + 1) % 10 + (b 5 + carry b (L - 5)) % 10 := by
    simpa only [hI5, hBLow5] using
      folded_emission_no_overflow b (L + 1) 5 h5Next hb.2.2.2.1 hcB
  have hEBack6Bit := carry_bounded e (L + 1) he.2.2.1 (L - 5) (by omega)
  have hBBack6Bit := carry_bounded b (L + 1) hb.2.2.1 (L - 5) (by omega)
  have hTerminalSeed := terminal_nine_seed_low
    (carry g (L - 5)) (carry e (L - 5)) (carry b (L - 5))
    (e 5) (b 5) (d 5) hGBack5Bit hEBack6Bit hBBack6Bit hE5 hB5 hD5Eq hD5
  have hGBack5 : carry g (L - 5) = 0 := hTerminalSeed.1
  have hE5One : e 5 = 1 := hTerminalSeed.2.1
  have hGBack6 : carry g (L - 6) = 0 := by
    have hEq : 0 = (9 + carry g (L - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hGBack5, hG5] using
        (folded_carry_transition g L 5 h5 hg.2.2.2.1).2
    have hEq' : 0 = carry g (L - 6) := by
      simpa only [nine_bit (carry g (L - 6)) hGBack6Bit] using hEq
    exact hEq'.symm
  have hGLow6 : carry g 6 = 1 := by
    change (g 5 + carry g 5) / 10 = 1
    rw [hG5, hGLow5]
  have hEBack6 : carry e (L - 5) = 1 := by
    have hGeneral := growing_sixth_nine_output_reverse_one g e L (L + 1)
      hg he (by omega) rfl hGrow (fun _ _ => rfl) hHead hG5 hGLow6 hGBack6
    simpa only [hBackIndex6] using hGeneral
  have hB5Four : b 5 = 4 := by
    simpa only [hEBack6, Nat.reduceAdd] using hTerminalSeed.2.2.1
  have hBBack6 : carry b (L - 5) = 0 := by
    have hBound := hTerminalSeed.2.2.2
    rw [hEBack6] at hBound
    omega
  have hELow6 : carry e 6 = 0 := by
    change (e 5 + carry e 5) / 10 = 0
    rw [hE5One, hELow5]
  have hBLow6 : carry b 6 = 0 := by
    change (b 5 + carry b 5) / 10 = 0
    rw [hB5Four, hBLow5]
  have hDelayG5 : extended g L (L - 6) = 9 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5, hGBack6, Nat.add_zero,
      Nat.reduceMod] using folded_delay_update g L 5 h5 hg.2.2.2.1
  have hGE6 : e 6 = (g 6 + 1) % 10 + 9 := by
    simpa only [hDelayG5, hGLow6] using
      folded_emission_overflow g L 6 h6 hGrow
  have hULow6 : carry u 6 = 0 := by
    change (u 5 + carry u 5) / 10 = 0
    rw [hU5, hULow5]
  have hVLow6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    rw [hV5, hVLow5]
  have hRLow6 : carry r 6 = 1 := by
    change (r 5 + carry r 5) / 10 = 1
    rw [hR5, hRLow5]
  have hUReverse6 : 0 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUBack6] using
      (folded_carry_transition u L 6 h6 hu.2.2.2.1).2
  have hVReverse6 : 1 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack6] using
      (folded_carry_transition v L 6 h6 hv.2.2.2.1).2
  have hRReverse6 : 0 = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack6] using
      (folded_carry_transition r L 6 h6 hr.2.2.2.1).2
  have hUV6 : v 6 = u 6 % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hULow6, Nat.add_zero] using
      folded_emission_no_overflow u L 6 h6 hu.2.2.2.1 hcU
  have hVR6 : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow6, Nat.add_zero] using
      folded_emission_no_overflow v L 6 h6 hv.2.2.2.1 hcV
  have hRG6 : g 6 = (r 6 + 1) % 10 + (r 6 + carry r (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRLow6, hMap 6 h6] using
      folded_emission_no_overflow r L 6 h6 hr.2.2.2.1 hcR
  have hEReverse6 : 1 = (e 6 + carry e (L - 6)) / 10 := by
    simpa only [hBackIndex6, hI6, hEBack6] using
      (folded_carry_transition e (L + 1) 6 h6Next he.2.2.2.1).2
  have hB6 : b 6 = e 6 % 10 + (e 6 + carry e (L - 6)) % 10 := by
    simpa only [hI6, hELow6, Nat.add_zero] using
      folded_emission_no_overflow e (L + 1) 6 h6Next he.2.2.2.1 hcE
  have hBReverse6 : 0 = (b 6 + carry b (L - 6)) / 10 := by
    simpa only [hBackIndex6, hI6, hBBack6] using
      (folded_carry_transition b (L + 1) 6 h6Next hb.2.2.2.1).2
  have hD6Eq : d 6 = b 6 % 10 + (b 6 + carry b (L - 6)) % 10 := by
    simpa only [hI6, hBLow6, Nat.add_zero] using
      folded_emission_no_overflow b (L + 1) 6 h6Next hb.2.2.2.1 hcB
  have hERange := terminal_reverse_one_next_low
    (e 6) (b 6) (d 6) (carry e (L - 6)) (carry b (L - 6))
    (carry_bounded e (L + 1) he.2.2.1 (L - 6) (by omega))
    (carry_bounded b (L + 1) hb.2.2.1 (L - 6) (by omega))
    hEReverse6 hBReverse6 hB6 hD6Eq hD6
  obtain ⟨hU6Six, _hV6, _hR6, hUBack7, hVBack7, _hG6⟩ :=
    seven_next_middle_ports (u 6) (v 6) (r 6) (g 6) (e 6)
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7)) hU6
      (carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7))
      (carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7))
      (carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7))
      hUReverse6 hVReverse6 hRReverse6 hUV6 hVR6 hRG6 hGE6
      hERange.1 hERange.2
  have hU7Lower : 9 ≤ u 7 := hRaise hU6Six
  have hULow7 : carry u 7 = 0 := by
    change (u 6 + carry u 6) / 10 = 0
    rw [hU6Six, hULow6]
  have hUReverse7 : 0 = (u 7 + carry u (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUBack7] using
      (folded_carry_transition u L 7 h7 hu.2.2.2.1).2
  have hVReverse7 : 0 = (v 7 + carry v (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack7] using
      (folded_carry_transition v L 7 h7 hv.2.2.2.1).2
  have hUV7 : v 7 = u 7 % 10 + (u 7 + carry u (L - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hULow7, Nat.add_zero] using
      folded_emission_no_overflow u L 7 h7 hu.2.2.2.1 hcU
  exact zero_reverse_high_double_impossible (u 7) (v 7)
    (carry u (L - 8)) (carry v (L - 8))
    hU7Lower hUReverse7 hVReverse7 hUV7

#print axioms physical_growing_seven_next_ports
#print axioms physical_seven_seven_sixth_impossible
end P196.Direct196Nongrowth.Earlier000SevenSevenSixthPhysical
