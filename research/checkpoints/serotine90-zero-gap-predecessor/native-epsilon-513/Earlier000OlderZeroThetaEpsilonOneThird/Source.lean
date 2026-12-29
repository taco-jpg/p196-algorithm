import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneActual
import P196.Direct196Nongrowth.Earlier000SevenElevenElevenSeventeenFifth

/-! SOURCE_ONLY_UNCOMPILED.
Retain the entire earlier epsilon1 result and its SAME flat predecessor.
The next reflected bit is zero because its one case forces H fifth10/15
after H[7,11,11,17], contradicted by the exact actual fifth-column bound. -/
namespace P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneThird
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice (nongrowing_uncons nongrowing_prefix)
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneActual
open P196.Direct196Nongrowth.Earlier000SevenElevenElevenSeventeenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Exact five-column flat inverse, using the accepted scalar inverse API. -/
theorem nongrowing_fifteen_three_four_bit_tail
    (b c : Nat) (s : List Nat) (hb : b < 2) (hc : c < 2)
    (h : NoOverflow [15,3,4,7+9*b,2+9*c] s 0 0) :
    s = [7,11,11,13+4*b,10*b+5*c] := by
  obtain ⟨A,u,s1,hs0,hA,hu,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hAdata := nongrowing_inverse_unique 15 A 0 0 u
    (by decide) (by decide) (by decide) hA (by decide) hu hy0 hv0
  have hA7 : A = 7 := by simpa using hAdata.1
  have hu1 : u = 1 := by simpa using hAdata.2.1
  rw [hAdata.2.2,hu1] at tail0
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hBdata := nongrowing_inverse_unique 3 B 0 1 v
    (by decide) (by decide) (by decide) hB (by decide) hv hy1 hv1
  have hB11 : B = 11 := by simpa using hBdata.1
  have hv1bit : v = 1 := by simpa using hBdata.2.1
  rw [hBdata.2.2,hv1bit] at tail1
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hCdata := nongrowing_inverse_unique 4 C 1 1 w
    (by decide) (by decide) (by decide) hC (by decide) hw hy2 hv2
  have hC11 : C = 11 := by simpa using hCdata.1
  have hw1 : w = 1 := by simpa using hCdata.2.1
  rw [hCdata.2.2,hw1] at tail2
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hDdata := nongrowing_inverse_unique (7+9*b) D 1 1 z
    (by omega) (by omega) (by omega) hD (by decide) hz hy3 hv3
  have hDformula := hDdata.1
  have hzformula := hDdata.2.1
  have hDform : D = 13+4*b := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> omega
  have hzform : z = b := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> omega
  rw [hDdata.2.2,hzform] at tail3
  obtain ⟨E,n,s5,hs4,hE,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hEdata := nongrowing_inverse_unique (2+9*c) E 1 b n
    (by omega) (by omega) (by omega) hE (by decide) hn hy4 hv4
  have hEformula := hEdata.1
  have hEform : E = 10*b+5*c := by
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,hA7,hB11,hC11,hDform,hEform]

/-- Attach the third-zero-bit conclusion to the SAME complete H history. -/
theorem actual_zero_theta_epsilon_one_third_zero_bit
    (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hPorts : SixNineZeroThetaGrowingPorts (columnSum d L) L 1) :
    (SixNineZeroThetaGrowingPorts (columnSum d L) L 1 ∧
    DecimalDigits.carry (columnSum d L) (L-1) = 0 ∧
    DecimalDigits.carry (columnSum d L) (L-2) = 0 ∧
    DecimalDigits.carry (columnSum d L) 2 = 0 ∧
    DecimalDigits.carry (columnSum d L) 3 = 0 ∧
    wordPrefix (columnSum d L) 3 = [15,3,4] ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
    ∃ e K,
      (Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)] := by
  have hOld := actual_zero_theta_epsilon_one_leading_zero_bits
    t L d (by omega) hd hPorts
  have hOldKeep := hOld
  obtain ⟨_hRaw,_ha0,_hb0,_hl2,_hl3,hG3,e,K,he,hKL,hwidth,hcols,hzero,hno4,hH3⟩ := hOld
  let q := columnSum d L
  let p := columnSum e K
  have hq : Admissible L q := canonical_admissible _ _ _ hd
  have hp : Admissible K p := canonical_admissible _ _ _ he
  have hcBound := DecimalDigits.carry_bounded q L hq.2.2.1 (L-3) (Nat.sub_le L 3)
  have hdBound := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (Nat.sub_le L 4)
  have hTail : q 3 = 7+9*DecimalDigits.carry q (L-3) ∧
      DecimalDigits.carry q 4 = DecimalDigits.carry q (L-3) ∧
      q 4 = 2+9*DecimalDigits.carry q (L-4) ∧
      DecimalDigits.carry q 5 = DecimalDigits.carry q (L-4) := by
    rcases hPorts.2.2.2.2 with hZero | hOne
    · have hBad := hZero.1
      omega
    · exact hOne.2.2.2
  have hG0 := congrArg (fun xs : List Nat => xs.getD 0 0) hG3
  have hG1 := congrArg (fun xs : List Nat => xs.getD 1 0) hG3
  have hG2 := congrArg (fun xs : List Nat => xs.getD 2 0) hG3
  change q 0 = 15 at hG0
  change q 1 = 3 at hG1
  change q 2 = 4 at hG2
  have hG5 : wordPrefix q 5 =
      [15,3,4,7+9*DecimalDigits.carry q (L-3),2+9*DecimalDigits.carry q (L-4)] := by
    change [q 0,q 1,q 2,q 3,q 4] = _
    rw [hG0,hG1,hG2,hTail.1,hTail.2.2.1]
  have himage : wordPrefix (nextColumns p K) 5 = wordPrefix q 5 := by
    change [nextColumns p K 0,nextColumns p K 1,nextColumns p K 2,
      nextColumns p K 3,nextColumns p K 4] = [q 0,q 1,q 2,q 3,q 4]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  have hno5 := nongrowing_prefix p K 5
    [15,3,4,7+9*DecimalDigits.carry q (L-3),2+9*DecimalDigits.carry q (L-4)]
    hp (by omega) hzero (himage.trans hG5)
  have hH5 := nongrowing_fifteen_three_four_bit_tail
    (DecimalDigits.carry q (L-3)) (DecimalDigits.carry q (L-4))
    (wordPrefix p 5) (by omega) (by omega) hno5
  have hcZero : DecimalDigits.carry q (L-3) = 0 := by
    by_cases hcZero : DecimalDigits.carry q (L-3) = 0
    · exact hcZero
    · have hcOne : DecimalDigits.carry q (L-3) = 1 := by omega
      have hH17 : wordPrefix p 5 =
          [7,11,11,17,10+5*DecimalDigits.carry q (L-4)] := by
        simpa only [hcOne,Nat.mul_one] using hH5
      have hbound := actual_seven_eleven_eleven_seventeen_fifth_upper
        (t-1) K (10+5*DecimalDigits.carry q (L-4)) e (by omega) he hH17
      omega
  have hLow4 : DecimalDigits.carry q 4 = 0 := hTail.2.1.trans hcZero
  refine ⟨hOldKeep,e,K,⟨he,hKL,hwidth,hcols,hzero,hno4,hH3⟩,hcZero,hLow4,?_,?_,?_⟩
  · simpa only [hcZero,Nat.mul_zero,Nat.add_zero] using hG5
  · simpa only [hcZero,Nat.mul_zero,Nat.add_zero] using hno5
  · simpa only [hcZero,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hH5

#print axioms nongrowing_fifteen_three_four_bit_tail
#print axioms actual_zero_theta_epsilon_one_third_zero_bit
end P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneThird
