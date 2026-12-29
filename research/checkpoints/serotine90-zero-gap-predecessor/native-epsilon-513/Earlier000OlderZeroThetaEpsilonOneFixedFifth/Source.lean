import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneThird

/-! SOURCE_ONLY_UNCOMPILED.
The remaining epsilon1 reflected bit is one. Preserve the complete third-zero
result and its SAME actual flat predecessor, with all original port relations. -/
namespace P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceNineReturnSlice (overflow_uncons growing_four_frame)
open Actual196FourteenSourceEighteenOneGrowing
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneThird
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The next coefficient after this growing prefix cannot be below five. -/
theorem seven_eleven_eleven_thirteen_fifth_lower
    (v : Nat) (s : List Nat)
    (h : OverflowTail [11,11,13,v] s 16 1 1) : 5 ≤ v := by
  obtain ⟨A,p,s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨r0,hr0,hrev0⟩ := tail0.outer_carry
  obtain ⟨hAform,hAlow⟩ := growing_source_balance 7 4 1 A p r0
    (by decide) (by decide) (by decide) hA hp hr0 hy0 hv0 hrev0
  rw [hAlow,hAform] at tail0
  obtain ⟨B,q,s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨hBform,hBlow⟩ := growing_source_balance 4 7 p B q r1
    (by decide) (by decide) hp hB hq hr1 hy1 hv1 hrev1
  rw [hBlow,hBform] at tail1
  obtain ⟨C,r,s3,_hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨hCform,hClow⟩ := growing_source_balance 7 6 q C r r2
    (by decide) (by decide) hq hC hr hr2 hy2 hv2 hrev2
  rw [hClow,hCform] at tail2
  obtain ⟨D,z,_s4,_hs3,_hD,hz,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hbound := growing_output_bounds 6 r v D z hr hz hy3 hv3
  omega

/-- The accepted actual seven-high predecessor carries the fifth lower bound. -/
theorem actual_seven_eleven_eleven_thirteen_fifth_lower
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [7,11,11,13,v]) : 5 ≤ v := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 11 at h1
  obtain ⟨e,K,he,_hw,hcols,ho,hKL⟩ :=
    actual_seven_high_growing_predecessor t L 11 d (by omega) hd h0 h1 (Or.inl rfl)
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have himage : wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  have hip := himage.trans hp
  have hip4 : wordPrefix (nextColumns q K) 4 = [7,11,11,13] := by
    have hh := congrArg (fun xs : List Nat => xs.take 4) hip
    exact hh
  have hhead : q 0 = 16 :=
    (growing_four_frame 7 11 11 13 (by decide) (by decide)
      q K hq (by omega) ho hip4).1
  have htail := actual_overflowTail q K 1 4 hq (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 4 = [11,11,13,v] at hrest
  rw [hrest,hhead] at htail
  exact seven_eleven_eleven_thirteen_fifth_lower v _ htail

/-- The complete earlier result and its SAME H are retained with fixed fifth. -/
theorem actual_zero_theta_epsilon_one_fixed_fifth
    (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hPorts : SixNineZeroThetaGrowingPorts (columnSum d L) L 1) :
    ((SixNineZeroThetaGrowingPorts (columnSum d L) L 1 ∧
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
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
    ∃ e K,
      ((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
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
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5] := by
  have hOld := actual_zero_theta_epsilon_one_third_zero_bit t L d hL hd hPorts
  have hKeep := hOld
  obtain ⟨e,K,hInherited,hThird,hLow4,hG5,hno5,hH5⟩ := hOld.2
  have hWitness : (Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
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
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)] :=
    ⟨hInherited,hThird,hLow4,hG5,hno5,hH5⟩
  let q := columnSum d L
  have hq : Admissible L q := canonical_admissible _ _ _ hd
  have hdBound := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (Nat.sub_le L 4)
  have hKL := hInherited.2.1
  have hbound := actual_seven_eleven_eleven_thirteen_fifth_lower
    (t-1) K (5*DecimalDigits.carry q (L-4)) e (by omega) hInherited.1 hH5
  have hLast : DecimalDigits.carry q (L-4) = 1 := by omega
  change DecimalDigits.carry (columnSum d L) (L-4) = 1 at hLast
  have hLow5 : DecimalDigits.carry q 5 = DecimalDigits.carry q (L-4) := by
    rcases hPorts.2.2.2.2 with hZero | hOne
    · have hBad := hZero.1
      omega
    · exact hOne.2.2.2.2.2.2
  refine ⟨hKeep,e,K,hWitness,hLast,hLow5.trans hLast,?_,?_,?_⟩
  · simpa only [hLast,Nat.mul_one] using hG5
  · simpa only [hLast,Nat.mul_one] using hno5
  · simpa only [hLast,Nat.mul_one] using hH5

#print axioms seven_eleven_eleven_thirteen_fifth_lower
#print axioms actual_seven_eleven_eleven_thirteen_fifth_lower
#print axioms actual_zero_theta_epsilon_one_fixed_fifth
end P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth
