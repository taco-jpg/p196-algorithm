import P196.Direct196Nongrowth.GrowingOneFreeFutureJoinedRange
import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet

/-! SOURCE_ONLY_UNCOMPILED. The entire joined35 result is retained. The conditional S=11 consequence uses an explicit SAME whole Q-to-S map and the existing stronger one-back theorem; no new ray induction is introduced. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingOneFreeFutureFollowingPorts

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

theorem growing_one_eleven_following_reflected_zero
    (d u r q s v w : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hv : Admissible (N+1) v) (hw : Admissible (N+1) w)
    (hRoom : 0<i ∧ i<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0) (hRNG : carry r N=0)
    (hQGrow : carry q N=1)
    (hSNG : carry s (N+1)=0) (hVNG : carry v (N+1)=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i) (hQS : nextColumns q N i=s i)
    (hSV : nextColumns s (N+1) i=v i) (hVW : nextColumns v (N+1) i=w i)
    (hQPrevious : q (i-1)=1)
    (hDURLow : carry d i=1 ∧ carry u i=1 ∧ carry r i=0)
    (hQSVLow : carry q i=0 ∧ carry s i=1 ∧ carry v i=0)
    (hDURBack : backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0)
    (hQWBack : backCarry q N (i-1)=0 ∧ backCarry w (N+1) i=0)
    (hGuard : (s i%5=0 ∨
      (s i%5=1 ∧ 2*(carry s i+backCarry s (N+1) (i+1))+
        (carry v i+backCarry v (N+1) (i+1))≤5) ∨
      (s i%5=2 ∧ carry s i+backCarry s (N+1) (i+1)=0 ∧
        carry v i+backCarry v (N+1) (i+1)≤1) ∨
      (s i%5=4 ∧
        (carry s i+backCarry s (N+1) (i+1)=2 ∨
          (carry s i+backCarry s (N+1) (i+1)=1 ∧
            1≤carry v i+backCarry v (N+1) (i+1))))))
    (hWholeQS : ∀ j, j<N → nextColumns q N j=s j) :
    ((9≤u i ∧ u i≤14 ∧ r i≤9 ∧
    carry u (i+1)=1 ∧ carry r (i+1)=0 ∧
    r i+20=2*u i+1+backCarry u N (i+1) ∧
    ((d i=4 ∧ carry d (i+1)=0 ∧ u i=9+backCarry d N (i+1) ∧
        r i+1=2*backCarry d N (i+1)+backCarry u N (i+1)) ∨
     (d i=5 ∧ carry d (i+1)=0 ∧ u i=11+backCarry d N (i+1) ∧
        r i=3+2*backCarry d N (i+1)+backCarry u N (i+1)) ∨
     (d i=6 ∧ carry d (i+1)=0 ∧ u i=13+backCarry d N (i+1) ∧
        r i=7+2*backCarry d N (i+1)+backCarry u N (i+1)) ∨
     (d i=9 ∧ carry d (i+1)=1 ∧ backCarry d N (i+1)=0 ∧
        u i=9 ∧ r i=0 ∧ backCarry u N (i+1)=1))) ∧
    (1≤s i ∧ s i≤11 ∧ w i≤9 ∧
    (q i=0 ∨ q i=3 ∨ q i=4 ∨ q i=5 ∨ q i=8 ∨ q i=9 ∨
      q i=12 ∨ q i=13 ∨ q i=14 ∨ q i=17 ∨ q i=18) ∧
    (carry q (i+1)=0 → i+1<N) ∧
    ((s i≤10 ∧ carry q (i+1)=backCarry q N i ∧
        q i+1=s i+9*backCarry q N i ∧
        (s i=1 → q i=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0) ∧
        (s i=10 → backCarry q N i=0 → backCarry q N (i+1)=0)) ∨
      (s i=11 ∧ q i=9 ∧ carry q (i+1)=0 ∧
        backCarry q N i=1 ∧ backCarry q N (i+1)=1)) ∧
    ((backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0 ∧
        s i=1 ∧ carry s (i+1)=0 ∧ carry v (i+1)=0 ∧
        v i=3+backCarry s (N+1) (i+1) ∧
        w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
      (backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=1 ∧
        ((s i=4 ∧ carry s (i+1)=0 ∧
          ((backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=1 ∧
              v i=9 ∧ carry v (i+1)=0 ∧ w i=9) ∨
           (backCarry s (N+1) (i+1)=1 ∧ v i=10 ∧
              carry v (i+1)=1 ∧ w i=backCarry v (N+1) (i+1)))) ∨
         (s i=5 ∧ carry s (i+1)=0 ∧ carry v (i+1)=1 ∧
            v i=11+backCarry s (N+1) (i+1) ∧
            w i=2+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
         (s i=6 ∧ carry s (i+1)=0 ∧ carry v (i+1)=1 ∧
            v i=13+backCarry s (N+1) (i+1) ∧
            w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
         (s i=9 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=1 ∧
            v i=9 ∧ w i=9))) ∨
      (backCarry s (N+1) i=1 ∧ backCarry v (N+1) i=0 ∧
        ((s i=9 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            backCarry s (N+1) (i+1)=1 ∧ v i=0 ∧
            w i=backCarry v (N+1) (i+1)) ∨
         (s i=10 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            v i=1+backCarry s (N+1) (i+1) ∧
            w i=2+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
         (s i=11 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            v i=3+backCarry s (N+1) (i+1) ∧
            w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)))))) ∧
    q i=2*r i+backCarry r N (i+1) ∧
    (d i=5 → backCarry u N (i+1)=1) ∧
    ((d i=4 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ s i=1 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=1 ∧ q i=3 ∧ s i=4 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=4 ∧ s i=5 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=5 ∧ s i=6 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=8 ∧ s i=9 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=9 ∧ s i=10 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=9 ∧ s i=11 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=12 ∧ s i=4 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=13 ∧ s i=5 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=13 ∧ r i=7 ∧ q i=14 ∧ s i=6 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=6 ∧ u i=13 ∧ r i=8 ∧ q i=17 ∧ s i=9 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=14 ∧ r i=9 ∧ q i=18 ∧ s i=10 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=9 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ s i=1 ∧ carry d (i+1)=1 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0))) ∧
    (s i=11 → q i=9 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧
      backCarry q N (i+1)=1 ∧ i+1<N ∧
      backCarry s (N+1) (i+1)=0 ∧ v i=3 ∧
      w i=6+backCarry v (N+1) (i+1) ∧ 6≤w i ∧ w i≤7) := by
  have hOld :=
    GrowingOneFreeFutureJoinedRange.growing_one_free_future_joined_range
      d u r q s v w N i hd hu hr hq hs hv hw hRoom hDNG hUNG hRNG
      hQGrow hSNG hVNG hDU hUR hRQ hQS hSV hVW hQPrevious
      hDURLow hQSVLow hDURBack hQWBack hGuard
  refine ⟨hOld, ?_⟩
  intro hS11
  rcases hOld.2.1 with
    ⟨hSLo, hSHi, hWSmall, hQValues, hAfterRoom, hQFrame, hFuture⟩
  have hElevenFrame :
      q i=9 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧
        backCarry q N (i+1)=1 := by
    rcases hQFrame with hSmall | hEleven
    · have hSmallBound : s i≤10 := hSmall.1
      omega
    · exact hEleven.2
  rcases hElevenFrame with ⟨hQ9, hQLow, hQBack, hQBackNext⟩
  have hNextRoom : i+1<N := hAfterRoom hQLow
  have hNextPositive : 0<i+1 := by omega
  have hPreviousIndex : i+1-1=i := by omega
  have hPreviousQ : q (i+1-1)=9 := by
    simpa only [hPreviousIndex] using hQ9
  have hPreviousBack : backCarry q N (i+1-1)=1 := by
    simpa only [hPreviousIndex] using hQBack
  have hSBit : backCarry s (N+1) (i+1)≤1 :=
    back_bit s (N+1) (i+1) hs
  have hSBackZero : backCarry s (N+1) (i+1)=0 := by
    by_cases hZero : backCarry s (N+1) (i+1)=0
    · exact hZero
    · have hOne : backCarry s (N+1) (i+1)=1 := by omega
      exact False.elim
        (GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
          q s N (i+1) hq hs hNextPositive hNextRoom hQGrow hWholeQS
          hPreviousQ hPreviousBack hQLow hOne)
  have hVWValues : v i=3 ∧ w i=6+backCarry v (N+1) (i+1) := by
    rcases hFuture with hZeroZero | hZeroOne | hOneZero
    · have hSOne : s i=1 := hZeroZero.2.2.1
      omega
    · rcases hZeroOne.2.2 with hFour | hFive | hSix | hNine
      · have hSFour : s i=4 := hFour.1
        omega
      · have hSFive : s i=5 := hFive.1
        omega
      · have hSSix : s i=6 := hSix.1
        omega
      · have hSNine : s i=9 := hNine.1
        omega
    · rcases hOneZero.2.2 with hNine | hTen | hEleven
      · have hSNine : s i=9 := hNine.1
        omega
      · have hSTen : s i=10 := hTen.1
        omega
      · rcases hEleven with ⟨hEq, hSLow, hVLow, hVValue, hWValue⟩
        constructor
        · simpa only [hSBackZero, Nat.add_zero] using hVValue
        · simpa only [hSBackZero, Nat.mul_zero, Nat.add_zero] using hWValue
  have hVBit : backCarry v (N+1) (i+1)≤1 :=
    back_bit v (N+1) (i+1) hv
  exact ⟨hQ9, hQLow, hQBack, hQBackNext, hNextRoom, hSBackZero,
    hVWValues.1, hVWValues.2, by omega, by omega⟩

end P196.Direct196Nongrowth.GrowingOneFreeFutureFollowingPorts
