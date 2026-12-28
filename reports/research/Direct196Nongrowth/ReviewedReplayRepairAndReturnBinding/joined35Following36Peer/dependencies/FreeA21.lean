import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Previous-Q-one current-column profiles with both current S/V reflected carries free. The existing guard is retained; no next guard or actual196 occurrence is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingOneFreeFutureBacks

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

private theorem guarded_one_to_eleven_values (a x y : Nat)
    (hA : 1≤a ∧ a≤11) (hX : x≤1) (hY : y≤1)
    (hGuard : a%5=0 ∨
      (a%5=1 ∧ 2*(1+x)+y≤5) ∨
      (a%5=2 ∧ 1+x=0 ∧ y≤1) ∨
      (a%5=4 ∧ (1+x=2 ∨ (1+x=1 ∧ 1≤y)))) :
    a=1 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=9 ∨ a=10 ∨ a=11 := by
  rcases hGuard with hZero | hOne | hTwo | hFour <;> omega

private theorem growing_one_small_profile (a s n b d : Nat)
    (hS : 1≤s ∧ s≤10) (hA : a≤18)
    (hN : n≤1) (hB : b≤1) (hD : d≤1)
    (hLow : 10*n≤a ∧ a≤10*n+9)
    (hBack : 10*b≤a+d ∧ a+d≤10*b+9)
    (hEq : s+10*n=a+1+b) :
    n=b ∧ a+1=s+9*b ∧
    (s=1 → a=0 ∧ n=0 ∧ b=0) ∧ (s=10 → b=0 → d=0) := by
  have hBit : b=0 ∨ b=1 := by omega
  rcases hBit with hb | hb
  · have hSmall : a≤9 := by omega
    have hn : n=0 := by omega
    refine ⟨by omega,by omega,?_,?_⟩
    · intro hs
      exact ⟨by omega,hn,hb⟩
    · intro hs hzero
      omega
  · have hn : n=1 := by
      by_cases hz : n=0
      · have ha : a=9 := by omega
        omega
      · omega
    refine ⟨by omega,by omega,?_,?_⟩
    · intro hs
      omega
    · intro hs hzero
      omega

private theorem growing_one_eleven_profile (a n b d : Nat)
    (hA : a≤18) (hN : n≤1) (hB : b≤1) (hD : d≤1)
    (hLow : 10*n≤a ∧ a≤10*n+9)
    (hBack : 10*b≤a+d ∧ a+d≤10*b+9)
    (hEq : 11+10*n=a+1+b) :
    a=9 ∧ n=0 ∧ b=1 ∧ d=1 := by
  have hn : n=0 := by omega
  have hb : b=1 := by omega
  exact ⟨by omega,hn,hb,by omega⟩

theorem growing_one_free_future_ports

    (q s v w : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hv : Admissible (N+1) v) (hw : Admissible (N+1) w)
    (hRoom : 0<i ∧ i<N)
    (hQGrow : carry q N=1)
    (hSNG : carry s (N+1)=0) (hVNG : carry v (N+1)=0)
    (hQS : nextColumns q N i=s i)
    (hSV : nextColumns s (N+1) i=v i)
    (hVW : nextColumns v (N+1) i=w i)
    (hQPrevious : q (i-1)=1)
    (hLow : carry q i=0 ∧ carry s i=1 ∧ carry v i=0)
    (hBack : backCarry q N (i-1)=0 ∧ backCarry w (N+1) i=0)
    (hGuard : (s i%5=0 ∨
      (s i%5=1 ∧ 2*(carry s i+backCarry s (N+1) (i+1))+
        (carry v i+backCarry v (N+1) (i+1))≤5) ∨
      (s i%5=2 ∧ carry s i+backCarry s (N+1) (i+1)=0 ∧
        carry v i+backCarry v (N+1) (i+1)≤1) ∨
      (s i%5=4 ∧
        (carry s i+backCarry s (N+1) (i+1)=2 ∨
          (carry s i+backCarry s (N+1) (i+1)=1 ∧
            1≤carry v i+backCarry v (N+1) (i+1))))))  :
    1≤s i ∧ s i≤11 ∧ w i≤9 ∧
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
            w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1))))) := by
  obtain ⟨hQLow,hSLow,hVLow⟩ := hLow
  obtain ⟨hQBackPrevious,hWBack⟩ := hBack
  have hQC := column_constraints q N i hq hRoom.2
  have hSC := column_constraints s (N+1) i hs (by omega)
  have hVC := column_constraints v (N+1) i hv (by omega)
  have hWC := column_constraints w (N+1) i hw (by omega)
  have hQColumn := column_equation q i
  have hQOutputBound := output_bounded q i
  have hQBalance := growing_balance q N i hq hRoom.1 hRoom.2 hQGrow
  rw [hQS,hQPrevious,hQLow,hQBackPrevious] at hQBalance
  rw [hQLow] at hQColumn hQC
  rw [hSLow] at hSC
  rw [hVLow] at hVC
  rw [hWBack] at hWC
  have hSRange : 1≤s i ∧ s i≤11 := by omega
  have hWUpper : w i≤9 := by omega
  have hQEq : s i+10*carry q (i+1)=q i+1+backCarry q N i := by omega
  have hQLowBounds : 10*carry q (i+1)≤q i ∧ q i≤10*carry q (i+1)+9 := by omega
  have hQBackBounds : 10*backCarry q N i≤q i+backCarry q N (i+1) ∧
      q i+backCarry q N (i+1)≤10*backCarry q N i+9 := by omega
  have hSChoices : s i=1 ∨ s i=4 ∨ s i=5 ∨ s i=6 ∨
      s i=9 ∨ s i=10 ∨ s i=11 :=
    guarded_one_to_eleven_values (s i)
      (backCarry s (N+1) (i+1)) (backCarry v (N+1) (i+1))
      hSRange hSC.2.2.2.2.1 hVC.2.2.2.2.1
      (by simpa only [hSLow,hVLow,Nat.zero_add] using hGuard)
  have hQShape : ((s i≤10 ∧ carry q (i+1)=backCarry q N i ∧
        q i+1=s i+9*backCarry q N i ∧
        (s i=1 → q i=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0) ∧
        (s i=10 → backCarry q N i=0 → backCarry q N (i+1)=0)) ∨
      (s i=11 ∧ q i=9 ∧ carry q (i+1)=0 ∧
        backCarry q N i=1 ∧ backCarry q N (i+1)=1)) := by
    by_cases hEleven : s i=11
    · have hPorts := growing_one_eleven_profile (q i) (carry q (i+1))
        (backCarry q N i) (backCarry q N (i+1))
        hQC.1 hQC.2.2.1 hQC.2.2.2.1 hQC.2.2.2.2.1
        hQLowBounds hQBackBounds (by simpa only [hEleven] using hQEq)
      exact Or.inr ⟨hEleven,hPorts⟩
    · have hSmall : s i≤10 := by omega
      have hPorts := growing_one_small_profile (q i) (s i) (carry q (i+1))
        (backCarry q N i) (backCarry q N (i+1))
        ⟨hSRange.1,hSmall⟩ hQC.1 hQC.2.2.1 hQC.2.2.2.1
        hQC.2.2.2.2.1 hQLowBounds hQBackBounds hQEq
      exact Or.inl ⟨hSmall,hPorts⟩
  have hQChoices : q i=0 ∨ q i=3 ∨ q i=4 ∨ q i=5 ∨ q i=8 ∨ q i=9 ∨
      q i=12 ∨ q i=13 ∨ q i=14 ∨ q i=17 ∨ q i=18 := by
    have hQBit : backCarry q N i=0 ∨ backCarry q N i=1 := by omega
    rcases hQShape with hSmall | hEleven
    · rcases hSChoices with h1 | h4 | h5 | h6 | h9 | h10 | h11 <;>
        rcases hQBit with hb0 | hb1 <;> omega
    · omega
  have hNextRoom : carry q (i+1)=0 → i+1<N := by
    intro hZero
    by_cases hEq : i+1=N
    · have hTerminal : carry q N=0 := by simpa only [hEq] using hZero
      omega
    · omega
  have eSV := nongrowing_balance s (N+1) i hs (by omega) hSNG
  have eVW := nongrowing_balance v (N+1) i hv (by omega) hVNG
  rw [hSV,hSLow] at eSV
  rw [hVW,hVLow] at eVW
  have hFuture : ((backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0 ∧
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
            w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1))))) := by
    by_cases hX : backCarry s (N+1) i=0
    · by_cases hBeta : backCarry v (N+1) i=0
      · have hVSmall : v i≤9 := by omega
        have hVNext : carry v (i+1)=0 := by omega
        have hVFour : v i≤4 := by omega
        have hSNext : carry s (i+1)=0 := by
          by_cases hz : carry s (i+1)=0
          · exact hz
          · have hOne : carry s (i+1)=1 := by omega
            have hNine : s i=9 := by omega
            have hAfter : backCarry s (N+1) (i+1)=0 := by omega
            omega
        have hOne : s i=1 := by omega
        exact Or.inl ⟨hX,hBeta,hOne,hSNext,hVNext,by omega,by omega⟩
      · have hBetaOne : backCarry v (N+1) i=1 := by omega
        refine Or.inr (Or.inl ⟨hX,hBetaOne,?_⟩)
        rcases hSChoices with h1 | h4 | h5 | h6 | h9 | h10 | h11
        · omega
        · refine Or.inl ⟨h4,by omega,?_⟩
          by_cases hu : backCarry s (N+1) (i+1)=0
          · exact Or.inl ⟨hu,by omega,by omega,by omega,by omega⟩
          · have huOne : backCarry s (N+1) (i+1)=1 := by omega
            exact Or.inr ⟨huOne,by omega,by omega,by omega⟩
        · exact Or.inr (Or.inl ⟨h5,by omega,by omega,by omega,by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h6,by omega,by omega,by omega,by omega⟩))
        · exact Or.inr (Or.inr (Or.inr
            ⟨h9,by omega,by omega,by omega,by omega,by omega,by omega⟩))
        · omega
        · omega
    · have hXOne : backCarry s (N+1) i=1 := by omega
      have hSNext : carry s (i+1)=1 := by omega
      have hVFour : v i≤4 := by omega
      have hBeta : backCarry v (N+1) i=0 := by omega
      have hVNext : carry v (i+1)=0 := by omega
      refine Or.inr (Or.inr ⟨hXOne,hBeta,?_⟩)
      rcases hSChoices with h1 | h4 | h5 | h6 | h9 | h10 | h11
      · omega
      · omega
      · omega
      · omega
      · exact Or.inl ⟨h9,hSNext,hVNext,by omega,by omega,by omega⟩
      · exact Or.inr (Or.inl ⟨h10,hSNext,hVNext,by omega,by omega⟩)
      · exact Or.inr (Or.inr ⟨h11,hSNext,hVNext,by omega,by omega⟩)
  exact ⟨hSRange.1,hSRange.2,hWUpper,hQChoices,hNextRoom,hQShape,hFuture⟩

#print axioms P196.Direct196Nongrowth.GrowingOneFreeFutureBacks.growing_one_free_future_ports
end P196.Direct196Nongrowth.GrowingOneFreeFutureBacks
