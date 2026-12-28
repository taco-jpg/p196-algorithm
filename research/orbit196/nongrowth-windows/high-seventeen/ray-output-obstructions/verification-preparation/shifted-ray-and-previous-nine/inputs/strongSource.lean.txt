import P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay

/-! SOURCE_ONLY_UNCOMPILED. A previous-nine inlet to the admitted one-back ray. The complete SAME growing map and all physical hypotheses are retained. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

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

private theorem narrow_previous_nine_one_back_ports
    (b n s : Nat)
    (_hBound : b≤1) (_hPreviousBack : 10≤9+b)
    (_hLow : 10*n≤9) (_hEq : s+10*(n+1)=18+b) :
    b=1 ∧ s=9 := by
  omega

theorem previous_nine_zero_low_one_back_excludes_nine
    (q s : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hi0 : 0<i) (hi : i<N)
    (hGrow : carry q N=1)
    (hMap : ∀ j, j<N → nextColumns q N j=s j)
    (hPrevious : q (i-1)=9)
    (hBackPrevious : backCarry q N (i-1)=1)
    (hLow : carry q i=0)
    (hSBack : backCarry s (N+1) i=1) :
    q i≠9 := by
  intro hNine
  have hiPrevious : i-1<N :=
    Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi
  have hPreviousSucc : i-1+1=i :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)
  have hCol := column_constraints q N i hq hi
  have hPreviousCol := column_constraints q N (i-1) hq hiPrevious
  have hEq := growing_balance q N i hq hi0 hi hGrow
  have hPreviousBackLo : 10≤9+backCarry q N i := by
    simpa only [hPrevious,hBackPrevious,hPreviousSucc]
      using hPreviousCol.2.2.2.2.2.2.2.1
  have hLowBound : 10*carry q (i+1)≤9 := by
    simpa only [hNine,hLow,Nat.add_zero] using hCol.2.2.2.2.2.1
  have hEq' : s i+10*(carry q (i+1)+1)=18+backCarry q N i := by
    simpa only [hMap i hi,hNine,hPrevious,hLow,hBackPrevious,Nat.add_zero] using hEq
  have hPorts := narrow_previous_nine_one_back_ports
    (backCarry q N i) (carry q (i+1)) (s i)
    hCol.2.2.2.1 hPreviousBackLo hLowBound hEq'
  exact P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible
    q s N i hq hs hGrow hMap hi hNine hPorts.2 hLow hPorts.1 hSBack

private theorem narrow_previous_nine_one_back_force_nine
    (q s n b sbn : Nat)
    (_hQ : q≤18) (_hBack : b≤1) (_hSBackNext : sbn≤1)
    (_hPreviousBack : 10≤9+b)
    (_hLow : q≤10*n+9)
    (_hSBack : 10≤s+sbn)
    (_hEq : s+10*(n+1)=q+9+b) :
    q=9 := by
  omega

theorem previous_nine_zero_low_one_back_impossible
    (q s : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hi0 : 0<i) (hi : i<N)
    (hGrow : carry q N=1)
    (hMap : ∀ j, j<N → nextColumns q N j=s j)
    (hPrevious : q (i-1)=9)
    (hBackPrevious : backCarry q N (i-1)=1)
    (hLow : carry q i=0)
    (hSBack : backCarry s (N+1) i=1) :
    False := by
  have hNotNine := previous_nine_zero_low_one_back_excludes_nine
    q s N i hq hs hi0 hi hGrow hMap hPrevious hBackPrevious hLow hSBack
  have hiS : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)
  have hiPrevious : i-1<N :=
    Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi
  have hPreviousSucc : i-1+1=i :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)
  have hQCol := column_constraints q N i hq hi
  have hPreviousCol := column_constraints q N (i-1) hq hiPrevious
  have hSCol := column_constraints s (N+1) i hs hiS
  have hEq := growing_balance q N i hq hi0 hi hGrow
  have hPreviousBackLo : 10≤9+backCarry q N i := by
    simpa only [hPrevious,hBackPrevious,hPreviousSucc]
      using hPreviousCol.2.2.2.2.2.2.2.1
  have hLowUpper : q i≤10*carry q (i+1)+9 := by
    simpa only [hLow,Nat.add_zero] using hQCol.2.2.2.2.2.2.1
  have hSBackLower : 10≤s i+backCarry s (N+1) (i+1) := by
    simpa only [hSBack] using hSCol.2.2.2.2.2.2.2.1
  have hEq' : s i+10*(carry q (i+1)+1)=q i+9+backCarry q N i := by
    simpa only [hMap i hi,hPrevious,hLow,hBackPrevious,Nat.add_zero] using hEq
  have hNine : q i=9 :=
    narrow_previous_nine_one_back_force_nine
      (q i) (s i) (carry q (i+1)) (backCarry q N i) (backCarry s (N+1) (i+1))
      hQCol.1 hQCol.2.2.2.1 hSCol.2.2.2.2.1
      hPreviousBackLo hLowUpper hSBackLower hEq'
  exact hNotNine hNine

end P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet
