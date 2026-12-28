import P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay
import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet

/-! SOURCE_ONLY_UNCOMPILED. Raw SAME-row output inlets for the retained zero and one-back obstructions. No future guard, actual196 wrapper, or new ray induction is introduced. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.PreviousNineOutputObstructions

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

private theorem two_five_after_back_zero
    (w c : Nat) (hc : c≤1) (heq : 5+10*w=5+c) :
    c=0 := by
  have hw : w=0 := by omega
  omega

private theorem sixteen_fourteen_ports_one
    (w a c : Nat) (ha : a≤1) (hc : c≤1)
    (heq : 14+10*w=32+a+c) :
    a=1 ∧ c=1 := by
  have hw : w=2 := by omega
  constructor <;> omega

theorem two_five_zero_back_nine_impossible
    (m k u : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hNext : i+1<N) (hMGrow : carry m N=1)
    (hMK : ∀ r, r<N+1 → nextColumns m N r=k r)
    (hMNine : m i=9) (hMBack : backCarry m N i=0)
    (hMLowNext : carry m (i+1)=1)
    (hKNG : carry k (N+1)=0)
    (hKU : nextColumns k (N+1) i=u i)
    (hKTwo : k i=2) (hUFive : u i=5)
    (hKLow : carry k i=1) :
    False := by
  have hiN : i<N := Nat.lt_trans (Nat.lt_succ_self i) hNext
  have hiK : i<N+1 := Nat.lt_trans hiN (Nat.lt_succ_self N)
  have hEquation := nongrowing_balance k (N+1) i hk hiK hKNG
  have hNextBit := back_bit k (N+1) (i+1) hk
  have hFiveEquation :
      5+10*(carry k (i+1)+backCarry k (N+1) i)=
        5+backCarry k (N+1) (i+1) := by
    simpa only [hKU,hKTwo,hUFive,hKLow] using hEquation
  have hKBackNext : backCarry k (N+1) (i+1)=0 :=
    two_five_after_back_zero
      (carry k (i+1)+backCarry k (N+1) i)
      (backCarry k (N+1) (i+1)) hNextBit hFiveEquation
  exact P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible
    m k N i hm hk hNext hMGrow hMK hMNine hMLowNext hMBack hKBackNext

#print axioms P196.Direct196Nongrowth.PreviousNineOutputObstructions.two_five_zero_back_nine_impossible

theorem sixteen_fourteen_one_back_nine_impossible
    (q s v : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hNext : i+1<N) (hQGrow : carry q N=1)
    (hQS : ∀ r, r<N → nextColumns q N r=s r)
    (hQNine : q i=9) (hQBack : backCarry q N i=1)
    (hQLowNext : carry q (i+1)=0)
    (hSNG : carry s (N+1)=0)
    (hSV : nextColumns s (N+1) i=v i)
    (hSSixteen : s i=16) (hVFourteen : v i=14) :
    False := by
  have hiN : i<N := Nat.lt_trans (Nat.lt_succ_self i) hNext
  have hiS : i<N+1 := Nat.lt_trans hiN (Nat.lt_succ_self N)
  have hEquation := nongrowing_balance s (N+1) i hs hiS hSNG
  have hCurrentLow : carry s i≤1 :=
    carry_bounded s (N+1) hs.2.2.1 i (Nat.le_of_lt hiS)
  have hNextBack := back_bit s (N+1) (i+1) hs
  have hFourteenEquation :
      14+10*(carry s (i+1)+backCarry s (N+1) i)=
        32+carry s i+backCarry s (N+1) (i+1) := by
    simpa only [hSV,hSSixteen,hVFourteen] using hEquation
  have hPorts : carry s i=1 ∧ backCarry s (N+1) (i+1)=1 :=
    sixteen_fourteen_ports_one
      (carry s (i+1)+backCarry s (N+1) i)
      (carry s i) (backCarry s (N+1) (i+1))
      hCurrentLow hNextBack hFourteenEquation
  have hPrevious : q ((i+1)-1)=9 := by
    simpa only [Nat.add_sub_cancel] using hQNine
  have hBackPrevious : backCarry q N ((i+1)-1)=1 := by
    simpa only [Nat.add_sub_cancel] using hQBack
  exact P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
    q s N (i+1) hq hs (Nat.zero_lt_succ i) hNext hQGrow hQS
    hPrevious hBackPrevious hQLowNext hPorts.2

#print axioms P196.Direct196Nongrowth.PreviousNineOutputObstructions.sixteen_fourteen_one_back_nine_impossible

end P196.Direct196Nongrowth.PreviousNineOutputObstructions
