import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet

/-! SOURCE_ONLY_UNCOMPILED. General SAME nongrowing output obstruction after a growing coefficient nine. Original whole map and room are retained; no new ray induction or future guard. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction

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

private theorem maximum_output_ports_one
    (x y w a c : Nat) (ha : a≤1) (hc : c≤1)
    (hEdge : y+10*w=2*x+a+c) (hMaximum : y+18=2*x) :
    a=1 ∧ c=1 := by
  have hw : w=2 := by omega
  constructor <;> omega

theorem nongrowing_maximum_one_back_nine_impossible
    (q s v : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hNext : i+1<N) (hQGrow : carry q N=1)
    (hQS : ∀ r, r<N → nextColumns q N r=s r)
    (hQNine : q i=9) (hQBack : backCarry q N i=1)
    (hQLowNext : carry q (i+1)=0)
    (hSNG : carry s (N+1)=0)
    (hSV : nextColumns s (N+1) i=v i)
    (hMaximum : v i+18=2*s i) :
    False := by
  have hiN : i<N := Nat.lt_trans (Nat.lt_succ_self i) hNext
  have hiS : i<N+1 := Nat.lt_trans hiN (Nat.lt_succ_self N)
  have hEquation := nongrowing_balance s (N+1) i hs hiS hSNG
  have hCurrentLow : carry s i≤1 :=
    carry_bounded s (N+1) hs.2.2.1 i (Nat.le_of_lt hiS)
  have hNextBack := back_bit s (N+1) (i+1) hs
  have hGeneralEquation :
      v i+10*(carry s (i+1)+backCarry s (N+1) i)=
        2*s i+carry s i+backCarry s (N+1) (i+1) := by
    simpa only [hSV] using hEquation
  have hPorts : carry s i=1 ∧ backCarry s (N+1) (i+1)=1 :=
    maximum_output_ports_one
      (s i) (v i) (carry s (i+1)+backCarry s (N+1) i)
      (carry s i) (backCarry s (N+1) (i+1))
      hCurrentLow hNextBack hGeneralEquation hMaximum
  have hPrevious : q ((i+1)-1)=9 := by
    simpa only [Nat.add_sub_cancel] using hQNine
  have hBackPrevious : backCarry q N ((i+1)-1)=1 := by
    simpa only [Nat.add_sub_cancel] using hQBack
  exact P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
    q s N (i+1) hq hs (Nat.zero_lt_succ i) hNext hQGrow hQS
    hPrevious hBackPrevious hQLowNext hPorts.2

#print axioms P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction.nongrowing_maximum_one_back_nine_impossible
end P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction
