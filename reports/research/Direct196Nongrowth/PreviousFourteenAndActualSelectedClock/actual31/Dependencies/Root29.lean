import P196.Direct196Nongrowth.ThreeGrowingFollowingFourD

/-! SOURCE_ONLY_UNCOMPILED. The SAME earlier M11 chain contracts the complete predecessor result to eleven correlated profiles. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.EarlierElevenFollowingFourD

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

theorem earlier_eleven_following_four_D_profiles
    (m k j c b f a e d : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b) (hf : Admissible (N+1) f)
    (ha : Admissible (N+2) a) (he : Admissible (N+3) e)
    (hRoom : 0<i ∧ i<N)
    (hGrowth : carry m N=1 ∧ carry f (N+1)=1 ∧
      carry a (N+2)=1 ∧ carry e (N+3)=1)
    (hNG : carry k (N+1)=0 ∧ carry j (N+1)=0 ∧
      carry c (N+1)=0 ∧ carry b (N+1)=0)
    (hMaps : nextColumns m N i=k i ∧ nextColumns k (N+1) i=j i ∧
      nextColumns j (N+1) i=c i ∧ nextColumns c (N+1) i=b i ∧
      nextColumns b (N+1) i=f i ∧ nextColumns f (N+1) i=a i ∧
      nextColumns a (N+2) i=e i ∧ nextColumns e (N+3) i=d i)
    (hMPrevious : m (i-1)=11 ∧ carry m i=1)
    (hLow : carry k i=0 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=1)
    (hBackPhases :
      (f (i-1)=5 ∧ backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=0 ∧
        backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=0) ∨
      (f (i-1)=6 ∧ backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=0 ∧
        backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=1) ∨
      (f (i-1)=14 ∧ backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
        backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=1) ∨
      (f (i-1)=15 ∧ backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
        backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0))
    (hDOptions : d i=4 ∨ d i=5 ∨ d i=6 ∨ d i=9)
    (hPreviousBackA : backCarry a ((N+1)+1) (i-1)=0)
    (hPrevious :
      ((((f (i-1)=5 ∧ carry f i=0 ∧ backCarry f (N+1) (i-1)=0) ∨
         (f (i-1)=14 ∧ carry f i=1 ∧ backCarry f (N+1) (i-1)=1)) ∧
        a (i-1)=8 ∧ e (i-1)=11 ∧ carry a i=0 ∧ carry e i=1 ∧
        backCarry e ((N+1)+2) (i-1)=1) ∨
       (((f (i-1)=6 ∧ carry f i=0 ∧ backCarry f (N+1) (i-1)=0) ∨
         (f (i-1)=15 ∧ carry f i=1 ∧ backCarry f (N+1) (i-1)=1)) ∧
        a (i-1)=9 ∧ e (i-1)=2 ∧ carry a i=1 ∧ carry e i=0 ∧
        backCarry e ((N+1)+2) (i-1)=0 ∧ backCarry a ((N+1)+1) i=0))) :
    (carry e (i+1)=1 ∧ backCarry e ((N+1)+2) i=1 ∧
    ((f i=0 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=0 ∧ backCarry a ((N+1)+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=3 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=0 ∧ backCarry a ((N+1)+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=7 ∧ a i=12 ∧ e i=11 ∧ d i=4 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=1 ∧ backCarry a ((N+1)+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=8 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=1 ∧ backCarry a ((N+1)+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=9 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=1 ∧ backCarry a ((N+1)+1) i=1 ∧ (f (i-1)=5) ∧ backCarry f (N+1) (i+1)=0) ∨
      (f i=12 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=0 ∧ backCarry a ((N+1)+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=16 ∧ a i=12 ∧ e i=11 ∧ d i=4 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=1 ∧ backCarry a ((N+1)+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=17 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=1 ∧ backCarry a ((N+1)+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=18 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=1 ∧ backCarry a ((N+1)+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=9 ∧ a i=4 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=0 ∧ backCarry a ((N+1)+1) i=0 ∧ (f (i-1)=14) ∧ backCarry f (N+1) (i+1)=0) ∨
      (f i=9 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=0 ∧ backCarry a ((N+1)+1) i=0 ∧ (f (i-1)=14) ∧ backCarry f (N+1) (i+1)=1) ∨
      (f i=0 ∧ a i=6 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=0 ∧ backCarry a ((N+1)+1) i=0 ∧ (f (i-1)=6 ∨ f (i-1)=15)) ∨
      (f i=9 ∧ a i=6 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=0 ∧ backCarry a ((N+1)+1) i=0 ∧ (f (i-1)=15) ∧ backCarry f (N+1) (i+1)=1))) ∧
    ((f (i-1)=5 ∧ m i=9 ∧ k i=1 ∧ j i=2 ∧ c i=4 ∧ b i=8 ∧ f i=17 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+2) i=1 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧ carry k (i+1)=0 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=0 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=0 ∧ backCarry b (N+1) (i+1)=0 ∧ backCarry m N (i+1)=0) ∨
      (f (i-1)=5 ∧ m i=9 ∧ k i=1 ∧ j i=2 ∧ c i=4 ∧ b i=9 ∧ f i=9 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+2) i=1 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧ carry k (i+1)=0 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=0 ∧ backCarry m N (i+1)=0 ∧ backCarry f (N+1) (i+1)=0) ∨
      (f (i-1)=5 ∧ m i=9 ∧ k i=1 ∧ j i=2 ∧ c i=4 ∧ b i=8 ∧ f i=18 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+2) i=1 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧ carry k (i+1)=0 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=0 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=0 ∧ backCarry b (N+1) (i+1)=1 ∧ backCarry m N (i+1)=0) ∨
      (f (i-1)=6 ∧ m i=9 ∧ k i=1 ∧ j i=2 ∧ c i=4 ∧ b i=9 ∧ f i=0 ∧ a i=6 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+2) i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧ carry k (i+1)=0 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1 ∧ backCarry m N (i+1)=0) ∨
      (f (i-1)=14 ∧ m i=18 ∧ k i=11 ∧ j i=3 ∧ c i=7 ∧ b i=14 ∧ f i=9 ∧ a i=4 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+2) i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=0 ∧ backCarry b (N+1) (i+1)=0 ∧ backCarry f (N+1) (i+1)=0) ∨
      (f (i-1)=14 ∧ m i=18 ∧ k i=11 ∧ j i=3 ∧ c i=7 ∧ b i=14 ∧ f i=9 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+2) i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=0 ∧ backCarry b (N+1) (i+1)=0 ∧ backCarry f (N+1) (i+1)=1) ∨
      (f (i-1)=14 ∧ m i=18 ∧ k i=11 ∧ j i=3 ∧ c i=6 ∧ b i=13 ∧ f i=7 ∧ a i=12 ∧ e i=11 ∧ d i=4 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+2) i=1 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=0) ∨
      (f (i-1)=14 ∧ m i=18 ∧ k i=11 ∧ j i=2 ∧ c i=5 ∧ b i=11 ∧ f i=3 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+2) i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=0) ∨
      (f (i-1)=14 ∧ m i=18 ∧ k i=11 ∧ j i=2 ∧ c i=4 ∧ b i=9 ∧ f i=0 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+2) i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1) ∨
      (f (i-1)=14 ∧ m i=18 ∧ k i=11 ∧ j i=3 ∧ c i=6 ∧ b i=13 ∧ f i=8 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=0 ∧ backCarry f (N+1) i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+2) i=1 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1) ∨
      (f (i-1)=14 ∧ m i=18 ∧ k i=11 ∧ j i=3 ∧ c i=7 ∧ b i=15 ∧ f i=12 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+2) i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1)) := by
  have hMC := column_constraints m N i hm hRoom.2
  have hMPC := column_constraints m N (i-1) hm (by omega)
  rw [hMPrevious.1] at hMPC
  have hMPBack : backCarry m N (i-1)=1 := by omega
  have hMK := growing_balance m N i hm hRoom.1 hRoom.2 hGrowth.1
  rw [hMaps.1,hMPrevious.1,hMPrevious.2,hMPBack] at hMK
  rw [hMPrevious.2] at hMC
  have hKBounds : 1≤k i ∧ k i≤11 := by omega
  have hKC := column_constraints k (N+1) i hk (by omega)
  have hJC := column_constraints j (N+1) i hj (by omega)
  have hCC := column_constraints c (N+1) i hc (by omega)
  have hBC := column_constraints b (N+1) i hb (by omega)
  have hKJ := nongrowing_balance k (N+1) i hk (by omega) hNG.1
  have hJCeq := nongrowing_balance j (N+1) i hj (by omega) hNG.2.1
  have hCB := nongrowing_balance c (N+1) i hc (by omega) hNG.2.2.1
  have hBF := nongrowing_balance b (N+1) i hb (by omega) hNG.2.2.2
  rw [hMaps.2.1,hLow.1] at hKJ
  rw [hMaps.2.2.1,hLow.2.1] at hJCeq
  rw [hMaps.2.2.2.1,hLow.2.2.1] at hCB
  rw [hMaps.2.2.2.2.1,hLow.2.2.2] at hBF
  rw [hLow.1] at hKC
  rw [hLow.2.1] at hJC
  rw [hLow.2.2.1] at hCC
  rw [hLow.2.2.2] at hBC
  have hThree := _root_.P196.Direct196Nongrowth.ThreeGrowingFollowingFourD.three_growing_following_four_D_profiles
    f a e d (N+1) i hf ha he ⟨hRoom.1,by omega⟩ hGrowth.2
    hMaps.2.2.2.2.2 hDOptions hPreviousBackA hPrevious
  refine ⟨hThree,?_⟩
  rcases hThree with ⟨hELowNext,hEBack,hRows⟩
  rcases hBackPhases with hFive | hSix | hFourteen | hFifteen
  · rcases hFive with ⟨hFPrevious,hKBack,hJBack,hCBack,hBBack⟩
    rw [hKBack] at hKC hKJ
    rw [hJBack] at hJC hJCeq
    rw [hCBack] at hCC hCB
    rw [hBBack] at hBC hBF
    have hKOne : k i=1 := by omega
    have hJTwo : j i=2 := by omega
    have hCFour : c i=4 := by omega
    have hMShape : m i=9 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧ backCarry m N (i+1)=0 := by omega
    rcases hRows with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inl (by omega))
    · exfalso; omega
    · exfalso; omega
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rcases hSix with ⟨hFPrevious,hKBack,hJBack,hCBack,hBBack⟩
    rw [hKBack] at hKC hKJ
    rw [hJBack] at hJC hJCeq
    rw [hCBack] at hCC hCB
    rw [hBBack] at hBC hBF
    have hFZero : f i=0 := by
      rcases hRows with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 <;> omega
    have hKOne : k i=1 := by omega
    have hJTwo : j i=2 := by omega
    have hCFour : c i=4 := by omega
    have hMShape : m i=9 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧ backCarry m N (i+1)=0 := by omega
    rcases hRows with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exfalso; omega
  · rcases hFourteen with ⟨hFPrevious,hKBack,hJBack,hCBack,hBBack⟩
    rw [hKBack] at hKC hKJ
    rw [hJBack] at hJC hJCeq
    rw [hCBack] at hCC hCB
    rw [hBBack] at hBC hBF
    have hKEleven : k i=11 := by omega
    have hMShape : m i=18 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 := by omega
    rcases hRows with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exfalso; omega
    · exfalso; omega
  · rcases hFifteen with ⟨hFPrevious,hKBack,hJBack,hCBack,hBBack⟩
    rw [hKBack] at hKC hKJ
    rw [hJBack] at hJC hJCeq
    rw [hCBack] at hCC hCB
    rw [hBBack] at hBC hBF
    exfalso
    omega

#print axioms P196.Direct196Nongrowth.EarlierElevenFollowingFourD.earlier_eleven_following_four_D_profiles
end P196.Direct196Nongrowth.EarlierElevenFollowingFourD
