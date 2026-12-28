import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.EarlierEighteenFollowingZeroK
import P196.Direct196Nongrowth.NongrowingOneBackMinimum

/-! SOURCE_ONLY_UNCOMPILED. Whole34 and both zero-K preimages are retained; a separate one-K implication uses the SAME next-index maps. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.EarlierEighteenFollowingOneK

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)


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


private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he


private theorem previous_eighteen_zero_or_nine_output_small
    (q k n b x : Nat)
    (hOrdLo : 10*n≤q+1) (hOrdHi : q+1≤10*n+9)
    (hRefLo : 10*b≤q+x) (hb : b≤1) (hx : x≤1)
    (hBalance : k+10*(n+1)=q+18+1+b)
    (hQ : q=0 ∨ q=9) : k≤9 := by
  rcases hQ with rfl | rfl
  · have hn : n=0 := by omega
    have hbZero : b=0 := by omega
    subst n
    subst b
    omega
  · have hn : n=1 := by omega
    subst n
    omega

private theorem ten_not_small (q : Nat)
    (hBig : 10≤q) (hSmall : q≤9) : False := by
  omega

theorem earlier_eighteen_following_one_k_minimum
    (m k j c b f a e d : Nat → Nat)
    (N i : Nat)
    (hm : Admissible N m)
    (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j)
    (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b)
    (hf : Admissible (N+1) f)
    (ha : Admissible (N+2) a)
    (he : Admissible (N+3) e)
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
        backCarry e ((N+1)+2) (i-1)=0 ∧ backCarry a ((N+1)+1) i=0)))
    (hNextRoom : i+1<N)
    (hNextMaps : nextColumns m N (i+1)=k (i+1) ∧
      nextColumns k (N+1) (i+1)=j (i+1)) 
    (hNextMiddleMaps : nextColumns j (N+1) (i+1)=c (i+1) ∧
      nextColumns c (N+1) (i+1)=b (i+1))
    (hLaterRoom : i+2<N)
    (hLaterMaps : nextColumns m N (i+2)=k (i+2) ∧
      nextColumns k (N+1) (i+2)=j (i+2)) :
    ((((carry e (i+1)=1 ∧ backCarry e ((N+1)+2) i=1 ∧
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
      (f (i-1)=14 ∧ m i=18 ∧ k i=11 ∧ j i=3 ∧ c i=7 ∧ b i=15 ∧ f i=12 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f (N+1) i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+2) i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧ carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1))) ∧
    (f (i-1)=14 ∧ m i=18 ∧ k i=11 ∧
    carry m (i+1)=1 ∧ backCarry m N i=1 ∧
    carry k (i+1)=1 ∧ carry j (i+1)=0 ∧
    carry c (i+1)=0 ∧ carry b (i+1)=1 ∧
    (f i=0 ∨ f i=3 ∨ f i=7 ∨ f i=8 ∨ f i=9 ∨ f i=12))) ∧
    (backCarry k (N+1) (i+1)=0 →
    k (i+1)=9 ∧ j (i+1)=9 ∧ carry k (i+2)=1 ∧
    backCarry k (N+1) (i+2)=0 ∧ carry j (i+2)=0 ∧
    backCarry j (N+1) (i+2)=backCarry j (N+1) (i+1) ∧
    ((m (i+1)=0 ∧ carry m (i+2)=0 ∧ backCarry m N (i+1)=0) ∨
     (m (i+1)=9 ∧ carry m (i+2)=1 ∧ backCarry m N (i+1)=1 ∧
      backCarry m N (i+2)=1)) ∧
    ((backCarry j (N+1) (i+1)=0 ∧ c (i+1)=18) ∨
     (backCarry j (N+1) (i+1)=1 ∧ c (i+1)=9)))) ∧
    (backCarry k (N+1) (i+1)=1 →
    10≤k (i+1) ∧ m (i+1)≠0 ∧ m (i+1)≠9) := by
  have hParent := _root_.P196.Direct196Nongrowth.EarlierEighteenFollowingZeroK.earlier_eighteen_following_zero_k_profiles
    m k j c b f a e d N i hm hk hj hc hb hf ha he hRoom hGrowth hNG hMaps hMPrevious hLow hBackPhases hDOptions hPreviousBackA hPrevious hNextRoom hNextMaps hNextMiddleMaps hLaterRoom hLaterMaps
  refine ⟨hParent,?_⟩
  intro hOne
  have h31 := hParent.1
  have hCore := h31.2
  have hPhase : backCarry j (N+1) (i+1)=1 ∨ backCarry c (N+1) (i+1)=1 := by
    rcases h31.1.2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
    · cases (h0.2.1.symm.trans hCore.2.1)
    · cases (h1.2.1.symm.trans hCore.2.1)
    · cases (h2.2.1.symm.trans hCore.2.1)
    · cases (h3.2.1.symm.trans hCore.2.1)
    · exact Or.inl h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact Or.inl h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact Or.inr h6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · cases (h7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hOne)
    · cases (h8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hOne)
    · exact Or.inr h9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact Or.inl h10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWide : i+1<N+1 := Nat.lt_trans hNextRoom (Nat.lt_succ_self N)
  have hBig := _root_.P196.Direct196Nongrowth.NongrowingOneBackMinimum.nongrowing_one_back_minimum
    k j c (N+1) (i+1) hk hj hc hWide hNG.1 hNG.2.1
    hNextMaps.2 hNextMiddleMaps.1
    ⟨hCore.2.2.2.2.2.1,hCore.2.2.2.2.2.2.1⟩ hOne hPhase
  rcases column_constraints m N (i+1) hm hNextRoom with
    ⟨hMBound,hMLowBit,hMNextBit,hMBackBit,hMAfterBit,hMOrdLo,hMOrdHi,hMRefLo,hMRefHi⟩
  have hIndex : (i+1)-1=i := Nat.add_sub_cancel i 1
  have hMG := growing_balance m N (i+1) hm (Nat.zero_lt_succ i) hNextRoom hGrowth.1
  rw [hNextMaps.1,hIndex,hCore.2.1,hCore.2.2.2.2.1,hCore.2.2.2.1] at hMG
  have hSmallIf (hSmallM : m (i+1)=0 ∨ m (i+1)=9) : k (i+1)≤9 :=
    previous_eighteen_zero_or_nine_output_small
      (m (i+1)) (k (i+1)) (carry m ((i+1)+1))
      (backCarry m N (i+1)) (backCarry m N ((i+1)+1))
      (by simpa only [hCore.2.2.2.1] using hMOrdLo)
      (by simpa only [hCore.2.2.2.1] using hMOrdHi)
      hMRefLo hMBackBit hMAfterBit hMG hSmallM
  refine ⟨hBig,?_,?_⟩
  · intro hZero
    exact ten_not_small (k (i+1)) hBig (hSmallIf (Or.inl hZero))
  · intro hNine
    exact ten_not_small (k (i+1)) hBig (hSmallIf (Or.inr hNine))

#print axioms P196.Direct196Nongrowth.EarlierEighteenFollowingOneK.earlier_eighteen_following_one_k_minimum
end P196.Direct196Nongrowth.EarlierEighteenFollowingOneK
