import P196.Direct196Nongrowth.EarlierElevenPreviousFourteen
import P196.Direct196Nongrowth.GrowingPreviousEighteenZeroK

/-! SOURCE_ONLY_UNCOMPILED. Whole31 is retained; the following zero-K-reflected implication keeps explicit same-column maps and further room. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.EarlierEighteenFollowingZeroK

theorem earlier_eighteen_following_zero_k_profiles
    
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
    (((carry e (i+1)=1 ∧ backCarry e ((N+1)+2) i=1 ∧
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
     (backCarry j (N+1) (i+1)=1 ∧ c (i+1)=9))) := by
  have hParent := _root_.P196.Direct196Nongrowth.EarlierElevenPreviousFourteen.earlier_eleven_previous_fourteen_forced
    m k j c b f a e d N i hm hk hj hc hb hf ha he hRoom hGrowth hNG hMaps hMPrevious hLow hBackPhases hDOptions hPreviousBackA hPrevious hNextRoom hNextMaps
  refine ⟨hParent,?_⟩
  intro hZero
  have hCore := hParent.2
  have hPhase :
      (backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧
        backCarry b (N+1) (i+1)=0) ∨ backCarry j (N+1) (i+1)=0 := by
    rcases hParent.1.2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 <;> omega
  have hIndex : (i+1)-1=i := by omega
  have hPreviousNext : m ((i+1)-1)=18 ∧ backCarry m N ((i+1)-1)=1 := by
    rw [hIndex]
    exact ⟨hCore.2.1,hCore.2.2.2.2.1⟩
  have hLowNext : carry m (i+1)=1 ∧ carry k (i+1)=1 ∧
      carry j (i+1)=0 ∧ carry c (i+1)=0 :=
    ⟨hCore.2.2.2.1,hCore.2.2.2.2.2.1,
      hCore.2.2.2.2.2.2.1,hCore.2.2.2.2.2.2.2.1⟩
  have hLaterSame :
      nextColumns m N ((i+1)+1)=k ((i+1)+1) ∧
      nextColumns k (N+1) ((i+1)+1)=j ((i+1)+1) := by
    simpa only [Nat.add_assoc] using hLaterMaps
  have hNext := _root_.P196.Direct196Nongrowth.GrowingPreviousEighteenZeroK.growing_previous_eighteen_zero_k_profiles
    m k j c b N (i+1) hm hk hj hc hb ⟨by omega,hNextRoom⟩ hGrowth.1
    ⟨hNG.1,hNG.2.1,hNG.2.2.1⟩
    ⟨hNextMaps.1,hNextMaps.2,hNextMiddleMaps.1,hNextMiddleMaps.2⟩
    hPreviousNext hLowNext ⟨hZero,hPhase⟩ (by omega) hLaterSame
  simpa only [Nat.add_assoc] using hNext

#print axioms P196.Direct196Nongrowth.EarlierEighteenFollowingZeroK.earlier_eighteen_following_zero_k_profiles
end P196.Direct196Nongrowth.EarlierEighteenFollowingZeroK
