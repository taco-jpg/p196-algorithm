import P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay
import P196.Direct196Nongrowth.SevenFourForwardContinuation

/-! SOURCE_ONLY_UNCOMPILED. Preserve the complete four-NG corridor and exclude only its two/four arm on the same growing predecessor. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.SevenFourMatchedTwoExclusion

theorem four_nongrowing_one_back_matched_four
    (m k j c b f : Nat → Nat) (N i h : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b)
    (hi0 : 0<i) (hNext : i+1<N)
    (hMGrow : carry m N=1) (hKNG : carry k (N+1)=0)
    (hJNG : carry j (N+1)=0) (hCNG : carry c (N+1)=0)
    (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N+1 → nextColumns m N r=k r)
    (hKJ : nextColumns k (N+1) i=j i)
    (hJC : nextColumns j (N+1) i=c i)
    (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=1)
    (hK : 2≤k i)
    (hMatched : m (i-1)=3+9*h ∧ carry m i=h ∧ backCarry m N (i-1)=h) :
    (c i=9 ∧ b i=9 ∧ f i=9 ∧
      carry k (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
      backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=0 ∧
      backCarry b (N+1) (i+1)=1 ∧
      ((k i=2 ∧ j i=4 ∧ carry j (i+1)=0 ∧ backCarry k (N+1) (i+1)=0) ∨
       (k i=4 ∧ j i=9 ∧ carry j (i+1)=1 ∧ backCarry k (N+1) (i+1)=1))) ∧
    (k i=4 ∧ j i=9 ∧ carry j (i+1)=1 ∧ backCarry k (N+1) (i+1)=1) := by
  have hOld :=
    SevenFourForwardContinuation.four_nongrowing_one_back_nine
      k j c b f (N+1) i hk hj hc hb (by omega)
      hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hLow hBack hK
  refine ⟨hOld, ?_⟩
  rcases hOld with
    ⟨hC,hB,hF,hKNext,hCNext,hBNext,hJBackNext,hCBackNext,hBBackNext,hCases⟩
  rcases hCases with hTwo | hFour
  · have hInv :=
      SevenFourForwardContinuation.growing_matched_three_output_two_inverse
        m k N i h hm ⟨hi0,by omega⟩ hMGrow
        (hMK i (by omega)) hMatched hTwo.1
    exact False.elim
      (GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible
        m k N i hm hk hNext hMGrow hMK
        hInv.2.1 hInv.2.2.1 hInv.2.2.2.1 hTwo.2.2.2)
  · exact hFour

#print axioms four_nongrowing_one_back_matched_four
end P196.Direct196Nongrowth.SevenFourMatchedTwoExclusion
