import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.GrowingMatchedNineZeroRay

/-! SOURCE_ONLY_UNCOMPILED. A shifted two/four inlet enters the admitted reflected-zero nine ray. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem shifted_zero_nine_scalar (m k o n : Nat)
    (hm : m≤9) (hk : k≤9)
    (hOut : k=o+9) (hColumn : o+10*n=m+1) :
    m=9 ∧ k=9 := by
  have ho : o=0 := by omega
  have hn : n=1 := by omega
  constructor <;> omega

theorem growing_next_zero_nine_ray_impossible
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hNext : i+1<N) (hGrow : carry m N=1)
    (hMK : ∀ r, r<N+1 → nextColumns m N r=k r)
    (hMNine : m i=9) (hMLowNext : carry m (i+1)=1)
    (hMBack : backCarry m N i=0)
    (hKBackNext : backCarry k (N+1) (i+1)=0) : False := by
  have mb := back_bounds m N i hm (by omega)
  have hMBackNext : backCarry m N (i+1)=0 := by omega
  have hPred : (i+1)-1=i := by omega
  have gm := growth_identity m N (i+1) hm hGrow (by omega) hNext
  rw [hPred] at gm
  change nextColumns m N (i+1)+10*backCarry m N i =
      output m (i+1)+m i+backCarry m N (i+1) at gm
  rw [hMK (i+1) (by omega)] at gm
  have hOut : k (i+1)=output m (i+1)+9 := by omega
  have mbNext := back_bounds m N (i+1) hm hNext
  have kbNext := back_bounds k (N+1) (i+1) hk (by omega)
  have hMNextBound : m (i+1)≤9 := by omega
  have hKNextBound : k (i+1)≤9 := by omega
  have cm := column_equation m (i+1)
  have hColumn :
      output m (i+1)+10*carry m ((i+1)+1)=m (i+1)+1 := by omega
  obtain ⟨hMNineNext,hKNineNext⟩ :=
    shifted_zero_nine_scalar (m (i+1)) (k (i+1))
      (output m (i+1)) (carry m ((i+1)+1))
      hMNextBound hKNextBound hOut hColumn
  exact GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible
    m k N (i+1) hm hk hNext hGrow hMK
    hMNineNext hKNineNext hMLowNext hMBackNext hKBackNext

#print axioms growing_next_zero_nine_ray_impossible
end P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay
