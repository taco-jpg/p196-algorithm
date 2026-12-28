import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. A growing M-to-K edge cannot contain the reflected-zero nine ray. The complete same-row edge is required, including its outer column. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingMatchedNineZeroRay

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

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

theorem growing_matched_nine_zero_ray_impossible
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hi : i<N) (hGrow : carry m N=1)
    (hMK : ∀ r, r<N+1 → nextColumns m N r=k r)
    (hMNine : m i=9) (hKNine : k i=9) (hLow : carry m i=1)
    (hMBack : backCarry m N i=0) (hKBack : backCarry k (N+1) i=0) : False := by
  have hStep (j : Nat) (hj : j+1<N)
      (hmj : m j=9) (hkj : k j=9) (hlj : carry m j=1)
      (hmbj : backCarry m N j=0) (hkbj : backCarry k (N+1) j=0) :
      m (j+1)=9 ∧ k (j+1)=9 ∧ carry m (j+1)=1 ∧
      backCarry m N (j+1)=0 ∧ backCarry k (N+1) (j+1)=0 := by
    have lm := low_bounds m j
    have mb := back_bounds m N j hm (by omega)
    have kb := back_bounds k (N+1) j hk (by omega)
    have hlNext : carry m (j+1)=1 := by omega
    have hmBackNext : backCarry m N (j+1)=0 := by omega
    have hkBackNext : backCarry k (N+1) (j+1)=0 := by omega
    have hPrev : (j+1)-1=j := by omega
    have gm := growth_identity m N (j+1) hm hGrow (by omega) hj
    rw [hPrev] at gm
    change nextColumns m N (j+1)+10*backCarry m N j =
      output m (j+1)+m j+backCarry m N (j+1) at gm
    rw [hMK (j+1) (by omega)] at gm
    have kbNext := back_bounds k (N+1) (j+1) hk (by omega)
    have hkNext : k (j+1)=9 := by omega
    have hoNext : output m (j+1)=0 := by omega
    have hSucc : (j+1)+1=j+2 := by omega
    have cmNext :
        output m (j+1)+10*carry m (j+2)=m (j+1)+carry m (j+1) := by
      simpa only [hSucc] using (column_equation m (j+1))
    have hmBound : m (j+1)≤18 := hm.2.2.1 (j+1) hj
    have hmNext : m (j+1)=9 := by omega
    exact ⟨hmNext,hkNext,hlNext,hmBackNext,hkBackNext⟩
  have hWalk : ∀ d, i+d<N →
      m (i+d)=9 ∧ k (i+d)=9 ∧ carry m (i+d)=1 ∧
      backCarry m N (i+d)=0 ∧ backCarry k (N+1) (i+d)=0 := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using
        (show m i=9 ∧ k i=9 ∧ carry m i=1 ∧
          backCarry m N i=0 ∧ backCarry k (N+1) i=0 from
          ⟨hMNine,hKNine,hLow,hMBack,hKBack⟩)
    | succ d ih =>
      intro hd
      have hIndex : i+Nat.succ d=(i+d)+1 := by omega
      rw [hIndex] at hd ⊢
      obtain ⟨hmj,hkj,hlj,hmbj,hkbj⟩ := ih (by omega)
      exact hStep (i+d) hd hmj hkj hlj hmbj hkbj
  have hEndIndex : i+(N-1-i)=N-1 := by omega
  have hEnd := hWalk (N-1-i) (by omega)
  rw [hEndIndex] at hEnd
  have hSymM : m 0=m (N-1) := by
    simpa only [Nat.sub_zero] using (hm.2.2.2.1 0 (by omega))
  have hMZero : m 0=9 := hSymM.trans hEnd.1
  have hEndSucc : (N-1)+1=N := by omega
  have kbEnd :
      10*backCarry k (N+1) (N-1)≤k (N-1)+backCarry k (N+1) N ∧
      k (N-1)+backCarry k (N+1) N≤10*backCarry k (N+1) (N-1)+9 := by
    simpa only [hEndSucc] using
      (back_bounds k (N+1) (N-1) hk (by omega))
  have hKBackN : backCarry k (N+1) N=0 := by
    have hKNineLast := hEnd.2.1
    have hKBackLast := hEnd.2.2.2.2
    omega
  have hReflect : (N+1)-N=1 := by omega
  have hKLowOne : carry k 1=0 := by
    simpa only [backCarry,hReflect] using hKBackN
  have hMCarryZero : carry m 0=0 := rfl
  have lmZero : 10*carry m 1≤m 0+carry m 0 ∧
      m 0+carry m 0≤10*carry m 1+9 := low_bounds m 0
  have hMLowOne : carry m 1=0 := by omega
  have hOuter := next_column_overflow_outer m N hm.1 hGrow
  rw [hMK 0 (by omega)] at hOuter
  have hKZero : k 0=10 := by omega
  have hKCarryZero : carry k 0=0 := rfl
  have lkZero : 10*carry k 1≤k 0+carry k 0 ∧
      k 0+carry k 0≤10*carry k 1+9 := low_bounds k 0
  omega

#print axioms growing_matched_nine_zero_ray_impossible
end P196.Direct196Nongrowth.GrowingMatchedNineZeroRay
