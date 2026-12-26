import P196.Foundations.LychrelDigitSums

/-! A SAME-row coefficient-two exit cannot have the retained next cuts
and a small third successor at the next interior column. -/
namespace P196.Direct196Nongrowth.Q1127161716TwoTailExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he


private theorem growth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-(i-1))) =
      q i+q (i-1)+carry q i+carry q (L-i) := by
  have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  have hind : L-i+1 = L-(i-1) := by omega
  simpa only [hind] using he


private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem delayed_two_lower (v alpha s : Nat)
    (h : s+10*(v/10)=v+2+alpha) : 2≤s := by
  omega

private theorem two_zero_back_small_impossible
    (s beta d z gamma e w : Nat)
    (hsLower : 2≤s)
    (hsBack : 0=(s+beta)/10) (hsLow : d=(s+1)/10)
    (hfirst : z+10*d=2*s+1+beta)
    (hzBack : 0=(z+gamma)/10) (hzLow : e=z/10)
    (hsecond : w+10*e=2*z+gamma) (hsmall : w≤9) : False := by
  have hsLe : s≤9 := by omega
  have hzLe : z≤9 := by omega
  have heZero : e=0 := by omega
  have hzFour : z≤4 := by omega
  by_cases hsNine : s=9
  · have hbetaZero : beta=0 := by omega
    have hdOne : d=1 := by omega
    have hzNine : z=9 := by omega
    omega
  · have hsEight : s≤8 := by omega
    have hdZero : d=0 := by omega
    have hzFive : 5≤z := by omega
    omega

theorem growth_two_nongrowths_two_tail_impossible
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1≤i) (hi : i<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hprev : q (i-1)=2)
    (hqLow : carry q i=0)
    (hqBackPrev : carry q (L-(i-1))=0)
    (hsLow : carry (nextColumns q L) i=1)
    (hsBack : carry (nextColumns q L) (L+1-i)=0)
    (hzLow : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hzBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i)=0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i≤9) :
    False := by
  let M := L+1
  let s := nextColumns q L
  let z := nextColumns s M
  let w := nextColumns z M
  have hiM : i<M := by dsimp [M]; omega
  change carry s M=0 at hs0
  change carry z M=0 at hz0
  change carry s i=1 at hsLow
  change carry s (M-i)=0 at hsBack
  change carry z i=0 at hzLow
  change carry z (M-i)=0 at hzBack
  change w i≤9 at hsmall
  have wq : nextWidth q L=M := by simp [nextWidth,hg,M]
  have hs : Admissible M s := by
    simpa only [wq] using NormalizationBridge.admissible_next q L hq
  have ws : nextWidth s M=M := by simp [nextWidth,hs0]
  have hz : Admissible M z := by
    simpa only [ws] using NormalizationBridge.admissible_next s M hs
  have qLow : carry q (i+1)=q i/10 := by
    change (q i+carry q i)/10=q i/10
    rw [hqLow,Nat.add_zero]
  have grow := growth_equation q L i hq (by omega) hi hg
  change s i+10*(carry q (i+1)+carry q (L-(i-1)))=
    q i+q (i-1)+carry q i+carry q (L-i) at grow
  rw [qLow,hqBackPrev,hprev,hqLow] at grow
  have sBalance : s i+10*(q i/10)=q i+2+carry q (L-i) := by omega
  have sLower : 2≤s i := delayed_two_lower (q i) (carry q (L-i)) (s i) sBalance
  have sBack := back_equation s M i hs hiM
  rw [hsBack] at sBack
  have sLow : carry s (i+1)=(s i+1)/10 := by
    change (s i+carry s i)/10=(s i+1)/10
    rw [hsLow]
  have first := nongrowth_equation s M i hs hiM hs0
  change z i+10*(carry s (i+1)+carry s (M-i))=
    2*s i+carry s i+carry s (M-(i+1)) at first
  rw [hsBack,hsLow] at first
  have firstBalance : z i+10*carry s (i+1)=2*s i+1+carry s (M-(i+1)) := by omega
  have zBack := back_equation z M i hz hiM
  rw [hzBack] at zBack
  have zLow : carry z (i+1)=z i/10 := by
    change (z i+carry z i)/10=z i/10
    rw [hzLow,Nat.add_zero]
  have second := nongrowth_equation z M i hz hiM hz0
  change w i+10*(carry z (i+1)+carry z (M-i))=
    2*z i+carry z i+carry z (M-(i+1)) at second
  rw [hzBack,hzLow] at second
  have secondBalance : w i+10*carry z (i+1)=2*z i+carry z (M-(i+1)) := by omega
  exact two_zero_back_small_impossible
    (s i) (carry s (M-(i+1))) (carry s (i+1))
    (z i) (carry z (M-(i+1))) (carry z (i+1)) (w i)
    sLower sBack sLow firstBalance zBack zLow secondBalance hsmall

#print axioms P196.Direct196Nongrowth.Q1127161716TwoTailExclusion.growth_two_nongrowths_two_tail_impossible

end P196.Direct196Nongrowth.Q1127161716TwoTailExclusion
