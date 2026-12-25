import P196.Foundations.LychrelDigitSums

/-!
One arbitrary-index SAME-row nine-tail step.
All reflected cuts are actual carries of the supplied row and its two
successors. The only smallness premise concerns the third successor at the
chosen index. No earlier prefix, orbit age or palindrome premise is added.
Source-only until independent review and an original strict gate.
-/
namespace P196.Direct196Nongrowth.Q1127161716NineTailStep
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

private theorem tail_scalar
    (v eta beta gamma c a d b e r : Nat)
    (heta : eta ≤ 1) (hbeta : beta ≤ 1) (hgamma : gamma ≤ 1)
    (hv : v ≤ 18) (_ha : a ≤ 18) (hb : b ≤ 18)
    (hqB : 0 = (v+eta)/10) (hqL : c = (v+1)/10)
    (hg : a+10*c = v+10)
    (hsB : 1 = (a+beta)/10) (hsL : d = a/10)
    (hng : b+10*(d+1) = 2*a+beta)
    (hzB : 0 = (b+gamma)/10) (hzL : e = (b+1)/10)
    (hw : r+10*e = 2*b+1+gamma) (hr : r ≤ 9) :
    (v=0 ∨ v=1 ∨ v=2 ∨ v=4 ∨ v=9) ∧
    (v=2 → beta=0 ∧ gamma=0) ∧
    (v=4 → beta=1 ∧ gamma=0) ∧
    (v=9 → eta=0 ∧ beta=1 ∧ gamma=0 ∧ a=9 ∧ b=9 ∧ r=9 ∧
      c=1 ∧ d=0 ∧ e=1) := by
  have hvle : v ≤ 9 := by omega
  by_cases hv9 : v = 9
  · have heta0 : eta = 0 := by omega
    have hc1 : c = 1 := by omega
    have ha9 : a = 9 := by omega
    have hbeta1 : beta = 1 := by omega
    have hd0 : d = 0 := by omega
    have hb9 : b = 9 := by omega
    have he1 : e = 1 := by omega
    have hgamma0 : gamma = 0 := by omega
    have hr9 : r = 9 := by omega
    refine ⟨by omega,?_,?_,?_⟩
    · intro hv2
      omega
    · intro hv4
      omega
    · intro _
      exact ⟨heta0,hbeta1,hgamma0,ha9,hb9,hr9,hc1,hd0,he1⟩
  · have hv8 : v ≤ 8 := by omega
    have hc0 : c = 0 := by omega
    have haEq : a = v+10 := by omega
    have hd1 : d = 1 := by omega
    have hbEq : b = 2*v+beta := by omega
    have hbLe : b ≤ 9 := by omega
    by_cases hb9 : b = 9
    · have hv4 : v = 4 := by omega
      have hbeta1 : beta = 1 := by omega
      have hgamma0 : gamma = 0 := by omega
      refine ⟨by omega,?_,?_,?_⟩
      · intro hv2
        omega
      · intro _
        exact ⟨hbeta1,hgamma0⟩
      · intro h9
        exact False.elim (hv9 h9)
    · have hb8 : b ≤ 8 := by omega
      have he0 : e = 0 := by omega
      have hb4 : b ≤ 4 := by omega
      have hv2 : v ≤ 2 := by omega
      refine ⟨by omega,?_,?_,?_⟩
      · intro h2
        constructor <;> omega
      · intro h4
        omega
      · intro h9
        exact False.elim (hv9 h9)

theorem growth_two_nongrowths_nine_tail_step
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1 ≤ i) (hi : i < L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hprev : q (i-1) = 9)
    (hqLow : carry q i = 1)
    (hqBackPrev : carry q (L-(i-1)) = 0)
    (hqBack : carry q (L-i) = 0)
    (hsLow : carry (nextColumns q L) i = 0)
    (hsBack : carry (nextColumns q L) (L+1-i) = 1)
    (htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    (q i = 0 ∨ q i = 1 ∨ q i = 2 ∨ q i = 4 ∨ q i = 9) ∧
    (q i = 2 → carry s (L+1-(i+1)) = 0 ∧ carry t (L+1-(i+1)) = 0) ∧
    (q i = 4 → carry s (L+1-(i+1)) = 1 ∧ carry t (L+1-(i+1)) = 0) ∧
    (q i = 9 → carry q (L-(i+1)) = 0 ∧ carry s (L+1-(i+1)) = 1 ∧
      carry t (L+1-(i+1)) = 0 ∧ s i = 9 ∧ t i = 9 ∧ r i = 9 ∧
      carry q (i+1) = 1 ∧ carry s (i+1) = 0 ∧ carry t (i+1) = 1) := by
  let M := L+1
  let s := nextColumns q L
  let t := nextColumns s M
  let r := nextColumns t M
  have hiM : i < M := by dsimp [M]; omega
  change carry s M = 0 at hs0
  change carry t M = 0 at ht0
  change carry s i = 0 at hsLow
  change carry s (M-i) = 1 at hsBack
  change carry t i = 1 at htLow
  change carry t (M-i) = 0 at htBack
  change r i ≤ 9 at hsmall
  have wq : nextWidth q L = M := by simp [nextWidth,hg,M]
  have ads : Admissible M s := by
    simpa only [wq] using NormalizationBridge.admissible_next q L hq
  have ws : nextWidth s M = M := by simp [nextWidth,hs0]
  have adt : Admissible M t := by
    simpa only [ws] using NormalizationBridge.admissible_next s M ads
  have etaBound := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have betaBound := carry_bounded s M ads.2.2.1 (M-(i+1)) (Nat.sub_le M (i+1))
  have gammaBound := carry_bounded t M adt.2.2.1 (M-(i+1)) (Nat.sub_le M (i+1))
  have qBound := hq.2.2.1 i hi
  have sBound := ads.2.2.1 i hiM
  have tBound := adt.2.2.1 i hiM
  have qBack := back_equation q L i hq hi
  rw [hqBack] at qBack
  have qLow : carry q (i+1) = (q i+1)/10 := by
    change (q i+carry q i)/10 = (q i+1)/10
    rw [hqLow]
  have se := growth_equation q L i hq (by omega) hi hg
  change s i + 10*(carry q (i+1)+carry q (L-(i-1))) =
    q i+q (i-1)+carry q i+carry q (L-i) at se
  rw [hqBackPrev,hprev,hqLow,hqBack] at se
  have sBalance : s i+10*carry q (i+1) = q i+10 := by omega
  have sBack := back_equation s M i ads hiM
  rw [hsBack] at sBack
  have sLow : carry s (i+1) = s i/10 := by
    change (s i+carry s i)/10 = s i/10
    rw [hsLow,Nat.add_zero]
  have te := nongrowth_equation s M i ads hiM hs0
  change t i+10*(carry s (i+1)+carry s (M-i)) =
    2*s i+carry s i+carry s (M-(i+1)) at te
  rw [hsBack,hsLow] at te
  have tBalance : t i+10*(carry s (i+1)+1) =
      2*s i+carry s (M-(i+1)) := by omega
  have tBack := back_equation t M i adt hiM
  rw [htBack] at tBack
  have tLow : carry t (i+1) = (t i+1)/10 := by
    change (t i+carry t i)/10 = (t i+1)/10
    rw [htLow]
  have re := nongrowth_equation t M i adt hiM ht0
  change r i+10*(carry t (i+1)+carry t (M-i)) =
    2*t i+carry t i+carry t (M-(i+1)) at re
  rw [htBack,htLow] at re
  have rBalance : r i+10*carry t (i+1) =
      2*t i+1+carry t (M-(i+1)) := by omega
  exact tail_scalar (q i) (carry q (L-(i+1))) (carry s (M-(i+1)))
    (carry t (M-(i+1))) (carry q (i+1)) (s i) (carry s (i+1))
    (t i) (carry t (i+1)) (r i) etaBound betaBound gammaBound
    qBound sBound tBound qBack qLow sBalance sBack sLow
    tBalance tBack tLow rBalance hsmall

#print axioms growth_two_nongrowths_nine_tail_step

end P196.Direct196Nongrowth.Q1127161716NineTailStep
