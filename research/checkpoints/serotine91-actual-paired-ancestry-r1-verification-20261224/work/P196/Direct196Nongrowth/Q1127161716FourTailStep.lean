import P196.Foundations.LychrelDigitSums

/-!
One arbitrary-index SAME-row step after coefficient four.
The hypotheses retain the actual admissible q, its growth, and its two
nongrowing successors. Every low or reflected cut is the actual carry of
one of those supplied rows. Only the third successor at i is required small.
No orbit age, earlier fixed prefix, palindrome, or free-bit premise is added.
This source has not been run through a native gate.
-/
namespace P196.Direct196Nongrowth.Q1127161716FourTailStep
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

private theorem two_nongrowths_small_profile
    (a beta gamma d b e r : Nat)
    (hbeta : beta ≤ 1) (hgamma : gamma ≤ 1) (_ha : a ≤ 18)
    (hsBack : 1 = (a+beta)/10) (hsLow : d = (a+1)/10)
    (hfirst : b+10*(d+1) = 2*a+1+beta)
    (htBack : 0 = (b+gamma)/10) (htLow : e = (b+1)/10)
    (hsecond : r+10*e = 2*b+1+gamma) (hsmall : r ≤ 9) :
    (a=9 ∨ a=10 ∨ a=11 ∨ a=14) ∧ d=1 ∧
    (a=9 → beta=1 ∧ b=0 ∧ r=1+gamma ∧ e=0) ∧
    (a=10 → b=1+beta ∧ r=3+2*beta+gamma ∧ e=0) ∧
    (a=11 → b=3+beta ∧ r=7+2*beta+gamma ∧ beta+gamma≤1 ∧ e=0) ∧
    (a=14 → beta=0 ∧ gamma=0 ∧ b=9 ∧ r=9 ∧ e=1) := by
  have haLo : 9 ≤ a := by omega
  have hd : d=1 := by omega
  have hbLe : b ≤ 9 := by omega
  have hbalance : b+19 = 2*a+beta := by omega
  have haCases : a=9 ∨ a=10 ∨ a=11 ∨ a=14 := by
    by_cases hb9 : b=9
    · have ha14 : a=14 := by omega
      omega
    · have hb8 : b≤8 := by omega
      have he0 : e=0 := by omega
      have hb4 : b≤4 := by omega
      have ha11 : a≤11 := by omega
      omega
  refine ⟨haCases,hd,?_,?_,?_,?_⟩
  · intro ha9
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · intro ha10
    refine ⟨?_,?_,?_⟩ <;> omega
  · intro ha11
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · intro ha14
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem four_tail_scalar
    (v eta alpha beta gamma c a d b e r : Nat)
    (heta : eta ≤ 1) (hbeta : beta ≤ 1) (hgamma : gamma ≤ 1)
    (hv : v ≤ 18) (ha : a ≤ 18)
    (hqBack : alpha = (v+eta)/10) (hqLow : c = v/10)
    (hg : a+10*c = v+4+alpha)
    (hsBack : 1 = (a+beta)/10) (hsLow : d = (a+1)/10)
    (hfirst : b+10*(d+1) = 2*a+1+beta)
    (htBack : 0 = (b+gamma)/10) (htLow : e = (b+1)/10)
    (hsecond : r+10*e = 2*b+1+gamma) (hsmall : r ≤ 9) :
    (v=5 ∨ v=6 ∨ v=7 ∨ v=9 ∨ v=14 ∨ v=15 ∨ v=16) ∧
    (a=9 ∨ a=10 ∨ a=11 ∨ a=14) ∧ d=1 ∧
    (v=5 ∨ v=14 → a=9 ∧ beta=1 ∧ b=0 ∧ r=1+gamma ∧ e=0) ∧
    (v=6 ∨ v=15 → a=10 ∧ b=1+beta ∧ r=3+2*beta+gamma ∧ e=0) ∧
    (v=7 ∨ v=16 → a=11 ∧ b=3+beta ∧ r=7+2*beta+gamma ∧
      beta+gamma≤1 ∧ e=0) ∧
    (v=9 → eta=1 ∧ alpha=1 ∧ c=0 ∧ a=14 ∧ beta=0 ∧
      gamma=0 ∧ b=9 ∧ r=9 ∧ e=1) := by
  rcases two_nongrowths_small_profile a beta gamma d b e r
    hbeta hgamma ha hsBack hsLow hfirst htBack htLow hsecond hsmall with
    ⟨haCases,hd,ha9,ha10,ha11,ha14⟩
  have hvCases : v=5 ∨ v=6 ∨ v=7 ∨ v=9 ∨ v=14 ∨ v=15 ∨ v=16 := by
    by_cases hv8 : v≤8
    · have halpha : alpha=0 := by omega
      have hc : c=0 := by omega
      have hav : a=v+4 := by omega
      omega
    · by_cases hv9 : v=9
      · omega
      · have hv10 : 10≤v := by omega
        have halpha : alpha=1 := by omega
        have hc : c=1 := by omega
        have hav : a+5=v := by omega
        omega
  refine ⟨hvCases,haCases,hd,?_,?_,?_,?_⟩
  · intro hvCase
    have h : a=9 := by
      rcases hvCase with h|h <;> omega
    exact ⟨h,ha9 h⟩
  · intro hvCase
    have h : a=10 := by
      rcases hvCase with h|h <;> omega
    exact ⟨h,ha10 h⟩
  · intro hvCase
    have h : a=11 := by
      rcases hvCase with h|h <;> omega
    exact ⟨h,ha11 h⟩
  · intro hv9
    have hc : c=0 := by omega
    have h : a=14 := by omega
    have halpha : alpha=1 := by omega
    have heta1 : eta=1 := by omega
    rcases ha14 h with ⟨hbeta0,hgamma0,hb9,hr9,he1⟩
    exact ⟨heta1,halpha,hc,h,hbeta0,hgamma0,hb9,hr9,he1⟩

theorem growth_two_nongrowths_four_tail_step
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1 ≤ i) (hi : i < L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hprev : q (i-1) = 4)
    (hqLow : carry q i = 0)
    (hqBackPrev : carry q (L-(i-1)) = 0)
    (hsLow : carry (nextColumns q L) i = 1)
    (hsBack : carry (nextColumns q L) (L+1-i) = 1)
    (htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    (q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16) ∧
    (s i=9 ∨ s i=10 ∨ s i=11 ∨ s i=14) ∧ carry s (i+1)=1 ∧
    (q i=5 ∨ q i=14 → s i=9 ∧ carry s (L+1-(i+1))=1 ∧
      t i=0 ∧ r i=1+carry t (L+1-(i+1)) ∧ carry t (i+1)=0) ∧
    (q i=6 ∨ q i=15 → s i=10 ∧ t i=1+carry s (L+1-(i+1)) ∧
      r i=3+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry t (i+1)=0) ∧
    (q i=7 ∨ q i=16 → s i=11 ∧ t i=3+carry s (L+1-(i+1)) ∧
      r i=7+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry s (L+1-(i+1))+carry t (L+1-(i+1))≤1 ∧ carry t (i+1)=0) ∧
    (q i=9 → carry q (L-(i+1))=1 ∧ carry q (L-i)=1 ∧
      carry q (i+1)=0 ∧ s i=14 ∧ carry s (L+1-(i+1))=0 ∧
      carry t (L+1-(i+1))=0 ∧ t i=9 ∧ r i=9 ∧ carry t (i+1)=1) := by
  let M := L+1
  let s := nextColumns q L
  let t := nextColumns s M
  let r := nextColumns t M
  have hiM : i < M := by dsimp [M]; omega
  change carry s M = 0 at hs0
  change carry t M = 0 at ht0
  change carry s i = 1 at hsLow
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
  have qBack := back_equation q L i hq hi
  have qLow : carry q (i+1) = q i/10 := by
    change (q i+carry q i)/10 = q i/10
    rw [hqLow,Nat.add_zero]
  have se := growth_equation q L i hq (by omega) hi hg
  change s i+10*(carry q (i+1)+carry q (L-(i-1))) =
    q i+q (i-1)+carry q i+carry q (L-i) at se
  rw [hqBackPrev,hprev,hqLow] at se
  have sBalance : s i+10*carry q (i+1) = q i+4+carry q (L-i) := by omega
  have sBack := back_equation s M i ads hiM
  rw [hsBack] at sBack
  have sLow : carry s (i+1) = (s i+1)/10 := by
    change (s i+carry s i)/10 = (s i+1)/10
    rw [hsLow]
  have te := nongrowth_equation s M i ads hiM hs0
  change t i+10*(carry s (i+1)+carry s (M-i)) =
    2*s i+carry s i+carry s (M-(i+1)) at te
  rw [hsBack,hsLow] at te
  have tBalance : t i+10*(carry s (i+1)+1) =
      2*s i+1+carry s (M-(i+1)) := by omega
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
  exact four_tail_scalar (q i) (carry q (L-(i+1))) (carry q (L-i))
    (carry s (M-(i+1))) (carry t (M-(i+1))) (carry q (i+1))
    (s i) (carry s (i+1)) (t i) (carry t (i+1)) (r i)
    etaBound betaBound gammaBound qBound sBound qBack qLow sBalance
    sBack sLow tBalance tBack tLow rBalance hsmall

#print axioms growth_two_nongrowths_four_tail_step

end P196.Direct196Nongrowth.Q1127161716FourTailStep
