import P196.Foundations.LychrelDigitSums

/-! Actual reflected-one nine-tail transport, with a finite first exit.
The current q reflected cut is derived from the previous actual cut.
No free-bit public premise, orbit-age condition, or fixed-width search is used.
This source has not yet passed original native verification. -/
namespace P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep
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

private theorem two_nongrowths_zero_back_profile
    (a beta gamma d b e r : Nat)
    (hbeta : beta ≤ 1) (hgamma : gamma ≤ 1)
    (hsBack : 0 = (a+beta)/10) (hsLow : d = (a+1)/10)
    (hfirst : b+10*d = 2*a+1+beta)
    (htBack : 0 = (b+gamma)/10) (htLow : e = (b+1)/10)
    (hsecond : r+10*e = 2*b+1+gamma) (hsmall : r ≤ 9) :
    (a=0 ∨ a=1 ∨ a=4 ∨ a=9) ∧
    (a=0 → d=0 ∧ b=1+beta ∧ r=3+2*beta+gamma ∧ e=0) ∧
    (a=1 → d=0 ∧ b=3+beta ∧ r=7+2*beta+gamma ∧ beta+gamma≤1 ∧ e=0) ∧
    (a=4 → d=0 ∧ beta=0 ∧ b=9 ∧ gamma=0 ∧ r=9 ∧ e=1) ∧
    (a=9 → d=1 ∧ beta=0 ∧ b=9 ∧ gamma=0 ∧ r=9 ∧ e=1) := by
  have haLe : a ≤ 9 := by omega
  have hbLe : b ≤ 9 := by omega
  have haCases : a=0 ∨ a=1 ∨ a=4 ∨ a=9 := by
    by_cases ha9 : a=9
    · omega
    · have ha8 : a≤8 := by omega
      have hd0 : d=0 := by omega
      have hbEq : b=2*a+1+beta := by omega
      by_cases hb9 : b=9
      · have ha4 : a=4 := by omega
        omega
      · have hb8 : b≤8 := by omega
        have he0 : e=0 := by omega
        have hb4 : b≤4 := by omega
        have ha1 : a≤1 := by omega
        omega
  refine ⟨haCases,?_,?_,?_,?_⟩
  · intro ha0
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · intro ha1
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega
  · intro ha4
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega
  · intro ha9
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem mirrored_nine_tail_scalar
    (v eta beta gamma c a d b e r : Nat)
    (heta : eta ≤ 1) (hbeta : beta ≤ 1) (hgamma : gamma ≤ 1)
    (hv : v ≤ 18)
    (hqBack : 1 = (v+eta)/10) (hqLow : c = v/10)
    (hg : a+10*c = v)
    (hsBack : 0 = (a+beta)/10) (hsLow : d = (a+1)/10)
    (hfirst : b+10*d = 2*a+1+beta)
    (htBack : 0 = (b+gamma)/10) (htLow : e = (b+1)/10)
    (hsecond : r+10*e = 2*b+1+gamma) (hsmall : r ≤ 9) :
    (v=9 ∨ v=10 ∨ v=11 ∨ v=14) ∧ (a=0 ∨ a=1 ∨ a=4 ∨ a=9) ∧
    (v=9 → eta=1 ∧ c=0 ∧ a=9 ∧ beta=0 ∧ b=9 ∧ gamma=0 ∧ r=9 ∧ d=1 ∧ e=1) ∧
    (v=10 → c=1 ∧ a=0 ∧ d=0 ∧ b=1+beta ∧ r=3+2*beta+gamma ∧ e=0) ∧
    (v=11 → c=1 ∧ a=1 ∧ d=0 ∧ b=3+beta ∧ r=7+2*beta+gamma ∧ beta+gamma≤1 ∧ e=0) ∧
    (v=14 → c=1 ∧ a=4 ∧ d=0 ∧ beta=0 ∧ b=9 ∧ gamma=0 ∧ r=9 ∧ e=1) := by
  rcases two_nongrowths_zero_back_profile a beta gamma d b e r
    hbeta hgamma hsBack hsLow hfirst htBack htLow hsecond hsmall with
    ⟨haCases,ha0,ha1,ha4,ha9⟩
  have hvLo : 9 ≤ v := by omega
  have hvCases : v=9 ∨ v=10 ∨ v=11 ∨ v=14 := by
    by_cases hv9 : v=9
    · omega
    · have hv10 : 10≤v := by omega
      have hc1 : c=1 := by omega
      omega
  refine ⟨hvCases,haCases,?_,?_,?_,?_⟩
  · intro hv9
    have hc0 : c=0 := by omega
    have ha : a=9 := by omega
    have heta1 : eta=1 := by omega
    obtain ⟨hd1,hbeta0,hb9,hgamma0,hr9,he1⟩ := ha9 ha
    exact ⟨heta1,hc0,ha,hbeta0,hb9,hgamma0,hr9,hd1,he1⟩
  · intro hv10
    have hc1 : c=1 := by omega
    have ha : a=0 := by omega
    obtain ⟨hd0,hb,hr,he0⟩ := ha0 ha
    exact ⟨hc1,ha,hd0,hb,hr,he0⟩
  · intro hv11
    have hc1 : c=1 := by omega
    have ha : a=1 := by omega
    obtain ⟨hd0,hb,hr,hbits,he0⟩ := ha1 ha
    exact ⟨hc1,ha,hd0,hb,hr,hbits,he0⟩
  · intro hv14
    have hc1 : c=1 := by omega
    have ha : a=4 := by omega
    obtain ⟨hd0,hbeta0,hb9,hgamma0,hr9,he1⟩ := ha4 ha
    exact ⟨hc1,ha,hd0,hbeta0,hb9,hgamma0,hr9,he1⟩

theorem growth_two_nongrowths_mirrored_nine_tail_step
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1 ≤ i) (hi : i < L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hprev : q (i-1) = 9)
    (hqLow : carry q i = 0)
    (hqBackPrev : carry q (L-(i-1)) = 1)
    (hsLow : carry (nextColumns q L) i = 1)
    (hsBack : carry (nextColumns q L) (L+1-i) = 0)
    (htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    carry q (L-i)=1 ∧
    (q i=9 ∨ q i=10 ∨ q i=11 ∨ q i=14) ∧
    (s i=0 ∨ s i=1 ∨ s i=4 ∨ s i=9) ∧
    (q i=9 → carry q (L-(i+1))=1 ∧ carry q (i+1)=0 ∧
      s i=9 ∧ carry s (L+1-(i+1))=0 ∧ t i=9 ∧
      carry t (L+1-(i+1))=0 ∧ r i=9 ∧ carry s (i+1)=1 ∧ carry t (i+1)=1) ∧
    (q i=10 → carry q (i+1)=1 ∧ s i=0 ∧ carry s (i+1)=0 ∧
      t i=1+carry s (L+1-(i+1)) ∧
      r i=3+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧ carry t (i+1)=0) ∧
    (q i=11 → carry q (i+1)=1 ∧ s i=1 ∧ carry s (i+1)=0 ∧
      t i=3+carry s (L+1-(i+1)) ∧
      r i=7+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry s (L+1-(i+1))+carry t (L+1-(i+1))≤1 ∧ carry t (i+1)=0) ∧
    (q i=14 → carry q (i+1)=1 ∧ s i=4 ∧ carry s (i+1)=0 ∧
      carry s (L+1-(i+1))=0 ∧ t i=9 ∧ carry t (L+1-(i+1))=0 ∧
      r i=9 ∧ carry t (i+1)=1) := by
  let M := L+1
  let s := nextColumns q L
  let t := nextColumns s M
  let r := nextColumns t M
  have hiM : i < M := by dsimp [M]; omega
  change carry s M = 0 at hs0
  change carry t M = 0 at ht0
  change carry s i = 1 at hsLow
  change carry s (M-i) = 0 at hsBack
  change carry t i = 1 at htLow
  change carry t (M-i) = 0 at htBack
  change r i ≤ 9 at hsmall
  have wq : nextWidth q L = M := by simp [nextWidth,hg,M]
  have ads : Admissible M s := by
    simpa only [wq] using NormalizationBridge.admissible_next q L hq
  have ws : nextWidth s M = M := by simp [nextWidth,hs0]
  have adt : Admissible M t := by
    simpa only [ws] using NormalizationBridge.admissible_next s M ads
  have qCurrentBound := carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le L i)
  have qPreviousBack := back_equation q L (i-1) hq (by omega)
  have hPrevIndex : i-1+1 = i := by omega
  rw [hPrevIndex,hprev,hqBackPrev] at qPreviousBack
  have hqBackCurrent : carry q (L-i) = 1 := by omega
  have etaBound := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have betaBound := carry_bounded s M ads.2.2.1 (M-(i+1)) (Nat.sub_le M (i+1))
  have gammaBound := carry_bounded t M adt.2.2.1 (M-(i+1)) (Nat.sub_le M (i+1))
  have qBound := hq.2.2.1 i hi
  have qBack := back_equation q L i hq hi
  rw [hqBackCurrent] at qBack
  have qLow : carry q (i+1) = q i/10 := by
    change (q i+carry q i)/10 = q i/10
    rw [hqLow,Nat.add_zero]
  have se := growth_equation q L i hq (by omega) hi hg
  change s i+10*(carry q (i+1)+carry q (L-(i-1))) =
    q i+q (i-1)+carry q i+carry q (L-i) at se
  rw [hqBackPrev,hprev,hqLow,hqBackCurrent] at se
  have sBalance : s i+10*carry q (i+1) = q i := by omega
  have sBack := back_equation s M i ads hiM
  rw [hsBack] at sBack
  have sLow : carry s (i+1) = (s i+1)/10 := by
    change (s i+carry s i)/10 = (s i+1)/10
    rw [hsLow]
  have te := nongrowth_equation s M i ads hiM hs0
  change t i+10*(carry s (i+1)+carry s (M-i)) =
    2*s i+carry s i+carry s (M-(i+1)) at te
  rw [hsBack,hsLow] at te
  have tBalance : t i+10*carry s (i+1) =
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
  refine ⟨hqBackCurrent,?_⟩
  exact mirrored_nine_tail_scalar (q i) (carry q (L-(i+1)))
    (carry s (M-(i+1))) (carry t (M-(i+1))) (carry q (i+1))
    (s i) (carry s (i+1)) (t i) (carry t (i+1)) (r i)
    etaBound betaBound gammaBound qBound qBack qLow sBalance
    sBack sLow tBalance tBack tLow rBalance hsmall


theorem mirrored_nine_run_has_first_exit
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1 ≤ i) (hi : i < L)
    (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (ht0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hprev : q (i-1) = 9)
    (hqLow : carry q i = 0)
    (hqBackPrev : carry q (L-(i-1)) = 1)
    (hsLow : carry (nextColumns q L) i = 1)
    (hsBack : carry (nextColumns q L) (L+1-i) = 0)
    (htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)
    (hsmall : ∀ j, j < L → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j ≤ 9) :
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    ∃ j, i≤j ∧ j<L ∧ (q j=10 ∨ q j=11 ∨ q j=14) ∧
      q (j-1)=9 ∧ carry q j=0 ∧ carry q (L-(j-1))=1 ∧
      carry s j=1 ∧ carry s (L+1-j)=0 ∧
      carry t j=1 ∧ carry t (L+1-j)=0 ∧
      (∀ k, i≤k → k<j → q k=9) := by
  let s := nextColumns q L
  let t := nextColumns s (L+1)
  let r := nextColumns t (L+1)
  change carry s (L+1) = 0 at hs0
  change carry t (L+1) = 0 at ht0
  change carry s i = 1 at hsLow
  change carry s (L+1-i) = 0 at hsBack
  change carry t i = 1 at htLow
  change carry t (L+1-i) = 0 at htBack
  change ∀ j, j < L → r j ≤ 9 at hsmall
  have hgo : ∀ n i, L-i=n → 1≤i → i<L →
      q (i-1)=9 → carry q i=0 → carry q (L-(i-1))=1 →
      carry s i=1 → carry s (L+1-i)=0 →
      carry t i=1 → carry t (L+1-i)=0 →
      ∃ j, i≤j ∧ j<L ∧ (q j=10 ∨ q j=11 ∨ q j=14) ∧
        q (j-1)=9 ∧ carry q j=0 ∧ carry q (L-(j-1))=1 ∧
        carry s j=1 ∧ carry s (L+1-j)=0 ∧
        carry t j=1 ∧ carry t (L+1-j)=0 ∧
        (∀ k, i≤k → k<j → q k=9) := by
    intro n
    induction n with
    | zero =>
      intro i hsize hi0 hi hprev hqLow hqBackPrev hsLow hsBack htLow htBack
      omega
    | succ n ih =>
      intro i hsize hi0 hi hprev hqLow hqBackPrev hsLow hsBack htLow htBack
      have hStep := growth_two_nongrowths_mirrored_nine_tail_step
        q L i hq hi0 hi hg hs0 ht0 hprev hqLow hqBackPrev
        hsLow hsBack htLow htBack (hsmall i hi)
      by_cases hNine : q i=9
      · obtain ⟨_hQBnext,hQLnext,_hSi,hSBnext,_hTi,hTBnext,_hRi,hSLnext,hTLnext⟩ :=
          hStep.2.2.2.1 hNine
        have hnext : i+1<L := by
          by_cases hlast : i+1=L
          · rw [hlast] at hQLnext
            omega
          · omega
        have hprevNext : q (i+1-1)=9 := by simpa using hNine
        have hbackPrevNext : carry q (L-(i+1-1))=1 := by simpa using hStep.1
        obtain ⟨j,hij,hj,hCases,hPrev,hLow,hBack,hSL,hSB,hTL,hTB,hBefore⟩ :=
          ih (i+1) (by omega) (by omega) hnext hprevNext hQLnext hbackPrevNext
            hSLnext hSBnext hTLnext hTBnext
        refine ⟨j,by omega,hj,hCases,hPrev,hLow,hBack,hSL,hSB,hTL,hTB,?_⟩
        intro k hki hkj
        by_cases hEq : k=i
        · simpa only [hEq] using hNine
        · exact hBefore k (by omega) hkj
      · have hExit : q i=10 ∨ q i=11 ∨ q i=14 := by
          have hCases := hStep.2.1
          omega
        refine ⟨i,(by omega),hi,hExit,hprev,hqLow,hqBackPrev,hsLow,hsBack,htLow,htBack,?_⟩
        intro k hki hkj
        omega
  exact hgo (L-i) i rfl hi0 hi hprev hqLow hqBackPrev hsLow hsBack htLow htBack

#print axioms growth_two_nongrowths_mirrored_nine_tail_step
#print axioms mirrored_nine_run_has_first_exit

end P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep
