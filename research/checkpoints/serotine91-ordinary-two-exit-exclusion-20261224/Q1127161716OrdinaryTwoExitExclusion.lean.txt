import P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
import P196.Direct196Nongrowth.Q1127161716TwoTailExclusion

/-! Reusable SAME-row ordinary coefficient-two exclusion.
The next low cuts are derived from the retained ordinary point, with no new ports. -/
namespace P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem ordinary_exit_profile
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hi0 : 1 ≤ i) (hi : i < L) (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (hprev : q (i-1) = 9) (hqLow : carry q i = 1)
    (hqBack : carry q (L-i) = 0)
    (hsLow : carry (nextColumns q L) i = 0)
    (hzLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (hBound : q i ≤ 4) :
    let S := nextColumns q L
    let Z := nextColumns S (L+1)
    let beta := carry S (L+1-(i+1))
    carry q (i+1) = 0 ∧ carry S (i+1) = 1 ∧
    S i = q i+10 ∧ Z i = 2*q i+beta ∧
    carry Z (i+1) = (2*q i+beta+1)/10 ∧ beta ≤ 1 := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  let beta := carry S (L+1-(i+1))
  change carry S (L+1) = 0 at hs0
  change carry S i = 0 at hsLow
  change carry Z i = 1 at hzLow
  have hQL : carry q (i+1) = 0 := by
    change (q i+carry q i)/10 = 0
    rw [hqLow]
    omega
  have wQ : nextWidth q L = L+1 := by simp [nextWidth,hg]
  have hSAdm : Admissible (L+1) S := by
    simpa only [wQ] using NormalizationBridge.admissible_next q L hq
  have hBeta : beta ≤ 1 :=
    carry_bounded S (L+1) hSAdm.2.2.1 (L+1-(i+1)) (Nat.sub_le _ _)
  have hMirror : L-1-(i-1) = L-i := by omega
  have hPrevHigh : q (L-i) = 9 := by
    have h := hq.2.2.2.1 (i-1) (by omega)
    rw [hMirror,hprev] at h
    exact h.symm
  have hHigh : L-i < L := by omega
  have hExt : extended q L (L-i) = 9 := by
    simp [extended,hHigh,output,hPrevHigh,hqBack]
  have hMod : (q i+1)%10 = q i+1 := Nat.mod_eq_of_lt (by omega)
  have hS : S i = q i+10 := by
    have h := folded_emission_overflow q L i hi hg
    change S i = (q i+carry q i)%10+extended q L (L-i) at h
    rw [hqLow,hMod,hExt] at h
    omega
  have hSL : carry S (i+1) = 1 := by
    change (S i+carry S i)/10 = 1
    rw [hS,hsLow]
    omega
  have hIndex : (L+1)-1-i = L+1-(i+1) := by omega
  have hZ : Z i = 2*q i+beta := by
    have h := folded_emission_no_overflow S (L+1) i (by omega)
      hSAdm.2.2.2.1 hs0
    rw [hIndex] at h
    change Z i = (S i+carry S i)%10+(S i+beta)%10 at h
    rw [hS,hsLow] at h
    omega
  have hZL : carry Z (i+1) = (2*q i+beta+1)/10 := by
    change (Z i+carry Z i)/10 = (2*q i+beta+1)/10
    rw [hZ,hzLow]
  exact ⟨hQL,hSL,hS,hZ,hZL,hBeta⟩

theorem ordinary_two_exit_impossible
    (q : Nat → Nat) (L j : Nat)
    (hq : Admissible L q) (hj0 : 1≤j) (hnext : j+1<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) (j+1)≤9)
    (hports : OrdinaryNinePorts q L j)
    (hpoint : OrdinaryNineStepProfile q L j)
    (htwo : q j=2) : False := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  change carry S (L+1)=0 at hs0
  change carry Z (L+1)=0 at hz0
  change nextColumns Z (L+1) (j+1)≤9 at hsmall
  obtain ⟨hprev,hQL,_hQBprev,hQB,hSL,_hSB,hZL,_hZB⟩ := hports
  change carry S j=0 at hSL
  change carry Z j=1 at hZL
  have hNextBacks := hpoint.2.1 htwo
  change carry S (L+1-(j+1))=0 ∧ carry Z (L+1-(j+1))=0 at hNextBacks
  have hOld := ordinary_exit_profile q L j hq hj0 (by omega) hg hs0
    hprev hQL hQB hSL hZL (by omega)
  obtain ⟨hQLNext,hSLNext,_hSAt,_hZAt,hZLFormula,_hBeta⟩ := hOld
  change carry S (j+1)=1 at hSLNext
  have hZLNext : carry Z (j+1)=0 := by
    change carry Z (j+1)=(2*q j+carry S (L+1-(j+1))+1)/10 at hZLFormula
    rw [htwo,hNextBacks.1] at hZLFormula
    exact hZLFormula
  have hIndex : (j+1)-1=j := by omega
  have hPrevious : q ((j+1)-1)=2 := by simpa only [hIndex] using htwo
  have hPreviousBack : carry q (L-((j+1)-1))=0 := by
    simpa only [hIndex] using hQB
  exact Q1127161716TwoTailExclusion.growth_two_nongrowths_two_tail_impossible
    q L (j+1) hq (by omega) hnext hg hs0 hz0 hPrevious hQLNext hPreviousBack
    hSLNext hNextBacks.1 hZLNext hNextBacks.2 hsmall

#print axioms P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion.ordinary_two_exit_impossible

end P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion
