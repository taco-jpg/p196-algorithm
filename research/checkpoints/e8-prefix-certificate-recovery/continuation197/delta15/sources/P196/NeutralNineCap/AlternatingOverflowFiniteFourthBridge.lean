import P196.NeutralNineCap.AlternatingOverflowPrefixChanges
import Lean.PrivateName

/-! A finite local form of the accepted fourth-coordinate event.
Every port is a carry of the same source or its actual flat successor.
The existing four-case kernel lemma is reused under its canonical name. -/
namespace NeutralNineCap.AlternatingOverflowFiniteFourthBridge
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open NeutralNineCap.AlternatingOverflowJointStep
open NeutralNineCap.AlternatingOverflowFourthCoefficient
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "originalNineFourthZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.AlternatingOverflowPrefixChanges
    `NeutralNineCap.AlternatingOverflowPrefixChanges.repeat_nine_forces_zero))

/-- On an actual flat/growing pair with prefix[8,12,9,9], if the next
joint pair is[13,5], its next fourth coefficient must be zero. This is
a finite statement and assumes no continuation of the clock. -/
theorem actual_phase_twelve_repeat_nine_next_zero
    (W : Nat) (q : Nat→Nat) (hAd : Admissible W q) (hW : 4≤W)
    (h0 : q 0=8) (h1 : q 1=12) (h2 : q 2=9) (h3 : q 3=9)
    (hback : carry q (W-1)=1) (hflat : carry q W=0)
    (hgrow : carry (nextColumns q W) W=1)
    (hnext : (nextColumns (nextColumns q W) W 1,
      nextColumns (nextColumns q W) W 2)=(13,5)) :
    nextColumns (nextColumns q W) W 3=0 := by
  let Q:=nextColumns q W
  let u:=carry q (W-4)
  let v:=carry Q (W-4)
  let Y:=2*9+(9+1)/10+u-
    10*((9+(9+1)/10)/10+(9+u)/10)
  have hw : nextWidth q W=W := by simp only [nextWidth,hflat,ite_true]
  have hQ : Admissible W Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q W hAd
  have hu : u≤1 := carry_bounded q W hAd.2.2.1 (W-4) (by omega)
  have hv : v≤1 := carry_bounded Q W hQ.2.2.1 (W-4) (by omega)
  have hc1 : carry q 1=0 := by change (q 0+0)/10=0;rw [h0]
  have hc2 : carry q 2=1 := by change (q 1+carry q 1)/10=1;rw [hc1,h1]
  have hc3 : carry q 3=1 := by change (q 2+carry q 2)/10=1;rw [hc2,h2]
  have hc4 : carry q 4=1 := by change (q 3+carry q 3)/10=1;rw [hc3,h3]
  have hs : W-1-3=W-4 := by omega
  have hd : carry q (W-3)=(9+u)/10 := by
    simpa only [hs,h3] using
      (folded_carry_transition q W 3 (by omega) hAd.2.2.2.1).2
  have hY : Q 3=Y := by
    have he:=next_column_no_overflow q W 3 (by omega) hAd.2.2.2.1 hflat
    change Q 3+10*(carry q 4+carry q (W-3))=
      2*q 3+carry q 3+carry q (W-1-3) at he
    rw [hc3,hc4,h3,hs,hd] at he
    change Q 3=2*9+(9+1)/10+u-
      10*((9+(9+1)/10)/10+(9+u)/10)
    omega
  have he : carry Q (W-3)=(Y+v)/10 := by
    simpa only [hs,hY] using
      (folded_carry_transition Q W 3 (by omega) hQ.2.2.2.1).2
  have hj:=actual_pair_joint_step W q hAd h0 (by omega) hback hflat hgrow
  change (nextColumns Q W 1,nextColumns Q W 2)=
    jointStep (q 1) (q 2) (carry q (W-3)) (carry Q (W-3)) at hj
  rw [h1,h2,hd,he] at hj
  have hcompat : jointStep 12 9 ((9+u)/10) ((Y+v)/10)=(13,5) :=
    hj.symm.trans hnext
  have hz:=originalNineFourthZero ⟨u,by omega⟩ ⟨v,by omega⟩ hcompat
  have hf:=actual_pair_fourth_step W q hAd hW h0 (by omega) hback hflat hgrow
  rw [h1,h2,h3] at hf
  exact hf.trans hz

#print axioms actual_phase_twelve_repeat_nine_next_zero
end NeutralNineCap.AlternatingOverflowFiniteFourthBridge
