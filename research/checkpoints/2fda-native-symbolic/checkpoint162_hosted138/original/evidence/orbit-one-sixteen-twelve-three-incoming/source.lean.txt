import Lean
import P196.Actual196FirstGrowingSixteenTwelveIncoming
import P196.GrowingZeroReverseNineTailObstruction

/-!
For the SAME actual I8=3 arm, the growing predecessor has J8=9,
lower J9=1 and reverse J9=0. The accepted complete-word source-nine
obstruction therefore forces I reverse9=1. The old incoming setup is
copied with explicit zero additional arithmetic credit, and all original
widths, maps and actual predecessor witnesses are retained.
-/
namespace Actual196FirstGrowingSixteenTwelveThreeIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory

open Actual196FirstGrowingSixteenTwelveIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "oneTwelveIncomingSaved%" n:ident : term => do
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingSixteenTwelveIncoming
    (`Actual196FirstGrowingSixteenTwelveIncoming ++ n.getId)))

private theorem three_with_thirteen_predecessor
    (a r s : Nat) (ha : a≤17) (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry a s=r)
    (hem : 3=SevenColumn.lowDigit a 1+SevenColumn.lowDigit 13 r) :
    a=9 ∧ r=0 ∧ s=0 := by
  have hrcases : r=0 ∨ r=1 := by omega
  rcases hrcases with rfl | rfl
  · have ha9 : a=9 := by
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega
    subst a
    have hs0 : s=0 := by
      have hscases : s=0 ∨ s=1 := by omega
      rcases hscases with hszero | hsone
      · exact hszero
      · subst s
        simp only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] at hreverse
        exact hreverse
    exact ⟨rfl,rfl,hs0⟩
  · simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega

theorem twelve_three_same_incoming_ports
    (r q j i : Nat → Nat) (R K L M c d x y z v w n : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=16) (hi7 : i 7=12) (hi8 : i 8=3)
    (hhead : HeadEighteenGrowingFrame R K c d r q x y z v w n) :
    j 8=9 ∧ DecimalDigits.carry j 9=1 ∧
    DecimalDigits.carry j (L-8)=0 ∧ DecimalDigits.carry j (L-9)=0 ∧
    DecimalDigits.carry i (M-9)=1 := by
  have hM10 := (oneSixteenZeroPrior% sixteen_seventh_width) i M hi hM hpI hi6
  have hK8 : 8≤K := by omega
  have hL9 : 9≤L := by omega
  have hRK := hhead.width_step
  have hR7 : 7≤R := by omega
  obtain ⟨a,b,c0,d0,e,hframe⟩ :=
    ten_two_four_four_nine_eight_growing_source q j K L hq (by omega)
      hKL hqmode hQJ hpJ
  have hq5 : q 5=2+9*d0 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hframe.source_prefix
  have hj0 : j 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hpJ
  have hj1 : j 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) hpJ
  have hj2 : j 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) hpJ
  have hj3 : j 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hpJ
  have hj4 : j 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hpJ
  have hj5 : j 5=8 := congrArg (fun xs : List Nat => xs.getD 5 0) hpJ
  have hjlo6 : DecimalDigits.carry j 6=0 := by
    simp only [DecimalDigits.carry,hj0,hj1,hj2,hj3,hj4,hj5,
      Nat.reduceAdd,Nat.reduceDiv]
  have heQ6 := (seventeenCommonAccepted% growing_emission)
    q K 6 hq (by omega) (by decide) hqmode
  change nextColumns q K 6=
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q 6)+
    SevenColumn.lowDigit (q 5) (DecimalDigits.carry q (K-6)) at heQ6
  rw [hQJ 6 (by omega),hframe.lower_six,hq5,hframe.reverse_six] at heQ6
  have hlow : SevenColumn.lowDigit (q 6) d0≤9 := by
    unfold SevenColumn.lowDigit
    have hm := Nat.mod_lt (q 6+d0) (show 0<10 by decide)
    omega
  have hlast : SevenColumn.lowDigit (2+9*d0) e≤3 := by
    have hd := hframe.d_bit
    have he := hframe.e_bit
    have hd01 : d0=0 ∨ d0=1 := by omega
    rcases hd01 with rfl | rfl <;> unfold SevenColumn.lowDigit <;> omega
  have hjbound : j 6≤12 := by omega
  have hjr6 := DecimalDigits.carry_bounded j L hj.2.2.1 (L-6) (Nat.sub_le L 6)
  have hjr7 := DecimalDigits.carry_bounded j L hj.2.2.1 (L-7) (Nat.sub_le L 7)
  have hjreverse6 := (seventeenCommonAccepted% reverse_frame)
    j L 6 hj (by omega)
  have hjreverse6' :
      SevenColumn.carry (j 6) (DecimalDigits.carry j (L-7))=
        DecimalDigits.carry j (L-6) := by
    simpa only [Nat.reduceAdd] using hjreverse6
  have heJ6 := (seventeenCommonAccepted% growing_emission)
    j L 6 hj (by omega) (by decide) hjmode
  change nextColumns j L 6=
    SevenColumn.lowDigit (j 6) (DecimalDigits.carry j 6)+
    SevenColumn.lowDigit (j 5) (DecimalDigits.carry j (L-6)) at heJ6
  rw [hJI 6 (by omega),hi6,hjlo6,hj5] at heJ6
  obtain ⟨hj6,_hjr6zero⟩ :=
    (oneSixteenZeroPrior% bounded_sixteen_source)
      (j 6) (DecimalDigits.carry j (L-6)) (DecimalDigits.carry j (L-7))
      hjbound (by omega) (by omega) heJ6 hjreverse6'
  have hqr7 : DecimalDigits.carry q (K-7)<2 := by
    have hb := DecimalDigits.carry_bounded q K hq.2.2.1 (K-7) (Nat.sub_le K 7)
    omega
  have hqreverse6 := (seventeenCommonAccepted% reverse_frame)
    q K 6 hq (by omega)
  have hqreverse6' : SevenColumn.carry (q 6) (DecimalDigits.carry q (K-7))=e := by
    simpa only [Nat.reduceAdd,hframe.reverse_six] using hqreverse6
  have hqbound := hq.2.2.1 6 (by omega)
  have hv : 2+6=SevenColumn.lowDigit (q 6) d0+
      SevenColumn.lowDigit (2+9*d0) e := by
    simpa only [hj6,Nat.reduceAdd] using heQ6
  have hqlast : SevenColumn.carry (2+9*d0) e=d0 := by
    simpa only [hq5] using hframe.last_reverse
  obtain ⟨hq6shape,_hqlo7⟩ := growing_source_balance 2 6 d0 (q 6) e
    (DecimalDigits.carry q (K-7)) (by decide) (by decide) hframe.d_bit
    (by omega) hframe.e_bit hqr7 hqlast hv hqreverse6'
  have hq6upper := (oneSixteenSeventeenAccepted% head_eighteen_sixth_upper) R K c d x y z v w n r q hR7 hhead
  have hezero : e=0 := by omega
  have hq6 : q 6=6 := by omega
  have hqlo7 : DecimalDigits.carry q 7=0 := by
    change (q 6+DecimalDigits.carry q 6)/10=0
    rw [hq6,hframe.lower_six]
    have hd := hframe.d_bit
    omega
  have hq1 : q 1=12 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hframe.source_prefix
  have hK9 : 9≤K := by
    by_cases hwide : 9≤K
    · exact hwide
    · have hKeq : K=8 := by omega
      have href := hq.2.2.2.1 1 (by omega)
      rw [hKeq] at href
      change q 1=q 6 at href
      omega
  have hR8 : 8≤R := by omega
  have hq7lower := (oneTwelveIncomingPrior% head_eighteen_six_following_lower)
    R K c d x y z v w n r q hR8 hhead hq6
  have hqr8 : DecimalDigits.carry q (K-8)<2 := by
    have hb := DecimalDigits.carry_bounded q K hq.2.2.1 (K-8) (Nat.sub_le K 8)
    omega
  have hqreverse7 := (seventeenCommonAccepted% reverse_frame) q K 7 hq (by omega)
  have hqreverse7' : SevenColumn.carry (q 7) (DecimalDigits.carry q (K-8))=
      DecimalDigits.carry q (K-7) := by
    simpa only [Nat.reduceAdd] using hqreverse7
  have hj7lower := (oneTwelveIncomingPrior% six_delayed_lower) (q 7) (DecimalDigits.carry q (K-7))
    (DecimalDigits.carry q (K-8)) hq7lower hqr7 hqr8 hqreverse7'
  have heQ7 := (seventeenCommonAccepted% growing_emission)
    q K 7 hq (by omega) (by decide) hqmode
  change nextColumns q K 7=
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q 7)+
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q (K-7)) at heQ7
  rw [hQJ 7 (by omega),hqlo7,hq6] at heQ7
  have hj7 : 7≤j 7 := by omega
  have hjr8 : DecimalDigits.carry j (L-8)<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-8) (Nat.sub_le L 8)
    omega
  have hjreverse7 := (seventeenCommonAccepted% reverse_frame) j L 7 hj (by omega)
  have hjreverse7' : SevenColumn.carry (j 7) (DecimalDigits.carry j (L-8))=
      DecimalDigits.carry j (L-7) := by
    simpa only [Nat.reduceAdd] using hjreverse7
  have hjlo7 : DecimalDigits.carry j 7=0 := by
    change (j 6+DecimalDigits.carry j 6)/10=0
    simp only [hj6,hjlo6,Nat.reduceAdd,Nat.reduceDiv]
  have heJ7 := (seventeenCommonAccepted% growing_emission)
    j L 7 hj (by omega) (by decide) hjmode
  change nextColumns j L 7=
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j 7)+
    SevenColumn.lowDigit (j 6) (DecimalDigits.carry j (L-7)) at heJ7
  rw [hJI 7 (by omega),hi7,hjlo7,hj6] at heJ7
  have hj7hi := hj.2.2.1 7 (by omega)
  have hj713 := (oneTwelveIncomingSaved% twelve_source_thirteen)
    (j 7) (DecimalDigits.carry j (L-7)) (DecimalDigits.carry j (L-8))
    hj7 (by omega) (by omega) hjr8 hjreverse7' heJ7
  have hq6reverse : SevenColumn.carry (6+9*0)
      (DecimalDigits.carry q (K-7))=0 := by
    simpa only [hq6,hezero,Nat.mul_zero,Nat.add_zero] using hqreverse6'
  have hQ7eq : 6+7=SevenColumn.lowDigit (q 7) 0+
      SevenColumn.lowDigit (6+9*0) (DecimalDigits.carry q (K-7)) := by
    simpa only [hj713,Nat.reduceAdd,Nat.mul_zero,Nat.add_zero] using heQ7
  have hq7hi := hq.2.2.1 7 (by omega)
  obtain ⟨hq7shape,hq7lower⟩ := growing_source_balance 6 7 0 (q 7)
    (DecimalDigits.carry q (K-7)) (DecimalDigits.carry q (K-8))
    (by decide) (by decide) (by decide) (by omega) hqr7 hqr8
    hq6reverse hQ7eq hqreverse7'
  have hqlo8 : DecimalDigits.carry q 8=DecimalDigits.carry q (K-7) := by
    change SevenColumn.carry (q 7) (DecimalDigits.carry q 7)=_
    rw [hqlo7]
    exact hq7lower
  have hQ7reverse : SevenColumn.carry (7+9*DecimalDigits.carry q (K-7))
      (DecimalDigits.carry q (K-8))=DecimalDigits.carry q (K-7) := by
    simpa only [hq7shape] using hqreverse7'
  have heQ8 := (seventeenCommonAccepted% growing_emission)
    q K 8 hq (by omega) (by decide) hqmode
  change nextColumns q K 8=
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q 8)+
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q (K-8)) at heQ8
  rw [hQJ 8 (by omega),hqlo8,hq7shape] at heQ8
  have hj8bound := growing_output_bounds 7 (DecimalDigits.carry q (K-7))
    (j 8) (q 8) (DecimalDigits.carry q (K-8))
    hqr7 hqr8 hQ7reverse heQ8
  have hjlo8 : DecimalDigits.carry j 8=1 := by
    change (j 7+DecimalDigits.carry j 7)/10=1
    simp only [hj713,hjlo7,Nat.reduceAdd,Nat.reduceDiv]
  have hjr9 : DecimalDigits.carry j (L-9)<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-9) (Nat.sub_le L 9)
    omega
  have hjreverse8 := (seventeenCommonAccepted% reverse_frame) j L 8 hj (by omega)
  have hjreverse8' : SevenColumn.carry (j 8) (DecimalDigits.carry j (L-9))=
      DecimalDigits.carry j (L-8) := by
    simpa only [Nat.reduceAdd] using hjreverse8
  have heJ8 := (seventeenCommonAccepted% growing_emission)
    j L 8 hj (by omega) (by decide) hjmode
  change nextColumns j L 8=
    SevenColumn.lowDigit (j 8) (DecimalDigits.carry j 8)+
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j (L-8)) at heJ8
  rw [hJI 8 (by omega),hjlo8,hj713] at heJ8
  have hthree : 3=SevenColumn.lowDigit (j 8) 1+
      SevenColumn.lowDigit 13 (DecimalDigits.carry j (L-8)) := by
    simpa only [hi8] using heJ8
  obtain ⟨hj8,hjr8zero,hjr9zero⟩ :=
    three_with_thirteen_predecessor (j 8) (DecimalDigits.carry j (L-8))
      (DecimalDigits.carry j (L-9)) hj8bound.2 hjr8 hjr9 hjreverse8' hthree
  have hjlo9 : DecimalDigits.carry j 9=1 := by
    change (j 8+DecimalDigits.carry j 8)/10=1
    simp only [hj8,hjlo8,Nat.reduceAdd,Nat.reduceDiv]
  have hir9 : DecimalDigits.carry i (M-9)=1 := by
    have hb := DecimalDigits.carry_bounded i M hi.2.2.1 (M-9) (Nat.sub_le M 9)
    by_cases hz : DecimalDigits.carry i (M-9)=0
    · exact False.elim (GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
        j i L M 9 hj hi hLM hJI hjmode (by decide) (by omega)
        (by simpa only [Nat.reduceSub] using hj8) hjlo9 hjr9zero hz)
    · omega
  exact ⟨hj8,hjlo9,hjr8zero,hjr9zero,hir9⟩

theorem actual_sixteen_twelve_three_reverse_nine_one
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=12)
    (h8 : columnSum i L 8=3) :
    DecimalDigits.carry (columnSum i L) (L-9)=1 := by
  have hunique :=
    actual_one_three_six_eight_thirteen_seventeen_unique_incoming
      t L i (by omega) hi hp
  obtain ⟨j,J,_f,hj,hJ,_hjage,hJL,_hjwidth,hJI,hJmode,_hf,hJp,_hports⟩ :=
    hunique.2
  obtain ⟨q,K,hq,hK,_hqage,hKJ,_hqwidth,hQJ,hQmode⟩ :=
    actual_ten_two_four_four_nine_eight_growing_predecessor
      (t-1) J j hJ hj hJp
  obtain ⟨a,b,c,d,e,hcommon⟩ :=
    ten_two_four_four_nine_eight_growing_source (columnSum q K) (columnSum j J)
      K J (canonical_admissible _ _ _ hq) hK hKJ hQmode hQJ hJp
  have hhead := actual_common_source_head_eighteen_history
    ((t-1)-1) K a b c d q hcommon.a_bit hcommon.b_bit hcommon.c_bit
      hcommon.d_bit hK hq hcommon.source_prefix
  obtain ⟨_ha,_hb,_hcd,r,R,x,y,z,v,w,n,_hr,_hR,_hrage,_hRK,
    _hrwidth,_hRQ,_hRmode,hrframe,_hguard⟩ := hhead
  have result := twelve_three_same_incoming_ports
    (columnSum r R) (columnSum q K) (columnSum j J) (columnSum i L)
    R K J L c d x y z v w n
    (canonical_admissible _ _ _ hq) (canonical_admissible _ _ _ hj)
    (canonical_admissible _ _ _ hi) hL hKJ hJL hQmode hJmode hQJ hJI
    hJp hp h6 h7 h8 hrframe
  exact result.2.2.2.2

end Actual196FirstGrowingSixteenTwelveThreeIncoming

#print axioms Actual196FirstGrowingSixteenTwelveThreeIncoming.twelve_three_same_incoming_ports
#print axioms Actual196FirstGrowingSixteenTwelveThreeIncoming.actual_sixteen_twelve_three_reverse_nine_one
