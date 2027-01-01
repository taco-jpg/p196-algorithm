import Lean
import P196.Actual196FirstGrowingOneSixteenTwelveEightTwelveActual

/-!
The SAME I8=8 incoming history bounds I9 by12.
Together with the preserved actual I9=12 exclusion and reverse-nine one,
the original branch has only I9=9,10,11. All old tuples and original S remain.
The first-eight incoming setup is reused from the sealed EightTwelve
coupling with zero new arithmetic credit. No proof is executed here.
-/
namespace Actual196FirstGrowingOneSixteenTwelveEightNinthUpper

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar
open Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling
open Actual196FirstGrowingOneSixteenTwelveEightTwelveActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem bounded_thirteen_delayed_output
    (a r s o : Nat) (ha : a≤16) (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry a s=r)
    (hem : o=SevenColumn.lowDigit a 1+SevenColumn.lowDigit 13 r) :
    o≤12 := by
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hr01 with rfl | rfl
  · have hrem : SevenColumn.lowDigit a 1<10 :=
      Nat.mod_lt _ (by decide)
    have hlast : SevenColumn.lowDigit 13 0=3 := by decide +kernel
    omega
  · have ha9 : 9≤a := by
      unfold SevenColumn.carry at hreverse
      omega
    have hrem : (a+1)%10=a-9 := by omega
    have he : o=(a-9)+4 := by
      simpa only [SevenColumn.lowDigit,hrem,Nat.reduceAdd,Nat.reduceMod]
        using hem
    omega

theorem twelve_eight_same_incoming_ninth_upper
    (r q j i : Nat → Nat) (R K L M c d x y z v w n : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=16) (hi7 : i 7=12) (hi8 : i 8=8)
    (hhead : HeadEighteenGrowingFrame R K c d r q x y z v w n) :
    i 9≤12 := by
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
  have hj713 := (eightTwelveIncomingPrior% twelve_source_thirteen)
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
  have hJ8eq : 8=SevenColumn.lowDigit (j 8) 1+
      SevenColumn.lowDigit 13 (DecimalDigits.carry j (L-8)) := by
    simpa only [hi8] using heJ8
  obtain ⟨hj8,_hjr8one⟩ := eight_after_thirteen_source
    (j 8) (DecimalDigits.carry j (L-8)) (DecimalDigits.carry j (L-9))
    (by omega) hj8bound.2 hjr8 hjr9 hjreverse8' hJ8eq
  have hjlo9 : DecimalDigits.carry j 9=1 := by
    change (j 8+DecimalDigits.carry j 8)/10=1
    simp only [hj8,hjlo8,Nat.reduceAdd,Nat.reduceDiv]
  have hqr9 : DecimalDigits.carry q (K-9)<2 := by
    have hb := DecimalDigits.carry_bounded q K hq.2.2.1 (K-9) (Nat.sub_le K 9)
    omega
  have hqreverse8 := (seventeenCommonAccepted% reverse_frame) q K 8 hq (by omega)
  have hqreverse8' :
      SevenColumn.carry (q 8) (DecimalDigits.carry q (K-9))=
        DecimalDigits.carry q (K-8) := by
    simpa only [Nat.reduceAdd] using hqreverse8
  have hQ8eq : 7+6=SevenColumn.lowDigit (q 8) (DecimalDigits.carry q (K-7))+
      SevenColumn.lowDigit (7+9*DecimalDigits.carry q (K-7))
        (DecimalDigits.carry q (K-8)) := by
    simpa only [hj8,Nat.reduceAdd] using heQ8
  have hq8bound := hq.2.2.1 8 (by omega)
  obtain ⟨hq8shape,hq8lower⟩ :=
    growing_source_balance 7 6 (DecimalDigits.carry q (K-7)) (q 8)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (by decide) (by decide) hqr7 (by omega) hqr8 hqr9
      hQ7reverse hQ8eq hqreverse8'
  have hqlo9 : DecimalDigits.carry q 9=DecimalDigits.carry q (K-8) := by
    change SevenColumn.carry (q 8) (DecimalDigits.carry q 8)=_
    rw [hqlo8]
    exact hq8lower
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hframe.source_prefix
  have hK10 : 10≤K := by
    by_cases hwide : 10≤K
    · exact hwide
    · have hKeq : K=9 := by omega
      have href := hq.2.2.2.1 0 (by omega)
      rw [hKeq] at href
      change q 0=q 8 at href
      omega
  have hQ8reverse :
      SevenColumn.carry (6+9*DecimalDigits.carry q (K-8))
        (DecimalDigits.carry q (K-9))=DecimalDigits.carry q (K-8) := by
    simpa only [hq8shape] using hqreverse8'
  have heQ9 := (seventeenCommonAccepted% growing_emission)
    q K 9 hq (by omega) (by decide) hqmode
  change nextColumns q K 9=
    SevenColumn.lowDigit (q 9) (DecimalDigits.carry q 9)+
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q (K-9)) at heQ9
  rw [hQJ 9 (by omega),hqlo9,hq8shape] at heQ9
  have hj9bounds := growing_output_bounds 6 (DecimalDigits.carry q (K-8))
    (j 9) (q 9) (DecimalDigits.carry q (K-9))
    hqr8 hqr9 hQ8reverse heQ9
  have hjr10 : DecimalDigits.carry j (L-10)<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-10) (Nat.sub_le L 10)
    omega
  have hjreverse9 := (seventeenCommonAccepted% reverse_frame) j L 9 hj (by omega)
  have hjreverse9' :
      SevenColumn.carry (j 9) (DecimalDigits.carry j (L-10))=
        DecimalDigits.carry j (L-9) := by
    simpa only [Nat.reduceAdd] using hjreverse9
  have heJ9 := (seventeenCommonAccepted% growing_emission)
    j L 9 hj (by omega) (by decide) hjmode
  change nextColumns j L 9=
    SevenColumn.lowDigit (j 9) (DecimalDigits.carry j 9)+
    SevenColumn.lowDigit (j 8) (DecimalDigits.carry j (L-9)) at heJ9
  rw [hJI 9 (by omega),hjlo9,hj8] at heJ9
  exact bounded_thirteen_delayed_output
    (j 9) (DecimalDigits.carry j (L-9)) (DecimalDigits.carry j (L-10))
    (i 9) hj9bounds.2 hjr9 hjr10 hjreverse9' heJ9

theorem actual_sixteen_twelve_eight_ninth_upper
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=12)
    (h8 : columnSum i L 8=8) :
    columnSum i L 9≤12 := by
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
  exact twelve_eight_same_incoming_ninth_upper
    (columnSum r R) (columnSum q K) (columnSum j J) (columnSum i L)
    R K J L c d x y z v w n
    (canonical_admissible _ _ _ hq) (canonical_admissible _ _ _ hj)
    (canonical_admissible _ _ _ hi) hL hKJ hJL hQmode hJmode hQJ hJI
    hJp hp h6 h7 h8 hrframe

def FirstGrowingOneSixteenTwelveEightSmallNinthHistory
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat) : Prop :=
  FirstGrowingOneSixteenTwelveEightTwelveExcludedHistory t L N M V K W v e a p c s ∧
  ∃ f g h i,
    SameNongrowingSixStep t L e f
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v] ∧
    SameNongrowingSixStep (t-1) L f g
      [9,6,12,11,14,7+v] [4,13,5,15,16,13] ∧
    SameNongrowingSixStep (t-2) L g h
      [4,13,5,15,16,13] [2,6,12,17,7,16] ∧
    SameNongrowingSixStep (t-3) L h i
      [2,6,12,17,7,16] [1,3,6,8,13,17] ∧
    FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    (columnSum i L 6=16 → columnSum i L 7≠14) ∧
    (columnSum i L 6=16 → columnSum i L 7≠11) ∧
    (columnSum i L 6=16 → columnSum i L 7=12 →
      DecimalDigits.carry (columnSum i L) (L-8)=0 ∧
      ((columnSum i L 8=3 ∧ DecimalDigits.carry (columnSum h L) (L-8)=0 ∧
          columnSum f L 7=4 ∧ columnSum e L 7=9) ∨
       (columnSum i L 8=8 ∧ DecimalDigits.carry (columnSum h L) (L-8)=1 ∧
          columnSum f L 7=6 ∧ columnSum e L 7=13)))
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=8 →
      columnSum h L 8=18 ∧ columnSum g L 8=16 ∧ columnSum f L 8=13 ∧
      columnSum e L 8=7 ∧ columnSum a N 8=11 ∧ columnSum p M 8=6 ∧
      columnSum c V 8=9 ∧
      DecimalDigits.carry (columnSum i L) (L-9)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-9)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-9)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-9)=1 ∧
      DecimalDigits.carry (columnSum c V) (V-9)=1 ∧
      columnSum s W 5=7 ∧ columnSum s W 6=4 ∧ columnSum s W 7=1 ∧
      columnSum s W 8≤1)
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=8 →
      columnSum i L 9≠12)
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=8 →
      9≤columnSum i L 9 ∧ columnSum i L 9≤11)

theorem refine_first_growing_one_sixteen_twelve_eight_small_ninth
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveEightTwelveExcludedHistory t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveEightSmallNinthHistory t L N M V K W v e a p c s := by
  obtain ⟨f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,htwelve,
    height,hnottwelve⟩ := old.2
  have hnew : columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=8 →
      9≤columnSum i L 9 ∧ columnSum i L 9≤11 := by
    intro hi6 hi7 hi8
    have hupper := actual_sixteen_twelve_eight_ninth_upper
      ((t-3)-1) L i hrestriction.1.width hHI.1 hHI.2.2.2.2.2 hi6 hi7 hi8
    have hne := hnottwelve hi6 hi7 hi8
    obtain ⟨_hH8,_hG8,_hF8,_hE8,_hA8,_hP8,_hC8,hIr9,
      _hHr9,_hGr9,_hFr9,_hCr9,_hS5,_hS6,_hS7,_hS8⟩ := height hi6 hi7 hi8
    have hL10 := (oneSixteenZeroPrior% sixteen_seventh_width)
      (columnSum i L) L hrestriction.1.admissible_I hrestriction.1.width
      hHI.2.2.2.2.2 hi6
    have hir10 := DecimalDigits.carry_bounded (columnSum i L) L
      hrestriction.1.admissible_I.2.2.1 (L-10) (Nat.sub_le L 10)
    have hreverse := (seventeenCommonAccepted% reverse_frame)
      (columnSum i L) L 9 hrestriction.1.admissible_I (by omega)
    simp only [Nat.reduceAdd] at hreverse
    rw [hIr9] at hreverse
    have hlower : 9≤columnSum i L 9 := by
      unfold SevenColumn.carry at hreverse
      omega
    exact ⟨hlower,by omega⟩
  exact ⟨old,f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,htwelve,
    height,hnottwelve,hnew⟩

end Actual196FirstGrowingOneSixteenTwelveEightNinthUpper

#print axioms Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.twelve_eight_same_incoming_ninth_upper
#print axioms Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.actual_sixteen_twelve_eight_ninth_upper
#print axioms Actual196FirstGrowingOneSixteenTwelveEightNinthUpper.refine_first_growing_one_sixteen_twelve_eight_small_ninth
