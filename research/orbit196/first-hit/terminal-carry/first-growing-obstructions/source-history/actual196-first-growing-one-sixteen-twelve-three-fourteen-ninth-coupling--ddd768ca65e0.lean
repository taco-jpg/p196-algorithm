import Lean
import P196.Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar
import P196.Actual196FirstGrowingOneSixteenTwelveThreeNinthCoupling

/-!
Paired SAME-word bounds for the I8=3,I9=14 actual branch.
The incoming Q-to-J-to-I history gives I10>=5; the outgoing original
history gives I10<=4. Required widths are derived by reflection.
The complete prior incoming setup is copied verbatim with zero new
arithmetic credit. All original words, modes and maps remain explicit.
-/
namespace Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenTwelveScalar
open Actual196FirstGrowingOneSixteenTwelveCoupling
open Actual196FirstGrowingSixteenTwelveThreeIncoming
open Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar
open Actual196FirstGrowingOneSixteenTwelveThreeNinthCoupling
open Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem twelve_three_fourteen_same_incoming_tenth_lower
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
    (hhead : HeadEighteenGrowingFrame R K c d r q x y z v w n)
    (hi9 : i 9=14) :
    5≤i 10 := by
  obtain ⟨hj8,hjlo9,_hjr8,hjr9,_hir9⟩ :=
    twelve_three_same_incoming_ports r q j i R K L M c d x y z v w n
      hq hj hi hM hKL hLM hqmode hjmode hQJ hJI hpJ hpI hi6 hi7 hi8 hhead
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
  have hqr9 : DecimalDigits.carry q (K-9)<2 := by
    have hb := DecimalDigits.carry_bounded q K hq.2.2.1 (K-9) (Nat.sub_le K 9)
    omega
  have hqreverse8 := (seventeenCommonAccepted% reverse_frame) q K 8 hq (by omega)
  have hqreverse8' :
      SevenColumn.carry (q 8) (DecimalDigits.carry q (K-9))=
        DecimalDigits.carry q (K-8) := by
    simpa only [Nat.reduceAdd] using hqreverse8
  have hQ8eq : 7+2=SevenColumn.lowDigit (q 8) (DecimalDigits.carry q (K-7))+
      SevenColumn.lowDigit (7+9*DecimalDigits.carry q (K-7))
        (DecimalDigits.carry q (K-8)) := by
    simpa only [hj8,Nat.reduceAdd] using heQ8
  have hq8bound := hq.2.2.1 8 (by omega)
  obtain ⟨hq8shape,hq8lower⟩ :=
    growing_source_balance 7 2 (DecimalDigits.carry q (K-7)) (q 8)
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
      SevenColumn.carry (2+9*DecimalDigits.carry q (K-8))
        (DecimalDigits.carry q (K-9))=DecimalDigits.carry q (K-8) := by
    simpa only [hq8shape] using hqreverse8'
  have heQ9 := (seventeenCommonAccepted% growing_emission)
    q K 9 hq (by omega) (by decide) hqmode
  change nextColumns q K 9=
    SevenColumn.lowDigit (q 9) (DecimalDigits.carry q 9)+
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q (K-9)) at heQ9
  rw [hQJ 9 (by omega),hqlo9,hq8shape] at heQ9
  have hjreverse9 := (seventeenCommonAccepted% reverse_frame) j L 9 hj (by omega)
  have hjreverse9' :
      SevenColumn.carry (j 9) (DecimalDigits.carry j (L-10))=0 := by
    simpa only [Nat.reduceAdd,hjr9] using hjreverse9
  have heJ9 := (seventeenCommonAccepted% growing_emission)
    j L 9 hj (by omega) (by decide) hjmode
  change nextColumns j L 9=
    SevenColumn.lowDigit (j 9) (DecimalDigits.carry j 9)+
    SevenColumn.lowDigit (j 8) (DecimalDigits.carry j (L-9)) at heJ9
  rw [hJI 9 (by omega),hjlo9,hj8,hjr9] at heJ9
  have hJI9 : i 9=SevenColumn.lowDigit (j 9) 1+9 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] using heJ9
  have hj9bound : j 9≤9 := by
    unfold SevenColumn.carry at hjreverse9'
    omega
  have hj9 : j 9=4 := by
    rw [hi9] at hJI9
    unfold SevenColumn.lowDigit at hJI9
    omega
  have hqr10 : DecimalDigits.carry q (K-10)<2 := by
    have hb := DecimalDigits.carry_bounded q K hq.2.2.1 (K-10) (Nat.sub_le K 10)
    omega
  have hqreverse9 := (seventeenCommonAccepted% reverse_frame) q K 9 hq (by omega)
  have hqreverse9' :
      SevenColumn.carry (q 9) (DecimalDigits.carry q (K-10))=
        DecimalDigits.carry q (K-9) := by
    simpa only [Nat.reduceAdd] using hqreverse9
  have hQ9eq : 2+2=
      SevenColumn.lowDigit (q 9) (DecimalDigits.carry q (K-8))+
      SevenColumn.lowDigit (2+9*DecimalDigits.carry q (K-8))
        (DecimalDigits.carry q (K-9)) := by
    simpa only [hj9,Nat.reduceAdd] using heQ9
  have hq9bound := hq.2.2.1 9 (by omega)
  obtain ⟨hq9shape,hq9lower⟩ :=
    growing_source_balance 2 2 (DecimalDigits.carry q (K-8)) (q 9)
      (DecimalDigits.carry q (K-9)) (DecimalDigits.carry q (K-10))
      (by decide) (by decide) hqr8 (by omega) hqr9 hqr10
      hQ8reverse hQ9eq hqreverse9'
  have hqlo10 : DecimalDigits.carry q 10=DecimalDigits.carry q (K-9) := by
    change SevenColumn.carry (q 9) (DecimalDigits.carry q 9)=_
    rw [hqlo9]
    exact hq9lower
  have hK11 : 11≤K := by
    by_cases hwide : 11≤K
    · exact hwide
    · have hKeq : K=10 := by omega
      have href := hq.2.2.2.1 0 (by omega)
      rw [hKeq] at href
      change q 0=q 9 at href
      omega
  have hjlo10 : DecimalDigits.carry j 10=0 := by
    change (j 9+DecimalDigits.carry j 9)/10=0
    simp only [hj9,hjlo9,Nat.reduceAdd,Nat.reduceDiv]
  have heQ10 := (seventeenCommonAccepted% growing_emission)
    q K 10 hq (by omega) (by decide) hqmode
  change nextColumns q K 10=
    SevenColumn.lowDigit (q 10) (DecimalDigits.carry q 10)+
    SevenColumn.lowDigit (q 9) (DecimalDigits.carry q (K-10)) at heQ10
  rw [hQJ 10 (by omega),hqlo10,hq9shape] at heQ10
  have hjr10 : DecimalDigits.carry j (L-10)<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-10) (Nat.sub_le L 10)
    omega
  have hjreverse10 := (seventeenCommonAccepted% reverse_frame) j L 10 hj (by omega)
  have hjreverse10' :
      SevenColumn.carry (j 10) (DecimalDigits.carry j (L-11))=
        DecimalDigits.carry j (L-10) := by
    simpa only [Nat.reduceAdd] using hjreverse10
  have heJ10 := (seventeenCommonAccepted% growing_emission)
    j L 10 hj (by omega) (by decide) hjmode
  change nextColumns j L 10=
    SevenColumn.lowDigit (j 10) (DecimalDigits.carry j 10)+
    SevenColumn.lowDigit (j 9) (DecimalDigits.carry j (L-10)) at heJ10
  rw [hJI 10 (by omega),hjlo10,hj9] at heJ10
  exact two_then_four_growing_lower
    (DecimalDigits.carry q (K-9)) (q 10) (DecimalDigits.carry q (K-10))
    (j 10) (DecimalDigits.carry j (L-10)) (DecimalDigits.carry j (L-11))
    (i 10) hqr9 hqr10 hjr10 heQ10 hjreverse10' heJ10

theorem twelve_three_fourteen_same_tenth_bound
    (L N M V W : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (original : OneOriginalSuccessorFrame V W C B D R S)
    (hL : 10≤L) (hpI : wordPrefix I 6=[1,3,6,8,13,17])
    (hi6 : I 6=16) (hi7 : I 7=12) (hi8 : I 8=3) (hi9 : I 9=14) :
    FirstGrowingEighthFrame L N M V 1 I H G F E A P C ∧
    OneOriginalSuccessorFrame V W C B D R S ∧ 11≤L ∧
    DecimalDigits.carry I (L-10)=0 ∧ DecimalDigits.carry H (L-10)=0 ∧
    DecimalDigits.carry G (L-9)=1 ∧ DecimalDigits.carry F (L-9)=1 ∧
    H 9=8 ∧ G 9=16 ∧
    F 9=13+DecimalDigits.carry G (L-10) ∧
    E 9=7+2*DecimalDigits.carry G (L-10)+DecimalDigits.carry F (L-10) ∧
    2*DecimalDigits.carry G (L-10)+DecimalDigits.carry F (L-10)+
      DecimalDigits.carry E (L-10)≤2 ∧ I 10≤4 := by
  have hwide : 11≤L := by
    by_cases hwide : 11≤L
    · exact hwide
    · have hLeq : L=10 := by omega
      have hi0 : I 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hpI
      have href := input.admissible_I.2.2.2.1 0 (by omega)
      rw [hLeq] at href
      change I 0=I 9 at href
      omega
  have bitI10 := (oneTwelveCouplingPrior% back_bit) I L 10 input.admissible_I
  have revI9 := (positiveBoundaryAccepted% reverse_frame) I L 9
    input.admissible_I (by omega)
  simp only [Nat.reduceAdd] at revI9
  have hIr9 : DecimalDigits.carry I (L-9)=1 := by
    rw [hi9] at revI9
    unfold SevenColumn.carry at revI9
    omega
  obtain ⟨_input,_original,hH8,hHr9,hG8,hF8,hE8,_hI9lo,_hI9hi⟩ :=
    twelve_three_same_outgoing_ninth_bounds L N M V W I H G F E A P C B D R S
      input original hL hi6 hi7 hi8 hIr9
  obtain ⟨hcases,_hir8,hnext⟩ :=
    one_sixteen_twelve_full_successor_cases L N M V W I H G F E A P C B D R S
      input original (by omega) hi6 hi7 (by omega)
  have hf7 : F 7=4 := by
    rcases hnext with hthree | height
    · exact hthree.2.2.1
    · have hbad := height.1
      omega
  have hEr8 : DecimalDigits.carry E (L-8)=0 := by
    unfold TwelveSeventhCases at hcases
    rcases hcases with hfirst | hsecond | hthird
    · rcases hfirst with
        ⟨_hH,_hG,_hF,_hE,_hA,_hP,_hC,_hIr,_hHr,_hGr,_hFr,hEr,_htail⟩
      exact hEr
    · have hbad := hsecond.2.2.1
      omega
    · have hbad := hthird.2.2.1
      omega
  have loI9 : DecimalDigits.carry I 9=0 := by
    change (I 8+DecimalDigits.carry I 8)/10=0
    rw [hi8]
    have hb := DecimalDigits.carry_bounded I L input.admissible_I.2.2.1 8 (by omega)
    omega
  have loH9 : DecimalDigits.carry H 9=0 := by
    change (H 8+DecimalDigits.carry H 8)/10=0
    rw [hH8]
    have hb := DecimalDigits.carry_bounded H L input.admissible_H.2.2.1 8 (by omega)
    omega
  have loG9 : DecimalDigits.carry G 9=1 := by
    change (G 8+DecimalDigits.carry G 8)/10=1
    rw [hG8]
    have hb := DecimalDigits.carry_bounded G L input.admissible_G.2.2.1 8 (by omega)
    omega
  have loF9 : DecimalDigits.carry F 9=1 := by
    change (F 8+DecimalDigits.carry F 8)/10=1
    rw [hF8]
    have hb := DecimalDigits.carry_bounded F L input.admissible_F.2.2.1 8 (by omega)
    have hgr := (oneTwelveCouplingPrior% back_bit) G L 9 input.admissible_G
    omega
  have bitH10 := (oneTwelveCouplingPrior% back_bit) H L 10 input.admissible_H
  have bitG10 := (oneTwelveCouplingPrior% back_bit) G L 10 input.admissible_G
  have bitF10 := (oneTwelveCouplingPrior% back_bit) F L 10 input.admissible_F
  have revH9 := (positiveBoundaryAccepted% reverse_frame) H L 9
    input.admissible_H (by omega)
  simp only [Nat.reduceAdd] at revH9
  have revG9 := (positiveBoundaryAccepted% reverse_frame) G L 9
    input.admissible_G (by omega)
  simp only [Nat.reduceAdd] at revG9
  have revF9 := (positiveBoundaryAccepted% reverse_frame) F L 9
    input.admissible_F (by omega)
  simp only [Nat.reduceAdd] at revF9
  have revE9 := (positiveBoundaryAccepted% reverse_frame) E L 9
    input.admissible_E (by omega)
  simp only [Nat.reduceAdd] at revE9
  rw [hHr9] at revH9
  have revE8 := (positiveBoundaryAccepted% reverse_frame) E L 8
    input.admissible_E (by omega)
  simp only [Nat.reduceAdd] at revE8
  rw [hEr8] at revE8
  have hEprevious :
      SevenColumn.carry
        (6+2*DecimalDigits.carry G (L-9)+DecimalDigits.carry F (L-9))
        (SevenColumn.carry (E 9) (DecimalDigits.carry E (L-10)))=0 := by
    rw [hE8,←revE9] at revE8
    exact revE8
  have mapIH9 := (oneTwelveCouplingPrior% nongrowing_cell) L 9 I H
    input.admissible_I (by omega) input.mode_I input.map_IH
  simp only [Nat.reduceAdd] at mapIH9
  rw [loI9,hi9] at mapIH9
  have mapHG9 := (oneTwelveCouplingPrior% nongrowing_cell) L 9 H G
    input.admissible_H (by omega) input.mode_H input.map_HG
  simp only [Nat.reduceAdd] at mapHG9
  rw [loH9] at mapHG9
  have mapGF9 := (oneTwelveCouplingPrior% nongrowing_cell) L 9 G F
    input.admissible_G (by omega) input.mode_G input.map_GF
  simp only [Nat.reduceAdd] at mapGF9
  rw [loG9] at mapGF9
  have mapFE9 := (oneTwelveCouplingPrior% nongrowing_cell) L 9 F E
    input.admissible_F (by omega) input.mode_F input.map_FE
  simp only [Nat.reduceAdd] at mapFE9
  rw [loF9] at mapFE9
  obtain ⟨hbi0,hbh0,hp1,hq1,hH9,hG9,hF9,hE9,hports⟩ :=
    fourteen_ninth_ports (H 9) (G 9) (F 9) (E 9)
      (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
      (DecimalDigits.carry I (L-10)) (DecimalDigits.carry H (L-10))
      (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
      (DecimalDigits.carry E (L-10))
      bitI10 bitH10 bitG10 bitF10 revH9 revG9 revF9 hEprevious
      mapIH9 mapHG9 mapGF9 mapFE9
  have loI10 : DecimalDigits.carry I 10=1 := by
    change (I 9+DecimalDigits.carry I 9)/10=1
    simp only [hi9,loI9,Nat.reduceAdd,Nat.reduceDiv]
  have loH10 : DecimalDigits.carry H 10=0 := by
    change (H 9+DecimalDigits.carry H 9)/10=0
    simp only [hH9,loH9,Nat.reduceAdd,Nat.reduceDiv]
  have loG10 : DecimalDigits.carry G 10=1 := by
    change (G 9+DecimalDigits.carry G 9)/10=1
    simp only [hG9,loG9,Nat.reduceAdd,Nat.reduceDiv]
  have bitI11 := (oneTwelveCouplingPrior% back_bit) I L 11 input.admissible_I
  have revI10 := (positiveBoundaryAccepted% reverse_frame) I L 10
    input.admissible_I (by omega)
  simp only [Nat.reduceAdd] at revI10
  have bitH11 := (oneTwelveCouplingPrior% back_bit) H L 11 input.admissible_H
  have revH10 := (positiveBoundaryAccepted% reverse_frame) H L 10
    input.admissible_H (by omega)
  simp only [Nat.reduceAdd] at revH10
  have bitG11 := (oneTwelveCouplingPrior% back_bit) G L 11 input.admissible_G
  have revG10 := (positiveBoundaryAccepted% reverse_frame) G L 10
    input.admissible_G (by omega)
  simp only [Nat.reduceAdd] at revG10
  have bitF11 := (oneTwelveCouplingPrior% back_bit) F L 11 input.admissible_F
  have revF10 := (positiveBoundaryAccepted% reverse_frame) F L 10
    input.admissible_F (by omega)
  simp only [Nat.reduceAdd] at revF10
  have mapIH10 := (oneTwelveCouplingPrior% nongrowing_cell) L 10 I H
    input.admissible_I (by omega) input.mode_I input.map_IH
  simp only [Nat.reduceAdd] at mapIH10
  rw [loI10] at mapIH10
  have mapHG10 := (oneTwelveCouplingPrior% nongrowing_cell) L 10 H G
    input.admissible_H (by omega) input.mode_H input.map_HG
  simp only [Nat.reduceAdd] at mapHG10
  rw [loH10] at mapHG10
  have mapGF10 := (oneTwelveCouplingPrior% nongrowing_cell) L 10 G F
    input.admissible_G (by omega) input.mode_G input.map_GF
  simp only [Nat.reduceAdd] at mapGF10
  rw [loG10] at mapGF10
  have hI10 : I 10≤4 :=
    fourteen_tenth_at_most_four (I 10) (H 10) (G 10) (F 10)
      (DecimalDigits.carry I (L-10)) (DecimalDigits.carry H (L-10))
      (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
      (DecimalDigits.carry E (L-10))
      (DecimalDigits.carry I (L-11)) (DecimalDigits.carry H (L-11))
      (DecimalDigits.carry G (L-11)) (DecimalDigits.carry F (L-11))
      bitI11 bitH11 bitG11 bitF11 hbi0 hbh0 hports revI10 revH10 revG10 revF10
      mapIH10 mapHG10 mapGF10
  exact ⟨input,original,hwide,hbi0,hbh0,hp1,hq1,hH9,hG9,hF9,hE9,hports,hI10⟩

theorem actual_sixteen_twelve_three_fourteen_tenth_lower
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=12)
    (h8 : columnSum i L 8=3) (h9 : columnSum i L 9=14) :
    5≤columnSum i L 10 := by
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
  exact twelve_three_fourteen_same_incoming_tenth_lower
    (columnSum r R) (columnSum q K) (columnSum j J) (columnSum i L)
    R K J L c d x y z v w n
    (canonical_admissible _ _ _ hq) (canonical_admissible _ _ _ hj)
    (canonical_admissible _ _ _ hi) hL hKJ hJL hQmode hJmode hQJ hJI
    hJp hp h6 h7 h8 hrframe h9

end Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthCoupling

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthCoupling.twelve_three_fourteen_same_incoming_tenth_lower
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthCoupling.twelve_three_fourteen_same_tenth_bound
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthCoupling.actual_sixteen_twelve_three_fourteen_tenth_lower
