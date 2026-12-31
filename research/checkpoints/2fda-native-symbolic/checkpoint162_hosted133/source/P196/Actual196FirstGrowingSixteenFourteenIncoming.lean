import Lean
import P196.Actual196FirstGrowingSeventeenObstruction
import P196.Actual196FirstGrowingZeroPortSixteenObstruction

/-!
Actual incoming constraint for I6=16 and I7=14.
The original canonical predecessor chain is retained through the head18 source.
Only the final genuine growing maps supply the eighth-column lower bound.
The common-front extraction pattern is attributed to the accepted I17 proof;
its scalar conclusions are not substituted for the different I16 case.
-/
namespace Actual196FirstGrowingSixteenFourteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "oneSixteenZeroPrior%" n:ident : term => do
  let name := Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingZeroPortSixteenObstruction
    (`Actual196FirstGrowingZeroPortSixteenObstruction ++ n.getId)
  pure (Lean.mkIdent name)

macro "oneSixteenSeventeenAccepted%" n:ident : term => do
  let name := Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingSeventeenObstruction
    (`Actual196FirstGrowingSeventeenObstruction ++ n.getId)
  pure (Lean.mkIdent name)

private theorem head_eighteen_six_following_lower
    (R K c d a b z v w n : Nat) (r q : Nat → Nat)
    (hR : 8≤R)
    (h : HeadEighteenGrowingFrame R K c d r q a b z v w n)
    (hq6 : q 6=6) :
    2≤q 7 := by
  have hRK := h.width_step
  let u := DecimalDigits.carry r (R-7)
  have hu : u<2 := by
    have hb := DecimalDigits.carry_bounded r R h.source_admissible.2.2.1
      (R-7) (Nat.sub_le R 7)
    omega
  have hr6 := h.source_admissible.2.2.1 6 (by omega)
  have hreverse := (seventeenCommonAccepted% reverse_frame)
    r R 6 h.source_admissible (by omega)
  change SevenColumn.carry (r 6) u=DecimalDigits.carry r (R-6) at hreverse
  rw [h.reverse_six] at hreverse
  have he6 := (seventeenCommonAccepted% growing_emission)
    r R 6 h.source_admissible (by omega) (by decide) h.growing
  change nextColumns r R 6=
    SevenColumn.lowDigit (r 6) (DecimalDigits.carry r 6)+
    SevenColumn.lowDigit (r 5) (DecimalDigits.carry r (R-6)) at he6
  rw [h.columns 6 (by omega),hq6,h.reverse_six] at he6
  have he7 := (seventeenCommonAccepted% growing_emission)
    r R 7 h.source_admissible (by omega) (by decide) h.growing
  change nextColumns r R 7=
    SevenColumn.lowDigit (r 7) (DecimalDigits.carry r 7)+
    SevenColumn.lowDigit (r 6) u at he7
  rw [h.columns 7 (by omega)] at he7
  have hdelayed : 2≤SevenColumn.lowDigit (r 6) u := by
    rcases h.alternatives with h00 | h01 | h10
    · obtain ⟨_hc,_hd,hp,_hl5,hl6⟩ := h00
      have hr5 : r 5=1+9*w :=
        congrArg (fun xs : List Nat => xs.getD 5 0) hp
      have hlast : SevenColumn.carry (1+9*w) n=w := by
        simpa only [hr5] using h.last_reverse
      have hv : 1+5=SevenColumn.lowDigit (r 6) w+
          SevenColumn.lowDigit (1+9*w) n := by
        simpa only [hl6,hr5,Nat.reduceAdd] using he6
      obtain ⟨hr,_hl⟩ := growing_source_balance 1 5 w (r 6) n u
        (by decide) (by decide) h.w_bit (by omega) h.n_bit hu
        hlast hv hreverse
      have hn := h.n_bit
      rw [hr]
      have hn01 : n=0 ∨ n=1 := by omega
      rcases hn01 with rfl | rfl <;>
        simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd] <;> omega
    · obtain ⟨_hc,_hd,hp,_hv,_hw,hn,_hl5,hl6⟩ := h01
      have hr5 : r 5=9 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
      have hv := he6
      simp only [hl6,hr5,hn,SevenColumn.lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] at hv
      have hb := hreverse
      simp only [hn,SevenColumn.carry] at hb
      have hr : r 6=16 := by omega
      rw [hr]
      unfold SevenColumn.lowDigit
      omega
    · obtain ⟨_hc,_hd,hp,_hz,_hv,hw,_hl5,hl6⟩ := h10
      have hr5 : r 5=12 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
      have hlast : SevenColumn.carry (3+9*1) n=1 := by
        simpa only [hr5,hw,Nat.reduceMul,Nat.reduceAdd] using h.last_reverse
      have hv : 3+3=SevenColumn.lowDigit (r 6) 1+
          SevenColumn.lowDigit (3+9*1) n := by
        simpa only [hl6,hr5,Nat.reduceMul,Nat.reduceAdd] using he6
      obtain ⟨hr,_hl⟩ := growing_source_balance 3 3 1 (r 6) n u
        (by decide) (by decide) (by decide) (by omega) h.n_bit hu
        hlast hv hreverse
      have hn := h.n_bit
      rw [hr]
      have hn01 : n=0 ∨ n=1 := by omega
      rcases hn01 with rfl | rfl <;>
        simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd] <;> omega
  omega

private theorem six_delayed_lower
    (A r s : Nat) (hA : 2≤A) (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry A s=r) :
    7≤SevenColumn.lowDigit A 0+SevenColumn.lowDigit 6 r := by
  have _hs_preserved := hs
  have hsmall : 6+r<10 := by omega
  by_cases hten : 10≤A
  · have hr1 : r=1 := by
      unfold SevenColumn.carry at hreverse
      omega
    simp only [hr1,SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
    omega
  · have hAten : A<10 := by omega
    simp only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt hAten,Nat.mod_eq_of_lt hsmall]
    omega

private theorem fourteen_source_fifteen
    (A r s : Nat) (hAlo : 7≤A) (hAhi : A≤18)
    (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry A s=r)
    (hem : 14=SevenColumn.lowDigit A 0+SevenColumn.lowDigit 8 r) :
    A=15 := by
  have _hs_preserved := hs
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hr01 with hr0 | hr1
  · have hb := hreverse
    rw [hr0] at hb
    unfold SevenColumn.carry at hb
    have hAten : A<10 := by omega
    have he := hem
    simp only [hr0,SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt hAten,Nat.reduceMod] at he
    omega
  · have he := hem
    simp only [hr1,SevenColumn.lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] at he
    omega

private theorem common_sixteen_fourteen_incoming_lower
    (r q j i : Nat → Nat) (R K L M c d x y z v w n : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=16) (hi7 : i 7=14)
    (hhead : HeadEighteenGrowingFrame R K c d r q x y z v w n) :
    5≤i 8 := by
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
  have hq7lower := head_eighteen_six_following_lower
    R K c d x y z v w n r q hR8 hhead hq6
  have hqr8 : DecimalDigits.carry q (K-8)<2 := by
    have hb := DecimalDigits.carry_bounded q K hq.2.2.1 (K-8) (Nat.sub_le K 8)
    omega
  have hqreverse7 := (seventeenCommonAccepted% reverse_frame) q K 7 hq (by omega)
  have hqreverse7' : SevenColumn.carry (q 7) (DecimalDigits.carry q (K-8))=
      DecimalDigits.carry q (K-7) := by
    simpa only [Nat.reduceAdd] using hqreverse7
  have hj7lower := six_delayed_lower (q 7) (DecimalDigits.carry q (K-7))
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
  have hj715 := fourteen_source_fifteen
    (j 7) (DecimalDigits.carry j (L-7)) (DecimalDigits.carry j (L-8))
    hj7 (by omega) (by omega) hjr8 hjreverse7' heJ7
  have heJ8 := (seventeenCommonAccepted% growing_emission)
    j L 8 hj (by omega) (by decide) hjmode
  change nextColumns j L 8=
    SevenColumn.lowDigit (j 8) (DecimalDigits.carry j 8)+
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j (L-8)) at heJ8
  rw [hJI 8 (by omega),hj715] at heJ8
  have hlast : 5≤SevenColumn.lowDigit 15 (DecimalDigits.carry j (L-8)) := by
    unfold SevenColumn.lowDigit
    omega
  omega

theorem actual_sixteen_fourteen_eighth_at_least_five
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=14) :
    5≤columnSum i L 8 := by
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
  exact common_sixteen_fourteen_incoming_lower
    (columnSum r R) (columnSum q K) (columnSum j J) (columnSum i L)
    R K J L c d x y z v w n
    (canonical_admissible _ _ _ hq) (canonical_admissible _ _ _ hj)
    (canonical_admissible _ _ _ hi) hL hKJ hJL hQmode hJmode hQJ hJI
    hJp hp h6 h7 hrframe

end Actual196FirstGrowingSixteenFourteenIncoming

#print axioms Actual196FirstGrowingSixteenFourteenIncoming.actual_sixteen_fourteen_eighth_at_least_five
