import Lean
import P196.Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction
import P196.Actual196CommonSourceHeadEighteenActualHistory
import P196.Actual196C2BOneJZeroFirstGrowingEighthActual

/-!
Exclude the entire I6=17 arm of the SAME first-growing eighth history.

The actual incoming chain r -> q -> j -> I is supplied by the existing
canonical predecessor interfaces. Its head-eighteen frame forces I7>=17.
The retained nongrowing I -> H -> G -> F maps force I7<=16 when I6=17.

The source-nine wrap at I7=16 is not discarded by the nongrowing argument.
It is excluded by the independent SAME incoming-chain lower bound.
All indices are zero based. No earlier FirstHitSegment, global palindrome
exclusion, inverse enumeration, or new interpretation of the original S
is used. Existing frame construction and folded-emission helpers are
referenced by their exact imported identifiers, with no copied proof.
-/
namespace Actual196FirstGrowingSeventeenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "seventeenLowSource%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction
    (`Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction ++ n.getId)))

macro "seventeenEighthAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingEighthCoupling
    (`Actual196C2BOneJZeroFirstGrowingEighthCoupling ++ n.getId)))

private theorem head_eighteen_sixth_upper
    (R K c d a b z v w n : Nat) (r q : Nat → Nat)
    (hR : 7≤R)
    (h : HeadEighteenGrowingFrame R K c d r q a b z v w n) :
    q 6≤13 := by
  have hRK := h.width_step
  have hem := (seventeenCommonAccepted% growing_emission)
    r R 6 h.source_admissible (by omega) (by decide) h.growing
  change nextColumns r R 6=
    SevenColumn.lowDigit (r 6) (DecimalDigits.carry r 6)+
    SevenColumn.lowDigit (r 5) (DecimalDigits.carry r (R-6)) at hem
  rw [h.columns 6 (by omega),h.reverse_six] at hem
  rcases h.alternatives with h00 | h01 | h10
  · obtain ⟨_hc,_hd,hp,_hl5,hl6⟩ := h00
    have hr5 : r 5=1+9*w :=
      congrArg (fun xs : List Nat => xs.getD 5 0) hp
    have hlast : SevenColumn.carry (1+9*w) n=w := by
      simpa only [hr5] using h.last_reverse
    have hv : q 6=SevenColumn.lowDigit (r 6) w+
        SevenColumn.lowDigit (1+9*w) n := by
      simpa only [hl6,hr5] using hem
    have hb := growing_output_bounds 1 w (q 6) (r 6) n
      h.w_bit h.n_bit hlast hv
    omega
  · obtain ⟨_hc,_hd,hp,_hv,_hw,hn,_hl5,hl6⟩ := h01
    have hr5 : r 5=9 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
    have hv := hem
    simp only [hl6,hr5,hn,SevenColumn.lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] at hv
    have hm := Nat.mod_lt (r 6) (show 0<10 by decide)
    omega
  · obtain ⟨_hc,_hd,hp,_hz,_hv,hw,_hl5,hl6⟩ := h10
    have hr5 : r 5=12 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
    have hlast : SevenColumn.carry (3+9*1) n=1 := by
      simpa only [hr5,hw,Nat.reduceMul,Nat.reduceAdd] using h.last_reverse
    have hv : q 6=SevenColumn.lowDigit (r 6) 1+
        SevenColumn.lowDigit (3+9*1) n := by
      simpa only [hl6,hr5,Nat.reduceMul,Nat.reduceAdd] using hem
    exact (growing_output_bounds 3 1 (q 6) (r 6) n
      (by decide) h.n_bit hlast hv).2

private theorem head_eighteen_seven_following_lower
    (R K c d a b z v w n : Nat) (r q : Nat → Nat)
    (hR : 8≤R)
    (h : HeadEighteenGrowingFrame R K c d r q a b z v w n)
    (hq6 : q 6=7) :
    3≤q 7 := by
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
  have hdelayed : 3≤SevenColumn.lowDigit (r 6) u := by
    rcases h.alternatives with h00 | h01 | h10
    · obtain ⟨_hc,_hd,hp,_hl5,hl6⟩ := h00
      have hr5 : r 5=1+9*w :=
        congrArg (fun xs : List Nat => xs.getD 5 0) hp
      have hlast : SevenColumn.carry (1+9*w) n=w := by
        simpa only [hr5] using h.last_reverse
      have hv : 1+6=SevenColumn.lowDigit (r 6) w+
          SevenColumn.lowDigit (1+9*w) n := by
        simpa only [hl6,hr5,Nat.reduceAdd] using he6
      obtain ⟨hr,_hl⟩ := growing_source_balance 1 6 w (r 6) n u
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
      have hr : r 6=17 := by omega
      rw [hr]
      unfold SevenColumn.lowDigit
      omega
    · obtain ⟨_hc,_hd,hp,_hz,_hv,hw,_hl5,hl6⟩ := h10
      have hr5 : r 5=12 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
      have hlast : SevenColumn.carry (3+9*1) n=1 := by
        simpa only [hr5,hw,Nat.reduceMul,Nat.reduceAdd] using h.last_reverse
      have hv : 3+4=SevenColumn.lowDigit (r 6) 1+
          SevenColumn.lowDigit (3+9*1) n := by
        simpa only [hl6,hr5,Nat.reduceMul,Nat.reduceAdd] using he6
      obtain ⟨hr,_hl⟩ := growing_source_balance 3 4 1 (r 6) n u
        (by decide) (by decide) (by decide) (by omega) h.n_bit hu
        hlast hv hreverse
      have hn := h.n_bit
      rw [hr]
      have hn01 : n=0 ∨ n=1 := by omega
      rcases hn01 with rfl | rfl <;>
        simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd] <;> omega
  omega

private theorem seven_delayed_lower
    (A r s : Nat) (hA : 3≤A) (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry A s=r) :
    8≤SevenColumn.lowDigit A 0+SevenColumn.lowDigit 7 r := by
  have _hs_preserved := hs
  have hsmall : 7+r<10 := by omega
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

private theorem common_seventeen_incoming_lower
    (r q j i : Nat → Nat) (R K L M c d x y z v w n : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=17)
    (hhead : HeadEighteenGrowingFrame R K c d r q x y z v w n) :
    17≤i 7 := by
  have hM10 := (seventeenLowSource% seventeen_seventh_width) i M hi hM hpI hi6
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
  obtain ⟨hj6,_hjr6zero,hjr7zero⟩ :=
    (seventeenLowSource% bounded_seventeen_source)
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
  have hv : 2+7=SevenColumn.lowDigit (q 6) d0+
      SevenColumn.lowDigit (2+9*d0) e := by
    simpa only [hj6,Nat.reduceAdd] using heQ6
  have hqlast : SevenColumn.carry (2+9*d0) e=d0 := by
    simpa only [hq5] using hframe.last_reverse
  obtain ⟨hq6shape,_hqlo7⟩ := growing_source_balance 2 7 d0 (q 6) e
    (DecimalDigits.carry q (K-7)) (by decide) (by decide) hframe.d_bit
    (by omega) hframe.e_bit hqr7 hqlast hv hqreverse6'
  have hq6upper := head_eighteen_sixth_upper R K c d x y z v w n r q hR7 hhead
  have hezero : e=0 := by omega
  have hq6 : q 6=7 := by omega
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
  have hq7lower := head_eighteen_seven_following_lower
    R K c d x y z v w n r q hR8 hhead hq6
  have hqr8 : DecimalDigits.carry q (K-8)<2 := by
    have hb := DecimalDigits.carry_bounded q K hq.2.2.1 (K-8) (Nat.sub_le K 8)
    omega
  have hqreverse7 := (seventeenCommonAccepted% reverse_frame) q K 7 hq (by omega)
  have hqreverse7' : SevenColumn.carry (q 7) (DecimalDigits.carry q (K-8))=
      DecimalDigits.carry q (K-7) := by
    simpa only [Nat.reduceAdd] using hqreverse7
  have hj7lower := seven_delayed_lower (q 7) (DecimalDigits.carry q (K-7))
    (DecimalDigits.carry q (K-8)) hq7lower hqr7 hqr8 hqreverse7'
  have heQ7 := (seventeenCommonAccepted% growing_emission)
    q K 7 hq (by omega) (by decide) hqmode
  change nextColumns q K 7=
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q 7)+
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q (K-7)) at heQ7
  rw [hQJ 7 (by omega),hqlo7,hq6] at heQ7
  have hj7 : 8≤j 7 := by omega
  have hjreverse7 := (seventeenCommonAccepted% reverse_frame) j L 7 hj (by omega)
  have hjreverse7' : SevenColumn.carry (j 7) (DecimalDigits.carry j (L-8))=0 := by
    simpa only [Nat.reduceAdd,hjr7zero] using hjreverse7
  have hj7upper : j 7≤9 := by
    unfold SevenColumn.carry at hjreverse7'
    omega
  have hjlo7 : DecimalDigits.carry j 7=0 := by
    change (j 6+DecimalDigits.carry j 6)/10=0
    simp only [hj6,hjlo6,Nat.reduceAdd,Nat.reduceDiv]
  have heJ7 := (seventeenCommonAccepted% growing_emission)
    j L 7 hj (by omega) (by decide) hjmode
  change nextColumns j L 7=
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j 7)+
    SevenColumn.lowDigit (j 6) (DecimalDigits.carry j (L-7)) at heJ7
  rw [hJI 7 (by omega),hjlo7,hj6,hjr7zero] at heJ7
  have hj7small : j 7<10 := by omega
  simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.mod_eq_of_lt hj7small,
    Nat.reduceMod] at heJ7
  omega

theorem actual_seventeen_seventh_at_least_seventeen
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=17) :
    17≤columnSum i L 7 := by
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
  exact common_seventeen_incoming_lower
    (columnSum r R) (columnSum q K) (columnSum j J) (columnSum i L)
    R K J L c d x y z v w n
    (canonical_admissible _ _ _ hq) (canonical_admissible _ _ _ hj)
    (canonical_admissible _ _ _ hi) hL hKJ hJL hQmode hJmode hQJ hJI
    hJp hp h6 hrframe

private theorem nongrowing_seventeen_upper
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (h : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (hI6 : I 6=17) :
    I 7≤16 := by
  by_cases hsmall : I 7≤16
  · exact hsmall
  · apply False.elim
    have hL := h.width
    have hI7lo : 17≤I 7 := by omega
    have hI7hi := h.admissible_I.2.2.1 7 (by omega)
    have hIb8 := DecimalDigits.carry_bounded I L h.admissible_I.2.2.1
      (L-8) (Nat.sub_le L 8)
    have hIr7 := (seventeenEighthAccepted% reverse_frame) I L 7
      h.admissible_I (by omega)
    have hIb7 : DecimalDigits.carry I (L-7)=1 := by
      simp only [Nat.reduceAdd,SevenColumn.carry] at hIr7
      omega
    have heI6 := (seventeenEighthAccepted% nongrowing_emission)
      I L 6 h.admissible_I (by omega) h.mode_I
    simp only [Nat.reduceAdd] at heI6
    rw [h.map_IH 6 (by omega),hI6,h.low_I_six,hIb7] at heI6
    have hH6 : H 6=16 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heI6
    have hIl7 : DecimalDigits.carry I 7=1 := by
      change (I 6+DecimalDigits.carry I 6)/10=1
      simp only [hI6,h.low_I_six,Nat.reduceAdd,Nat.reduceDiv]
    have heI7 := (seventeenEighthAccepted% nongrowing_emission)
      I L 7 h.admissible_I (by omega) h.mode_I
    simp only [Nat.reduceAdd] at heI7
    rw [h.map_IH 7 (by omega),hIl7] at heI7
    have hH7lo : 15≤H 7 := by
      unfold SevenColumn.lowDigit at heI7
      omega
    have hH7hi := h.admissible_H.2.2.1 7 (by omega)
    have hHb8 := DecimalDigits.carry_bounded H L h.admissible_H.2.2.1
      (L-8) (Nat.sub_le L 8)
    have hHr7 := (seventeenEighthAccepted% reverse_frame) H L 7
      h.admissible_H (by omega)
    have hHb7 : DecimalDigits.carry H (L-7)=1 := by
      simp only [Nat.reduceAdd,SevenColumn.carry] at hHr7
      omega
    have heH6 := (seventeenEighthAccepted% nongrowing_emission)
      H L 6 h.admissible_H (by omega) h.mode_H
    simp only [Nat.reduceAdd] at heH6
    rw [h.map_HG 6 (by omega),hH6,h.low_H_six,hHb7] at heH6
    have hG6 : G 6=14 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heH6
    have hHl7 : DecimalDigits.carry H 7=1 := by
      change (H 6+DecimalDigits.carry H 6)/10=1
      simp only [hH6,h.low_H_six,Nat.reduceAdd,Nat.reduceDiv]
    have heH7 := (seventeenEighthAccepted% nongrowing_emission)
      H L 7 h.admissible_H (by omega) h.mode_H
    simp only [Nat.reduceAdd] at heH7
    rw [h.map_HG 7 (by omega),hHl7] at heH7
    have hG7lo : 11≤G 7 := by
      unfold SevenColumn.lowDigit at heH7
      omega
    have hG7hi := h.admissible_G.2.2.1 7 (by omega)
    have hGb8 := DecimalDigits.carry_bounded G L h.admissible_G.2.2.1
      (L-8) (Nat.sub_le L 8)
    have hGr7 := (seventeenEighthAccepted% reverse_frame) G L 7
      h.admissible_G (by omega)
    have hGb7 : DecimalDigits.carry G (L-7)=1 := by
      simp only [Nat.reduceAdd,SevenColumn.carry] at hGr7
      omega
    have hGr6 := (seventeenEighthAccepted% reverse_frame) G L 6
      h.admissible_G (by omega)
    have hv1 : v=1 := by
      simpa only [Nat.reduceAdd,hG6,hGb7,h.back_G_six,
        SevenColumn.carry,Nat.reduceDiv] using hGr6.symm
    have heG6 := (seventeenEighthAccepted% nongrowing_emission)
      G L 6 h.admissible_G (by omega) h.mode_G
    simp only [Nat.reduceAdd] at heG6
    rw [h.map_GF 6 (by omega),hG6,h.low_G_six,hGb7] at heG6
    have hF6 : F 6=10 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heG6
    have hFb7 := DecimalDigits.carry_bounded F L h.admissible_F.2.2.1
      (L-7) (Nat.sub_le L 7)
    have hFr6 := (seventeenEighthAccepted% reverse_frame) F L 6
      h.admissible_F (by omega)
    have hFb6 : DecimalDigits.carry F (L-6)=1 := by
      simp only [Nat.reduceAdd,hF6,SevenColumn.carry] at hFr6
      omega
    have hsum := h.back_F_six
    omega

theorem actual_first_growing_seventeen_impossible
    (t L N M V v : Nat) (i H G F E A P C : Nat → Nat)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h : FirstGrowingEighthFrame L N M V v
      (columnSum i L) H G F E A P C)
    (h6 : columnSum i L 6=17) : False := by
  have hlarge := actual_seventeen_seventh_at_least_seventeen
    t L i h.width hi hp h6
  have hsmall := nongrowing_seventeen_upper L N M V v
    (columnSum i L) H G F E A P C h h6
  omega

def FirstGrowingActualNoSeventeenHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingActualEighthHistory t L N M V v e a p c ∧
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
    columnSum i L 6≤16

theorem refine_first_growing_actual_no_seventeen
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (old : FirstGrowingActualEighthHistory t L N M V v e a p c) :
    FirstGrowingActualNoSeventeenHistory t L N M V v e a p c := by
  obtain ⟨f,g,h,i,hEF,hFG,hGH,hHI,hcases⟩ := old.2
  have hsmall : columnSum i L 6≤16 := by
    by_cases hsmall : columnSum i L 6≤16
    · exact hsmall
    · apply False.elim
      have hupper := hcases.1.i_six_upper
      have h17 : columnSum i L 6=17 := by omega
      exact actual_first_growing_seventeen_impossible
        ((t-3)-1) L N M V v i
        (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        hHI.1 hHI.2.2.2.2.2 hcases.1 h17
  exact ⟨old,f,g,h,i,hEF,hFG,hGH,hHI,hcases,hsmall⟩

#print axioms actual_seventeen_seventh_at_least_seventeen
#print axioms actual_first_growing_seventeen_impossible
#print axioms refine_first_growing_actual_no_seventeen

end Actual196FirstGrowingSeventeenObstruction
