import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth

/-!
Continue the SAME low I18 / I10=1 history by one more column.
The genuine growing J -> I map and the nongrowing I -> H -> G -> F
maps force I11=H11=9 and remove the C10=4 and C10=9 alternatives.
The original successor remains on two explicit R9/S9 pairs.
No actual-history contradiction or global conclusion is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def LowOneTenthModes (L : Nat) (H G F E : Nat → Nat) : Prop :=
  (DecimalDigits.carry H (L-11)=0 ∧ G 10=9 ∧
    DecimalDigits.carry G (L-11)=1 ∧ F 10=0 ∧
    E 10=1+DecimalDigits.carry F (L-11)) ∨
  (DecimalDigits.carry H (L-11)=1 ∧ G 10=10 ∧
    F 10=1+DecimalDigits.carry G (L-11) ∧
    E 10=3+2*DecimalDigits.carry G (L-11)+DecimalDigits.carry F (L-11))

private theorem next_nine_scalar
    (i h g ir hn gn hr gr : Nat)
    (hiLo : 9≤i) (hiHi : i≤11)
    (hir : ir<2) (hhn : hn<2) (hgn : gn<2)
    (hIr : SevenColumn.carry i ir=1)
    (hHr : SevenColumn.carry h hn=hr)
    (hGr : SevenColumn.carry g gn=gr)
    (hIH : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i ir)
    (hHG : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h hn)
    (hlink : hr=0 → gr=1) :
    i=9 ∧ ir=1 ∧ h=9 := by
  have hi9 : i=9 := by
    apply Classical.byContradiction
    intro hne
    have hlarge : 10≤i := by omega
    have hm : i%10=i-10 := by omega
    have hmr : (i+ir)%10=i+ir-10 := by omega
    have hh : h≤3 := by
      simp only [SevenColumn.lowDigit,Nat.add_zero,hm,hmr] at hIH
      omega
    have hr0 : hr=0 := by
      unfold SevenColumn.carry at hHr
      omega
    have hg1 := hlink hr0
    have hmH : h%10=h := Nat.mod_eq_of_lt (by omega)
    have hmHn : (h+hn)%10=h+hn := Nat.mod_eq_of_lt (by omega)
    have hgsmall : g≤7 := by
      simp only [SevenColumn.lowDigit,Nat.add_zero,hmH,hmHn] at hHG
      omega
    unfold SevenColumn.carry at hGr
    omega
  have hir1 : ir=1 := by
    rw [hi9] at hIr
    unfold SevenColumn.carry at hIr
    omega
  have hh9 : h=9 := by
    simpa only [hi9,hir1,SevenColumn.lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hIH
  exact ⟨hi9,hir1,hh9⟩

private theorem next_e_bounds
    (g f e hn gn fn hb gb fb : Nat)
    (hhn : hn<2) (hgn : gn<2) (hfn : fn<2)
    (hHr : SevenColumn.carry 9 hn=hb)
    (hHG : g=SevenColumn.lowDigit 9 0+SevenColumn.lowDigit 9 hn)
    (hGr : SevenColumn.carry g gn=gb)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g gn)
    (hFr : SevenColumn.carry f fn=fb)
    (hmodes : (hb=0 ∧ gb=1 ∧ e=1+fb) ∨
      (hb=1 ∧ e=3+2*gb+fb)) :
    2≤e ∧ e≤5 := by
  have hnCases : hn=0 ∨ hn=1 := by omega
  rcases hnCases with hn0 | hn1
  · have hb0 : hb=0 := by
      simpa only [hn0,SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hHr.symm
    have hg18 : g=18 := by
      simpa only [hn0,SevenColumn.lowDigit,Nat.add_zero,
        Nat.reduceMod,Nat.reduceAdd] using hHG
    have hmod : (18+gn)%10=8+gn := by omega
    have hfvalue : f=17+gn := by
      simp only [hg18,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hmod] at hGF
      omega
    have hfb1 : fb=1 := by
      rw [hfvalue] at hFr
      unfold SevenColumn.carry at hFr
      omega
    rcases hmodes with ⟨_h0,_g1,he⟩ | ⟨h1,_he⟩
    · omega
    · omega
  · have hb1 : hb=1 := by
      simpa only [hn1,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hHr.symm
    have hg9 : g=9 := by
      simpa only [hn1,SevenColumn.lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hHG
    have gnCases : gn=0 ∨ gn=1 := by omega
    rcases gnCases with gn0 | gn1
    · have hgb0 : gb=0 := by
        simpa only [hg9,gn0,SevenColumn.carry,Nat.add_zero,Nat.reduceDiv]
          using hGr.symm
      have hf9 : f=9 := by
        simpa only [hg9,gn0,SevenColumn.lowDigit,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod] using hGF
      have hfb : fb<2 := by
        rw [hf9] at hFr
        unfold SevenColumn.carry at hFr
        omega
      rcases hmodes with ⟨h0,_g1,_he⟩ | ⟨_h1,he⟩
      · omega
      · omega
    · have hgb1 : gb=1 := by
        simpa only [hg9,gn1,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv]
          using hGr.symm
      have hf0 : f=0 := by
        simpa only [hg9,gn1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod]
          using hGF
      have hfb0 : fb=0 := by
        rw [hf0] at hFr
        unfold SevenColumn.carry at hFr
        omega
      rcases hmodes with ⟨h0,_g1,_he⟩ | ⟨_h1,he⟩
      · omega
      · omega

def LowOneEleventhPorts
    (K S L : Nat) (q j I H E : Nat → Nat) : Prop :=
  I 11=9 ∧ DecimalDigits.carry I (L-12)=1 ∧ H 11=9 ∧
  j 10=11 ∧ j 11=7 ∧ DecimalDigits.carry j (S-11)=0 ∧
  DecimalDigits.carry j 12=0 ∧
  q 10=3+9*DecimalDigits.carry q (K-10) ∧
  q 11=4+9*DecimalDigits.carry q (K-11) ∧
  DecimalDigits.carry q 11=DecimalDigits.carry q (K-10) ∧
  DecimalDigits.carry q 12=DecimalDigits.carry q (K-11) ∧
  2≤E 10 ∧ E 10≤5

theorem low_one_eleventh_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hK : 12≤K)
    (hi10 : I 10=1) (hir11 : DecimalDigits.carry I (L-11)=1)
    (hh10 : H 10=4) (hg9 : 10≤G 9)
    (hj9 : j 9=9) (hjl10 : DecimalDigits.carry j 10=0)
    (hjr10 : DecimalDigits.carry j (S-10)=1)
    (hq9 : q 9=8+9*DecimalDigits.carry q (K-9))
    (hmodes : LowOneTenthModes L H G F E) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    LowOneEleventhPorts K S L q j I H E := by
  have incoming := history.previous_ports.previous_incoming
  have base := history.previous_ports.previous_remaining.previous.previous.1
  have h11K : 11<K := by omega
  have h11S : 11<S := by have hs := incoming.width_qj; omega
  have h11L : 11<L := by have hl := incoming.width_ji; omega
  have hjr11 := (eThreeNinthFolded% port_bit) j S 11 incoming.j_admissible
  have hjr12 := (eThreeNinthFolded% port_bit) j S 12 incoming.j_admissible
  have hir12 := (eThreeNinthFolded% port_bit) I L 12 base.admissible_I
  have hhr12 := (eThreeNinthFolded% port_bit) H L 12 base.admissible_H
  have hgr12 := (eThreeNinthFolded% port_bit) G L 12 base.admissible_G
  have hfr12 := (eThreeNinthFolded% port_bit) F L 12 base.admissible_F
  have hJrev10 := (eThreeNinthFolded% reverse_frame) j S 10 incoming.j_admissible (by omega)
  simp only [Nat.reduceAdd] at hJrev10
  rw [hjr10] at hJrev10
  have hJI10 := (eThreeNinthFolded% growing_emission) j S 10 incoming.j_admissible
    (by omega) (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI10
  rw [incoming.map_ji 10 (by omega),hi10,hjl10,hj9,hjr10] at hJI10
  have hj10bound := incoming.j_admissible.2.2.1 10 (by omega)
  have hj10 : j 10=11 := by
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod] at hJI10
    unfold SevenColumn.carry at hJrev10
    omega
  have hjl11 : DecimalDigits.carry j 11=1 := by
    change SevenColumn.carry (j 10) (DecimalDigits.carry j 10)=1
    rw [hj10,hjl10]
    all_goals decide +kernel
  have hil11 : DecimalDigits.carry I 11=0 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 10 (by omega)
    change (I 10+DecimalDigits.carry I 10)/10=0
    rw [hi10]
    omega
  have hhl11 : DecimalDigits.carry H 11=0 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 10 (by omega)
    change (H 10+DecimalDigits.carry H 10)/10=0
    rw [hh10]
    omega
  have hJI11 := (eThreeNinthFolded% growing_emission) j S 11 incoming.j_admissible
    h11S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI11
  rw [incoming.map_ji 11 h11L,hjl11,hj10] at hJI11
  have hi11hi : I 11≤11 := by
    have hmod : (11+DecimalDigits.carry j (S-11))%10=
        1+DecimalDigits.carry j (S-11) := by omega
    have hb := Nat.mod_lt (j 11+1) (show 0<10 by decide)
    simp only [SevenColumn.lowDigit,hmod] at hJI11
    omega
  have hIrev11 := (eThreeNinthFolded% reverse_frame) I L 11 base.admissible_I h11L
  have hHrev11 := (eThreeNinthFolded% reverse_frame) H L 11 base.admissible_H h11L
  have hGrev11 := (eThreeNinthFolded% reverse_frame) G L 11 base.admissible_G h11L
  have hFrev11 := (eThreeNinthFolded% reverse_frame) F L 11 base.admissible_F h11L
  simp only [Nat.reduceAdd] at hIrev11 hHrev11 hGrev11 hFrev11
  rw [hir11] at hIrev11
  have hi11lo : 9≤I 11 := by
    unfold SevenColumn.carry at hIrev11
    omega
  have hIH11 := (eThreeNinthFolded% nongrowing_emission) I L 11 base.admissible_I
    h11L base.mode_I
  have hHG11 := (eThreeNinthFolded% nongrowing_emission) H L 11 base.admissible_H
    h11L base.mode_H
  simp only [Nat.reduceAdd] at hIH11 hHG11
  rw [base.map_IH 11 h11L,hil11] at hIH11
  rw [base.map_HG 11 h11L,hhl11] at hHG11
  have hlink : DecimalDigits.carry H (L-11)=0 →
      DecimalDigits.carry G (L-11)=1 := by
    intro hh
    rcases hmodes with modes | modes
    · exact modes.2.2.1
    · omega
  obtain ⟨hi11,hir12one,hh11⟩ := next_nine_scalar
    (I 11) (H 11) (G 11)
    (DecimalDigits.carry I (L-12)) (DecimalDigits.carry H (L-12))
    (DecimalDigits.carry G (L-12)) (DecimalDigits.carry H (L-11))
    (DecimalDigits.carry G (L-11))
    hi11lo hi11hi hir12 hhr12 hgr12 hIrev11 hHrev11 hGrev11 hIH11 hHG11 hlink
  have hgl10 : DecimalDigits.carry G 10=1 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 9 (by omega)
    have hG9 := base.admissible_G.2.2.1 9 (by omega)
    change (G 9+DecimalDigits.carry G 9)/10=1
    omega
  have hg10 : G 10=9 ∨ G 10=10 := by
    rcases hmodes with modes | modes
    · exact Or.inl modes.2.1
    · exact Or.inr modes.2.1
  have hgl11 : DecimalDigits.carry G 11=1 := by
    change SevenColumn.carry (G 10) (DecimalDigits.carry G 10)=1
    rw [hgl10]
    rcases hg10 with h9 | h10
    · rw [h9]
      all_goals decide +kernel
    · rw [h10]
      all_goals decide +kernel
  have hGF11 := (eThreeNinthFolded% nongrowing_emission) G L 11 base.admissible_G
    h11L base.mode_G
  simp only [Nat.reduceAdd] at hGF11
  rw [base.map_GF 11 h11L,hgl11] at hGF11
  have heModes :
      (DecimalDigits.carry H (L-11)=0 ∧ DecimalDigits.carry G (L-11)=1 ∧
        E 10=1+DecimalDigits.carry F (L-11)) ∨
      (DecimalDigits.carry H (L-11)=1 ∧
        E 10=3+2*DecimalDigits.carry G (L-11)+DecimalDigits.carry F (L-11)) := by
    rcases hmodes with modes | modes
    · exact Or.inl ⟨modes.1,modes.2.2.1,modes.2.2.2.2⟩
    · exact Or.inr ⟨modes.1,modes.2.2.2⟩
  have he := next_e_bounds (G 11) (F 11) (E 10)
    (DecimalDigits.carry H (L-12)) (DecimalDigits.carry G (L-12))
    (DecimalDigits.carry F (L-12)) (DecimalDigits.carry H (L-11))
    (DecimalDigits.carry G (L-11)) (DecimalDigits.carry F (L-11))
    hhr12 hgr12 hfr12
    (by simpa only [hh11] using hHrev11)
    (by simpa only [hh11] using hHG11) hGrev11 hGF11 hFrev11 heModes
  have hqr9 := (eThreeNinthFolded% port_bit) q K 9 incoming.q_admissible
  have hqr10 := (eThreeNinthFolded% port_bit) q K 10 incoming.q_admissible
  have hqr11 := (eThreeNinthFolded% port_bit) q K 11 incoming.q_admissible
  have hqr12 := (eThreeNinthFolded% port_bit) q K 12 incoming.q_admissible
  have hql10 : DecimalDigits.carry q 10=DecimalDigits.carry q (K-9) := by
    have hb := DecimalDigits.carry_bounded q K incoming.q_admissible.2.2.1 9 (by omega)
    change (q 9+DecimalDigits.carry q 9)/10=DecimalDigits.carry q (K-9)
    rw [hq9]
    have hcases : DecimalDigits.carry q (K-9)=0 ∨
      DecimalDigits.carry q (K-9)=1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]
      omega
    · rw [h1]
      omega
  have hQrev9 := (eThreeNinthFolded% reverse_frame) q K 9 incoming.q_admissible (by omega)
  have hQrev10 := (eThreeNinthFolded% reverse_frame) q K 10 incoming.q_admissible (by omega)
  have hQrev11 := (eThreeNinthFolded% reverse_frame) q K 11 incoming.q_admissible h11K
  have hJrev11 := (eThreeNinthFolded% reverse_frame) j S 11 incoming.j_admissible h11S
  simp only [Nat.reduceAdd] at hQrev9 hQrev10 hQrev11 hJrev11
  have hQJ10 := (eThreeNinthFolded% growing_emission) q K 10 incoming.q_admissible
    (by omega) (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ10
  rw [incoming.map_qj 10 (by omega),hj10,hql10,hq9] at hQJ10
  obtain ⟨hq10,hql11small⟩ := growing_source_balance 8 3
    (DecimalDigits.carry q (K-9)) (q 10)
    (DecimalDigits.carry q (K-10)) (DecimalDigits.carry q (K-11))
    (by decide) (by decide) hqr9
    (by have bound := incoming.q_admissible.2.2.1 10 (by omega); omega) hqr10 hqr11
    (by simpa only [hq9] using hQrev9) (by simpa only [Nat.reduceAdd] using hQJ10) hQrev10
  have hql11 : DecimalDigits.carry q 11=DecimalDigits.carry q (K-10) := by
    change SevenColumn.carry (q 10) (DecimalDigits.carry q 10)=_
    rw [hql10]
    exact hql11small
  have hJbalance : 2+7=
      SevenColumn.lowDigit (j 11) 1+SevenColumn.lowDigit (2+9*1)
        (DecimalDigits.carry j (S-11)) := by
    simpa only [hi11,Nat.reduceMul,Nat.reduceAdd] using hJI11
  obtain ⟨hj11shape,hjl12small⟩ := growing_source_balance 2 7 1 (j 11)
    (DecimalDigits.carry j (S-11)) (DecimalDigits.carry j (S-12))
    (by decide) (by decide) (by decide)
    (by have bound := incoming.j_admissible.2.2.1 11 h11S; omega) hjr11 hjr12
    (by simpa only [hj10,Nat.reduceMul,Nat.reduceAdd] using hJrev10)
    hJbalance hJrev11
  have hQJ11 := (eThreeNinthFolded% growing_emission) q K 11 incoming.q_admissible
    h11K (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ11
  rw [incoming.map_qj 11 h11S,hql11,hq10] at hQJ11
  have hJbounds := growing_output_bounds 3 (DecimalDigits.carry q (K-10))
    (j 11) (q 11) (DecimalDigits.carry q (K-11)) hqr10 hqr11
    (by simpa only [hq10] using hQrev10) hQJ11
  have hjr11zero : DecimalDigits.carry j (S-11)=0 := by omega
  have hj11 : j 11=7 := by omega
  have hjl12 : DecimalDigits.carry j 12=0 := by
    change SevenColumn.carry (j 11) (DecimalDigits.carry j 11)=0
    rw [hjl11]
    exact hjl12small.trans hjr11zero
  obtain ⟨hq11,hql12small⟩ := growing_source_balance 3 4
    (DecimalDigits.carry q (K-10)) (q 11)
    (DecimalDigits.carry q (K-11)) (DecimalDigits.carry q (K-12))
    (by decide) (by decide) hqr10 (by have bound := incoming.q_admissible.2.2.1 11 h11K; omega) hqr11 hqr12
    (by simpa only [hq10] using hQrev10)
    (by simpa only [hj11,Nat.reduceAdd] using hQJ11) hQrev11
  have hql12 : DecimalDigits.carry q 12=DecimalDigits.carry q (K-11) := by
    change SevenColumn.carry (q 11) (DecimalDigits.carry q 11)=_
    rw [hql11]
    exact hql12small
  exact ⟨history,hi11,hir12one,hh11,hj10,hj11,hjr11zero,hjl12,
    hq10,hq11,hql11,hql12,he⟩

theorem actual_ten_eighteen_low_one_eleventh_original_ninth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=1) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 11=9 ∧ DecimalDigits.carry (columnSum i L) (L-12)=1 ∧
    columnSum h L 11=9 ∧
    2≤columnSum e L 10 ∧ columnSum e L 10≤5 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    5≤columnSum c V 10 ∧ columnSum c V 10≤8 ∧
    K0=V ∧ Canonical (orbit 196 (t+7)) s W0 ∧
    ∃ terminal bb dd rr : Nat → Nat,
      Canonical (orbit 196 (t+3)) terminal V ∧
      Canonical (orbit 196 (t+4)) bb V ∧
      Canonical (orbit 196 (t+5)) dd V ∧
      Canonical (orbit 196 (t+6)) rr V ∧
      (∀ k, k<V → columnSum terminal V k=columnSum c V k) ∧
      OriginalJZeroSuccessorFrame V W0
        (columnSum terminal V) (columnSum bb V) (columnSum dd V)
        (columnSum rr V) (columnSum s W0) ∧
      columnSum rr V 8=3 ∧
      ((columnSum rr V 9=5 ∧ columnSum s W0 9=8) ∨
       (columnSum rr V 9=6 ∧ columnSum s W0 9=9)) := by
  have saved := history
  obtain ⟨_old,hir11,hh10,modes,_oldELo,_oldEHi,hCvalue,_oldCLo,_oldCHi,
    hKV,hSactual,terminal,bb,dd,rr,hCactual,hBactual,hDactual,hRactual,
    hcolumns,successors,hR8,ninthCases⟩ :=
    actual_ten_eighteen_low_one_tenth_original_ninth
      t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7 hi10
  have incomingHistory := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  obtain ⟨j,S,q,K,ba,bb0,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth,incoming⟩ := incomingHistory.2
  obtain ⟨_same,hj8,hj9,hjl10,hjr10,_hir10,_hi10bound,_hh9,hg9⟩ :=
    ten_eighteen_boundary_word R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb0 bc bd be bf bg bh x y z v0 w n ninth hi7 incoming hi9
  have hq9 : columnSum q K 9=8+9*DecimalDigits.carry (columnSum q K) (K-9) := by
    rcases incoming with small | high
    · have hrelation := small.2.2.1
      omega
    · have hj8high := high.1
      omega
  have fields := low_one_eleventh_word R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb0 bc bd be bf bg bh x y z v0 w n ninth (by omega)
    hi10 hir11 hh10 (by omega) hj9 hjl10 hjr10 hq9 modes
  obtain ⟨_same,hi11,hir12,hh11,_j10,_j11,_jr11,_jl12,
    _q10,_q11,_ql11,_ql12,heLo,heHi⟩ := fields
  have hcLo : 5≤columnSum c V 10 := by omega
  have hcHi : columnSum c V 10≤8 := by omega
  have pairs : (columnSum rr V 9=5 ∧ columnSum s W0 9=8) ∨
      (columnSum rr V 9=6 ∧ columnSum s W0 9=9) := by
    unfold LowOneOriginalNinthCases at ninthCases
    rcases ninthCases with four | fiveSix | seven | eight | nine
    · omega
    · exact Or.inl ⟨fiveSix.2.1,fiveSix.2.2⟩
    · rcases seven.2.1 with hr5 | hr6
      · exact Or.inl ⟨hr5,by omega⟩
      · exact Or.inr ⟨hr6,by omega⟩
    · exact Or.inr ⟨eight.2.1,eight.2.2⟩
    · omega
  exact ⟨saved,hi11,hir12,hh11,heLo,heHi,hCvalue,hcLo,hcHi,
    hKV,hSactual,terminal,bb,dd,rr,hCactual,hBactual,hDactual,hRactual,
    hcolumns,successors,hR8,pairs⟩

#print axioms low_one_eleventh_word
#print axioms actual_ten_eighteen_low_one_eleventh_original_ninth

end Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh
