import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth

/-!
Conditional SAME-history continuation of I9=7 under I12=9.
The incoming maps retain q12=5 or14 with J12=10, then force I13=9,J13=8.
The exact earlier records and unselected alternatives remain.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveNinePair
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sevenTwelfthAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
    (`Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth ++ n.getId)))

private theorem rejected_twelve_fourteen_forcing_counterexample :
    (5:Nat)≤18 ∧ (10:Nat)≤18 ∧ (0:Nat)<2 ∧
    (10:Nat)=SevenColumn.lowDigit 5 0+
      SevenColumn.lowDigit 5 (SevenColumn.carry 5 0) ∧
    (9:Nat)=SevenColumn.lowDigit 10 0+
      SevenColumn.lowDigit 8 (SevenColumn.carry 10 0) ∧
    (5:Nat)≠14 := by
  decide +kernel

private theorem incoming_twelve_nine
    (q j u z w : Nat) (hq : q≤18) (hj : j≤18)
    (hu : u<2) (hz : z<2) (hw : w<2)
    (hqj : j=SevenColumn.lowDigit q u+
      SevenColumn.lowDigit (5+9*u) (SevenColumn.carry q z))
    (hji : 9=SevenColumn.lowDigit j 0+
      SevenColumn.lowDigit 8 (SevenColumn.carry j w)) :
    q=5+9*SevenColumn.carry q z ∧ j=10 ∧
      SevenColumn.carry q u=SevenColumn.carry q z := by
  have hqbit : SevenColumn.carry q z=0 ∨ SevenColumn.carry q z=1 := by
    unfold SevenColumn.carry
    omega
  have hjbit : SevenColumn.carry j w=0 ∨ SevenColumn.carry j w=1 := by
    unfold SevenColumn.carry
    omega
  have hubit : u=0 ∨ u=1 := by omega
  rcases hubit with rfl | rfl <;>
    rcases hqbit with hqb | hqb <;>
    rcases hjbit with hjb | hjb
  all_goals
    rw [hqb] at hqj ⊢
    rw [hjb] at hji
    unfold SevenColumn.lowDigit SevenColumn.carry at *
    omega


private theorem incoming_thirteen_nine
    (q j i u z w : Nat) (hq : q≤18) (hj : j≤18)
    (hu : u<2) (hz : z<2) (hw : w<2)
    (hi : i=9 ∨ i=10 ∨ i=12 ∨ i=14)
    (hqj : j=SevenColumn.lowDigit q u+
      SevenColumn.lowDigit (5+9*u) (SevenColumn.carry q z))
    (hji : i=SevenColumn.lowDigit j 1+
      SevenColumn.lowDigit 10 (SevenColumn.carry j w)) :
    i=9 ∧ j=8 ∧ q=3+9*SevenColumn.carry q z ∧
      SevenColumn.carry q u=SevenColumn.carry q z := by
  have hqbit : SevenColumn.carry q z=0 ∨ SevenColumn.carry q z=1 := by
    unfold SevenColumn.carry
    omega
  have hjbit : SevenColumn.carry j w=0 ∨ SevenColumn.carry j w=1 := by
    unfold SevenColumn.carry
    omega
  have hubit : u=0 ∨ u=1 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hubit with rfl | rfl <;>
    rcases hqbit with hqb | hqb <;>
    rcases hjbit with hjb | hjb
  all_goals
    rw [hqb] at hqj ⊢
    rw [hjb] at hji
    unfold SevenColumn.lowDigit SevenColumn.carry at *
    omega


private theorem nongrowing_nines
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (hbf : bf<2) (hbe : be<2)
    (ri : SevenColumn.carry 9 bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit 9 0+SevenColumn.lowDigit 9 bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    bi=1 ∧ h=9 ∧ bh=0 ∧ g=9 ∧ bg=0 ∧ f=9 ∧ bf=0 ∧ e=9 ∧ be=0 := by
  unfold SevenColumn.lowDigit SevenColumn.carry at *
  omega

structure FifteenEThreeTwelveNinePairFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n
  selected_twelfth : I 12=9
  thirteenth_widths : 13<K ∧ 13<S ∧ 13<L ∧ 13<N ∧ 13<M ∧ 13<V
  incoming_twelfth : q 12=5+9*DecimalDigits.carry q (K-12) ∧ j 12=10
  twelfth_rows : H 12=9 ∧ G 12=9 ∧ F 12=9 ∧ E 12=9 ∧ A 12=18 ∧ P 12=18 ∧ C 12=18
  thirteenth_rows : I 13=9 ∧ j 13=8 ∧ H 13=9 ∧ G 13=9 ∧ F 13=9 ∧ E 13=9 ∧ A 13=18 ∧ P 13=18 ∧ C 13=18
  reverse_fourteenth :
    DecimalDigits.carry I (L-14)=1 ∧
    DecimalDigits.carry H (L-14)=0 ∧
    DecimalDigits.carry G (L-14)=0 ∧
    DecimalDigits.carry F (L-14)=0 ∧
    DecimalDigits.carry E (L-14)=0
  source_thirteenth :
    q 13=3+9*DecimalDigits.carry q (K-13) ∧
    DecimalDigits.carry q 14=DecimalDigits.carry q (K-13)

theorem refine_fifteen_e_three_twelve_nine_pair
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=9) :
    FifteenEThreeTwelveNinePairFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h12K,h12S,h12L,h12N,h12M,h12V⟩ := history.twelfth_widths
  obtain ⟨hi10,_hir11,hh10,_hj10,_hjr10⟩ := eleven.selected_tenth
  obtain ⟨hj11,hi11,hir12,_hjr11⟩ := eleven.incoming_eleventh
  obtain ⟨hh11,hhr12,hg11,hgr12,hf11,hfr12,he11,her12⟩ :=
    eleven.nongrowing_eleventh
  obtain ⟨_hir10,hh9,_hhr10,hg9,_hgr10,hf9,_hfr10,he9,
    _ha9,_hp9,_hcases⟩ := prior.seven_ninth tenth.selected_ninth
  obtain ⟨_hhr11,hg10,_hgr11,hf10,_hfr11,he10,_her11⟩ :=
    tenth.tail_nongrowing
  have htwelve := Or.resolve_left following.following_cases (by
    intro hnine
    have hbad : (12:Nat)=9 := prior.selected_terminal.symm.trans hnine.1
    cases hbad)
  obtain ⟨_hc8,_hp8,_ha8,he8,hf8,hib9,hhb9,_hgb9,_hfb9,_hpb9,
    _hi4,_hi7⟩ := htwelve
  have hg8 : G 8=15 := by
    rw [following.g_eighth,hib9,hhb9]
    all_goals decide +kernel
  have hil12 : DecimalDigits.carry I 12=0 := by
    change SevenColumn.carry (I 11)
      (SevenColumn.carry (I 10) (DecimalDigits.carry I 10))=0
    rw [hi11,hi10]
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 10 (by omega)
    unfold SevenColumn.carry
    omega
  have hhl12 : DecimalDigits.carry H 12=1 := by
    change SevenColumn.carry (H 11) (SevenColumn.carry (H 10)
      (SevenColumn.carry (H 9) (DecimalDigits.carry H 9)))=1
    rw [hh11,hh10,hh9]
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 9 (by omega)
    unfold SevenColumn.carry
    omega
  have hgl12 : DecimalDigits.carry G 12=1 := by
    change SevenColumn.carry (G 11) (SevenColumn.carry (G 10)
      (SevenColumn.carry (G 9) (SevenColumn.carry (G 8)
        (DecimalDigits.carry G 8))))=1
    rw [hg11,hg10,hg9,hg8]
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 8 (by omega)
    unfold SevenColumn.carry
    omega
  have hfl12 : DecimalDigits.carry F 12=1 := by
    change SevenColumn.carry (F 11) (SevenColumn.carry (F 10)
      (SevenColumn.carry (F 9) (SevenColumn.carry (F 8)
        (DecimalDigits.carry F 8))))=1
    rw [hf11,hf10,hf9,hf8]
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 8 (by omega)
    unfold SevenColumn.carry
    omega
  have hel12 : DecimalDigits.carry E 12=0 := by
    change SevenColumn.carry (E 11) (SevenColumn.carry (E 10)
      (SevenColumn.carry (E 9) (SevenColumn.carry (E 8)
        (DecimalDigits.carry E 8))))=0
    rw [he11,he10,he9,he8]
    have hb := DecimalDigits.carry_bounded E L base.admissible_E.2.2.1 8 (by omega)
    unfold SevenColumn.carry
    omega
  have hIr := (eThreeSevenFolded% reverse_frame) I L 12 base.admissible_I h12L
  have hHr := (eThreeSevenFolded% reverse_frame) H L 12 base.admissible_H h12L
  have hGr := (eThreeSevenFolded% reverse_frame) G L 12 base.admissible_G h12L
  have hFr := (eThreeSevenFolded% reverse_frame) F L 12 base.admissible_F h12L
  have hEr := (eThreeSevenFolded% reverse_frame) E L 12 base.admissible_E h12L
  simp only [Nat.reduceAdd] at hIr hHr hGr hFr hEr
  rw [hir12] at hIr
  rw [hhr12] at hHr
  rw [hgr12] at hGr
  rw [hfr12] at hFr
  rw [her12] at hEr
  have hIH := (eThreeSevenFolded% nongrowing_emission) I L 12
    base.admissible_I h12L base.mode_I
  have hHG := (eThreeSevenFolded% nongrowing_emission) H L 12
    base.admissible_H h12L base.mode_H
  have hGF := (eThreeSevenFolded% nongrowing_emission) G L 12
    base.admissible_G h12L base.mode_G
  have hFE := (eThreeSevenFolded% nongrowing_emission) F L 12
    base.admissible_F h12L base.mode_F
  simp only [Nat.reduceAdd] at hIH hHG hGF hFE
  rw [base.map_IH 12 h12L,hil12] at hIH
  rw [base.map_HG 12 h12L,hhl12] at hHG
  rw [base.map_GF 12 h12L,hgl12] at hGF
  rw [base.map_FE 12 h12L,hfl12] at hFE
  rw [hi12] at hIr hIH
  obtain ⟨hir13,hh12,hhr13,hg12,hgr13,hf12,hfr13,he12,her13⟩ :=
    nongrowing_nines (H 12) (G 12) (F 12) (E 12)
      (DecimalDigits.carry I (L-13)) (DecimalDigits.carry H (L-13))
      (DecimalDigits.carry G (L-13)) (DecimalDigits.carry F (L-13))
      (DecimalDigits.carry E (L-13))
      ((eThreeSevenFolded% port_bit) I L 13 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 13 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 13 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 13 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 13 base.admissible_E)
      hIr hHr hGr hFr hEr hIH hHG hGF hFE
  obtain ⟨ha12eq,hp12eq,hc12eq⟩ := history.terminal
  have ha12 : A 12=18 := by omega
  have hp12 : P 12=18 := by omega
  have hc12 : C 12=18 := by omega
  have hjl12 : DecimalDigits.carry j 12=0 := by
    change SevenColumn.carry (j 11) (DecimalDigits.carry j 11)=0
    rw [hj11]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 11 (by omega)
    unfold SevenColumn.carry
    omega
  have hQr12 := (eThreeSevenFolded% reverse_frame) q K 12 incoming.q_admissible h12K
  have hJr12 := (eThreeSevenFolded% reverse_frame) j S 12 incoming.j_admissible h12S
  simp only [Nat.reduceAdd] at hQr12 hJr12
  have hQJ12 := (eThreeSevenFolded% growing_emission) q K 12
    incoming.q_admissible h12K (by decide) incoming.grow_q
  have hJI12 := (eThreeSevenFolded% growing_emission) j S 12
    incoming.j_admissible h12S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hQJ12 hJI12
  rw [incoming.map_qj 12 h12S,eleven.source_eleventh.1,
    eleven.source_eleventh.2,←hQr12] at hQJ12
  rw [incoming.map_ji 12 h12L,hjl12,hj11,←hJr12,hi12] at hJI12
  obtain ⟨hq12,hj12,hqCarry⟩ := incoming_twelve_nine
    (q 12) (j 12) (DecimalDigits.carry q (K-11))
    (DecimalDigits.carry q (K-13)) (DecimalDigits.carry j (S-13))
    (incoming.q_admissible.2.2.1 12 h12K)
    (incoming.j_admissible.2.2.1 12 h12S)
    ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 13 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) j S 13 incoming.j_admissible) hQJ12 hJI12
  rw [hQr12] at hq12 hqCarry
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.source_seven
  have hKne : K≠13 := by
    intro hK13
    have hs := incoming.q_admissible.2.2.2.1 0 incoming.q_admissible.1
    simp only [hK13,Nat.sub_zero,Nat.reduceSub] at hs
    rw [hq0,hq12] at hs
    omega
  have h13K : 13<K := by omega
  have hKS := incoming.width_qj
  have hSL := incoming.width_ji
  have hLN := base.width_EA
  have hNM := base.width_AP
  have hMV := base.width_PC
  have h13S : 13<S := by omega
  have h13L : 13<L := by omega
  have h13N : 13<N := by omega
  have h13M : 13<M := by omega
  have h13V : 13<V := by omega
  have hil13 : DecimalDigits.carry I 13=0 := by
    change SevenColumn.carry (I 12) (DecimalDigits.carry I 12)=0
    rw [hi12,hil12]
    all_goals decide +kernel
  have hhl13 : DecimalDigits.carry H 13=1 := by
    change SevenColumn.carry (H 12) (DecimalDigits.carry H 12)=1
    rw [hh12,hhl12]
    all_goals decide +kernel
  have hgl13 : DecimalDigits.carry G 13=1 := by
    change SevenColumn.carry (G 12) (DecimalDigits.carry G 12)=1
    rw [hg12,hgl12]
    all_goals decide +kernel
  have hfl13 : DecimalDigits.carry F 13=1 := by
    change SevenColumn.carry (F 12) (DecimalDigits.carry F 12)=1
    rw [hf12,hfl12]
    all_goals decide +kernel
  have hel13 : DecimalDigits.carry E 13=0 := by
    change SevenColumn.carry (E 12) (DecimalDigits.carry E 12)=0
    rw [he12,hel12]
    all_goals decide +kernel
  have hql13 : DecimalDigits.carry q 13=DecimalDigits.carry q (K-12) := by
    change SevenColumn.carry (q 12) (DecimalDigits.carry q 12)=_
    rw [eleven.source_eleventh.2]
    exact hqCarry
  have hjl13 : DecimalDigits.carry j 13=1 := by
    change SevenColumn.carry (j 12) (DecimalDigits.carry j 12)=1
    rw [hj12]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 12 (by omega)
    unfold SevenColumn.carry
    omega
  have hal13 : DecimalDigits.carry A 13=1 := by
    change SevenColumn.carry (A 12) (DecimalDigits.carry A 12)=1
    rw [ha12]
    have hb := DecimalDigits.carry_bounded A N base.admissible_A.2.2.1 12 (by omega)
    unfold SevenColumn.carry
    omega
  have hpl13 : DecimalDigits.carry P 13=1 := by
    change SevenColumn.carry (P 12) (DecimalDigits.carry P 12)=1
    rw [hp12]
    have hb := DecimalDigits.carry_bounded P M base.admissible_P.2.2.1 12 (by omega)
    unfold SevenColumn.carry
    omega
  have hIr13 := (eThreeSevenFolded% reverse_frame) I L 13 base.admissible_I h13L
  simp only [Nat.reduceAdd] at hIr13
  rw [hir13] at hIr13
  have hHr13 := (eThreeSevenFolded% reverse_frame) H L 13 base.admissible_H h13L
  simp only [Nat.reduceAdd] at hHr13
  rw [hhr13] at hHr13
  have hGr13 := (eThreeSevenFolded% reverse_frame) G L 13 base.admissible_G h13L
  simp only [Nat.reduceAdd] at hGr13
  rw [hgr13] at hGr13
  have hFr13 := (eThreeSevenFolded% reverse_frame) F L 13 base.admissible_F h13L
  simp only [Nat.reduceAdd] at hFr13
  rw [hfr13] at hFr13
  have hEr13 := (eThreeSevenFolded% reverse_frame) E L 13 base.admissible_E h13L
  simp only [Nat.reduceAdd] at hEr13
  rw [her13] at hEr13
  have hIH13 := (eThreeSevenFolded% nongrowing_emission) I L 13
    base.admissible_I h13L base.mode_I
  simp only [Nat.reduceAdd] at hIH13
  rw [base.map_IH 13 h13L,hil13] at hIH13
  have hHG13 := (eThreeSevenFolded% nongrowing_emission) H L 13
    base.admissible_H h13L base.mode_H
  simp only [Nat.reduceAdd] at hHG13
  rw [base.map_HG 13 h13L,hhl13] at hHG13
  have hGF13 := (eThreeSevenFolded% nongrowing_emission) G L 13
    base.admissible_G h13L base.mode_G
  simp only [Nat.reduceAdd] at hGF13
  rw [base.map_GF 13 h13L,hgl13] at hGF13
  have hFE13 := (eThreeSevenFolded% nongrowing_emission) F L 13
    base.admissible_F h13L base.mode_F
  simp only [Nat.reduceAdd] at hFE13
  rw [base.map_FE 13 h13L,hfl13] at hFE13
  obtain ⟨hcases13,_heLo13,_heHi13⟩ :=
    (sevenTwelfthAccepted% four_nongrowing_low_ports)
      (I 13) (H 13) (G 13) (F 13) (E 13)
      (DecimalDigits.carry I (L-14)) (DecimalDigits.carry H (L-14))
      (DecimalDigits.carry G (L-14)) (DecimalDigits.carry F (L-14))
      (DecimalDigits.carry E (L-14))
      (base.admissible_I.2.2.1 13 h13L)
      ((eThreeSevenFolded% port_bit) I L 14 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 14 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 14 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 14 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 14 base.admissible_E)
      hIr13 hHr13 hGr13 hFr13 hEr13 hIH13 hHG13 hGF13 hFE13
  have hQr13 := (eThreeSevenFolded% reverse_frame) q K 13 incoming.q_admissible h13K
  have hJr13 := (eThreeSevenFolded% reverse_frame) j S 13 incoming.j_admissible h13S
  simp only [Nat.reduceAdd] at hQr13 hJr13
  have hQJ13 := (eThreeSevenFolded% growing_emission) q K 13
    incoming.q_admissible h13K (by decide) incoming.grow_q
  have hJI13 := (eThreeSevenFolded% growing_emission) j S 13
    incoming.j_admissible h13S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hQJ13 hJI13
  rw [incoming.map_qj 13 h13S,hql13,hq12,←hQr13] at hQJ13
  rw [incoming.map_ji 13 h13L,hjl13,hj12,←hJr13] at hJI13
  obtain ⟨hi13,hj13,hq13,hqNext⟩ := incoming_thirteen_nine
    (q 13) (j 13) (I 13) (DecimalDigits.carry q (K-12))
    (DecimalDigits.carry q (K-14)) (DecimalDigits.carry j (S-14))
    (incoming.q_admissible.2.2.1 13 h13K)
    (incoming.j_admissible.2.2.1 13 h13S)
    ((eThreeSevenFolded% port_bit) q K 12 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 14 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) j S 14 incoming.j_admissible)
    hcases13 hQJ13 hJI13
  rw [hQr13] at hq13 hqNext
  have hql14 : DecimalDigits.carry q 14=DecimalDigits.carry q (K-13) := by
    change SevenColumn.carry (q 13) (DecimalDigits.carry q 13)=_
    rw [hql13]
    exact hqNext
  rw [hi13] at hIr13 hIH13
  obtain ⟨hir14,hh13,hhr14,hg13,hgr14,hf13,hfr14,he13,her14⟩ :=
    nongrowing_nines (H 13) (G 13) (F 13) (E 13)
      (DecimalDigits.carry I (L-14)) (DecimalDigits.carry H (L-14))
      (DecimalDigits.carry G (L-14)) (DecimalDigits.carry F (L-14))
      (DecimalDigits.carry E (L-14))
      ((eThreeSevenFolded% port_bit) I L 14 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 14 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 14 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 14 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 14 base.admissible_E)
      hIr13 hHr13 hGr13 hFr13 hEr13 hIH13 hHG13 hGF13 hFE13
  have hAr13 := (eThreeSevenFolded% reverse_frame) A N 13 base.admissible_A h13N
  have hPr13 := (eThreeSevenFolded% reverse_frame) P M 13 base.admissible_P h13M
  simp only [Nat.reduceAdd] at hAr13 hPr13
  have hEA13 := (eThreeSevenFolded% growing_emission) E L 13
    base.admissible_E h13L (by decide) base.mode_E
  have hAP13 := (eThreeSevenFolded% growing_emission) A N 13
    base.admissible_A h13N (by decide) base.mode_A
  have hPC13 := (eThreeSevenFolded% growing_emission) P M 13
    base.admissible_P h13M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA13 hAP13 hPC13
  rw [base.map_EA 13 h13N,hel13,he12,her13] at hEA13
  rw [base.map_AP 13 h13M,hal13,ha12,←hAr13] at hAP13
  rw [base.map_PC 13 h13V,hpl13,hp12,←hPr13] at hPC13
  obtain ⟨ha13eq,hp13eq,hc13eq⟩ :=
    (sevenTwelfthAccepted% growing_terminal_after_nines)
      (E 13) (A 13) (P 13) (C 13)
      (DecimalDigits.carry A (N-14)) (DecimalDigits.carry P (M-14))
      (by omega) (by omega)
      ((eThreeSevenFolded% port_bit) A N 14 base.admissible_A)
      ((eThreeSevenFolded% port_bit) P M 14 base.admissible_P) hEA13 hAP13 hPC13
  have ha13 : A 13=18 := by omega
  have hp13 : P 13=18 := by omega
  have hc13 : C 13=18 := by omega
  exact ⟨history,hi12,⟨h13K,h13S,h13L,h13N,h13M,h13V⟩,
    ⟨hq12,hj12⟩,⟨hh12,hg12,hf12,he12,ha12,hp12,hc12⟩,
    ⟨hi13,hj13,hh13,hg13,hf13,he13,ha13,hp13,hc13⟩,
    ⟨hir14,hhr14,hgr14,hfr14,her14⟩,⟨hq13,hql14⟩⟩

theorem fifteen_e_three_twelve_nine_pair_actual_fields
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=9) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 13=9 ∧ columnSum h L 13=9 ∧
    columnSum g L 13=9 ∧ columnSum f L 13=9 ∧
    columnSum e L 13=9 ∧ columnSum a N 13=18 ∧
    columnSum p M 13=18 ∧ columnSum c V 13=18 := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have result := refine_fifteen_e_three_twelve_nine_pair R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12
  obtain ⟨hi13,_hj13,hh13,hg13,hf13,he13,ha13,hp13,hc13⟩ := result.thirteenth_rows
  exact ⟨saved,hi13,hh13,hg13,hf13,he13,ha13,hp13,hc13⟩

end Actual196FirstGrowingFifteenEThreeTwelveNinePair

#print axioms Actual196FirstGrowingFifteenEThreeTwelveNinePair.refine_fifteen_e_three_twelve_nine_pair
#print axioms Actual196FirstGrowingFifteenEThreeTwelveNinePair.fifteen_e_three_twelve_nine_pair_actual_fields
