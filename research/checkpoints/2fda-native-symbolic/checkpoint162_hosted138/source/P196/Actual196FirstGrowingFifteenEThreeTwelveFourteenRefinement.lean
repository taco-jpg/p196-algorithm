import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth

/-!
Retain the complete SAME actual history in the selected I12=14 arm.
Its four nongrowing maps force a full column of nines, and the following
column retains four correlated possibilities. No global contradiction is claimed.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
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


private theorem incoming_twelve_fourteen
    (q j u z w : Nat) (hq : q≤18) (hj : j≤18)
    (hu : u<2) (hz : z<2) (hw : w<2)
    (hqj : j=SevenColumn.lowDigit q u+
      SevenColumn.lowDigit (5+9*u) (SevenColumn.carry q z))
    (hji : 14=SevenColumn.lowDigit j 0+
      SevenColumn.lowDigit 8 (SevenColumn.carry j w)) :
    (j=6 ∧ (q=1 ∨ q=10)) ∨ (j=15 ∧ q=9 ∧ u=0 ∧ z=1) := by
  have hcq : SevenColumn.carry q z<2 := by
    unfold SevenColumn.carry
    omega
  have hcj : SevenColumn.carry j w<2 := by
    unfold SevenColumn.carry
    omega
  have huc : u=0 ∨ u=1 := by omega
  have hqc : SevenColumn.carry q z=0 ∨ SevenColumn.carry q z=1 := by omega
  have hjc : SevenColumn.carry j w=0 ∨ SevenColumn.carry j w=1 := by omega
  have hjcases : j=6 ∨ j=15 := by
    rcases hjc with hjw | hjw
    · left
      rw [hjw] at hji
      unfold SevenColumn.lowDigit at hji
      unfold SevenColumn.carry at hjw
      omega
    · right
      rw [hjw] at hji
      unfold SevenColumn.lowDigit at hji
      unfold SevenColumn.carry at hjw
      omega
  rcases hjcases with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    rcases huc with rfl | rfl
    all_goals
      rcases hqc with hqz | hqz
      · left
        rw [hqz] at hqj
        unfold SevenColumn.lowDigit at hqj
        unfold SevenColumn.carry at hqz
        omega
      · right
        rw [hqz] at hqj
        unfold SevenColumn.lowDigit at hqj
        unfold SevenColumn.carry at hqz
        omega
  · rcases huc with rfl | rfl
    · rcases hqc with hqz | hqz
      · exfalso
        rw [hqz] at hqj
        unfold SevenColumn.lowDigit at hqj
        omega
      · have hq9 : q=9 := by
          rw [hqz] at hqj
          unfold SevenColumn.lowDigit at hqj
          omega
        have hz1 : z=1 := by
          rw [hq9] at hqz
          unfold SevenColumn.carry at hqz
          omega
        exact Or.inr ⟨rfl,hq9,rfl,hz1⟩
    · exfalso
      rcases hqc with hqz | hqz <;>
        rw [hqz] at hqj <;>
        unfold SevenColumn.lowDigit at hqj <;> omega

private theorem nongrowing_fourteen_nines
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (hbf : bf<2) (hbe : be<2)
    (ri : SevenColumn.carry 14 bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit 14 0+SevenColumn.lowDigit 14 bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    bi=1 ∧ h=9 ∧ bh=0 ∧ g=9 ∧ bg=0 ∧ f=9 ∧ bf=0 ∧ e=9 ∧ be=0 := by
  unfold SevenColumn.lowDigit SevenColumn.carry at *
  have hh0 : h+bh<10 := by omega
  have hg0 : g+bg<10 := by omega
  have hf0 : f+bf<10 := by omega
  have he0 : e+be<10 := by omega
  have hh89 : 8≤h ∧ h≤9 := by omega
  have hh9 : h=9 := by
    by_cases h9 : h=9
    · exact h9
    · have hh8 : h=8 := by omega
      rw [hh8] at hg
      have hm : (8+bh)%10=8+bh := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hg
      simp only [Nat.reduceAdd,Nat.reduceMod] at hg
      omega
  have hbi1 : bi=1 := by omega
  have hbh0 : bh=0 := by omega
  have hg9 : g=9 := by
    simpa only [hh9,hbh0,Nat.reduceAdd,Nat.reduceMod] using hg
  have hbg0 : bg=0 := by omega
  have hf9 : f=9 := by
    simpa only [hg9,hbg0,Nat.reduceAdd,Nat.reduceMod] using gf
  have hbf0 : bf=0 := by omega
  have he9 : e=9 := by
    simpa only [hf9,hbf0,Nat.reduceAdd,Nat.reduceMod] using fe
  have hbe0 : be=0 := by omega
  exact ⟨hbi1,hh9,hbh0,hg9,hbg0,hf9,hbf0,he9,hbe0⟩

private theorem nongrowing_fourteen_following
    (i h g f e bi bh bg bf be : Nat)
    (hi : i≤18)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (hbf : bf<2) (hbe : be<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (i=9 ∧ h=0 ∧ g=1 ∧
      ((f=3 ∧ (e=7 ∨ e=8)) ∨ (f=4 ∧ e=9))) ∨
    (i=10 ∧ h=1 ∧ g=4 ∧ f=9 ∧ e=9) ∨
    (i=11 ∧ h=4 ∧ g=9 ∧ f=9 ∧ e=9) ∨
    (i=14 ∧ h=9 ∧ g=9 ∧ f=9 ∧ e=9) := by
  unfold SevenColumn.lowDigit SevenColumn.carry at *
  have hh0 : h+bh<10 := by omega
  have hg0 : g+bg<10 := by omega
  have hf0 : f+bf<10 := by omega
  have he0 : e+be<10 := by omega
  by_cases hh9 : h=9
  · have hbh0 : bh=0 := by omega
    have hg9 : g=9 := by
      simpa only [hh9,hbh0,Nat.reduceAdd,Nat.reduceMod] using hg
    have hbg0 : bg=0 := by omega
    have hf9 : f=9 := by
      simpa only [hg9,hbg0,Nat.reduceAdd,Nat.reduceMod] using gf
    have hbf0 : bf=0 := by omega
    have he9 : e=9 := by
      simpa only [hf9,hbf0,Nat.reduceAdd,Nat.reduceMod] using fe
    omega
  · have hh8 : h≤8 := by omega
    have hm1 : (h+1)%10=h+1 := Nat.mod_eq_of_lt (by omega)
    have hmb : (h+bh)%10=h+bh := Nat.mod_eq_of_lt hh0
    rw [hm1,hmb] at hg
    by_cases hg9 : g=9
    · have hh4 : h=4 := by omega
      have hbg0 : bg=0 := by omega
      have hf9 : f=9 := by
        simpa only [hg9,hbg0,Nat.reduceAdd,Nat.reduceMod] using gf
      have hbf0 : bf=0 := by omega
      have he9 : e=9 := by
        simpa only [hf9,hbf0,Nat.reduceAdd,Nat.reduceMod] using fe
      omega
    · have hg8 : g≤8 := by omega
      have gm1 : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have gmb : (g+bg)%10=g+bg := Nat.mod_eq_of_lt hg0
      rw [gm1,gmb] at gf
      by_cases hf9 : f=9
      · have hg4 : g=4 := by omega
        have hh1 : h=1 := by omega
        have hbf0 : bf=0 := by omega
        have he9 : e=9 := by
          simpa only [hf9,hbf0,Nat.reduceAdd,Nat.reduceMod] using fe
        omega
      · have hf8 : f≤8 := by omega
        have fm1 : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
        have fmb : (f+bf)%10=f+bf := Nat.mod_eq_of_lt hf0
        rw [fm1,fmb] at fe
        have hf4 : f≤4 := by omega
        have hg1 : g=1 := by omega
        have hh0' : h=0 := by omega
        omega

theorem refine_fourteen_arm
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    ((j 12=6 ∧ (q 12=1 ∨ q 12=10)) ∨
      (j 12=15 ∧ q 12=9 ∧ DecimalDigits.carry q (K-11)=0 ∧
        DecimalDigits.carry q (K-13)=1)) ∧
    H 12=9 ∧ G 12=9 ∧ F 12=9 ∧ E 12=9 ∧
    A 12=18 ∧ P 12=18 ∧ C 12=18 ∧
    ((I 13=9 ∧ H 13=0 ∧ G 13=1 ∧
      ((F 13=3 ∧ (E 13=7 ∨ E 13=8)) ∨ (F 13=4 ∧ E 13=9))) ∨
    (I 13=10 ∧ H 13=1 ∧ G 13=4 ∧ F 13=9 ∧ E 13=9) ∨
    (I 13=11 ∧ H 13=4 ∧ G 13=9 ∧ F 13=9 ∧ E 13=9) ∨
    (I 13=14 ∧ H 13=9 ∧ G 13=9 ∧ F 13=9 ∧ E 13=9)) := by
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
  have hincoming := incoming_twelve_fourteen
    (q 12) (j 12) (DecimalDigits.carry q (K-11))
    (DecimalDigits.carry q (K-13)) (DecimalDigits.carry j (S-13))
    (incoming.q_admissible.2.2.1 12 h12K)
    (incoming.j_admissible.2.2.1 12 h12S)
    ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 13 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) j S 13 incoming.j_admissible) hQJ12 hJI12

  obtain ⟨hir13,hh12,hhr13,hg12,hgr13,hf12,hfr13,he12,her13⟩ :=
    nongrowing_fourteen_nines (H 12) (G 12) (F 12) (E 12)
    (DecimalDigits.carry I (L-13)) (DecimalDigits.carry H (L-13))
    (DecimalDigits.carry G (L-13)) (DecimalDigits.carry F (L-13))
    (DecimalDigits.carry E (L-13))
    ((eThreeSevenFolded% port_bit) I L 13 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 13 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 13 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 13 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 13 base.admissible_E)
    hIr hHr hGr hFr hEr hIH hHG hGF hFE
  have hKS := incoming.width_qj
  have hSL := incoming.width_ji
  have h13L : 13<L := by omega
  have hil13 : DecimalDigits.carry I 13=1 := by
    change SevenColumn.carry (I 12) (DecimalDigits.carry I 12)=1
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
  have hnext := nongrowing_fourteen_following (I 13) (H 13) (G 13) (F 13) (E 13)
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
  obtain ⟨ha12,hp12,hc12⟩ := history.terminal
  have ha : A 12=18 := by omega
  have hp : P 12=18 := by omega
  have hc : C 12=18 := by omega
  exact ⟨history,hincoming,hh12,hg12,hf12,he12,ha,hp,hc,hnext⟩

theorem actual_fourteen_arm_fields
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum h L 12=9 ∧ columnSum g L 12=9 ∧
    columnSum f L 12=9 ∧ columnSum e L 12=9 ∧
    columnSum a N 12=18 ∧ columnSum p M 12=18 ∧ columnSum c V 12=18 ∧
    ((columnSum i L 13=9 ∧ columnSum h L 13=0 ∧ columnSum g L 13=1 ∧
      ((columnSum f L 13=3 ∧ (columnSum e L 13=7 ∨ columnSum e L 13=8)) ∨ (columnSum f L 13=4 ∧ columnSum e L 13=9))) ∨
    (columnSum i L 13=10 ∧ columnSum h L 13=1 ∧ columnSum g L 13=4 ∧ columnSum f L 13=9 ∧ columnSum e L 13=9) ∨
    (columnSum i L 13=11 ∧ columnSum h L 13=4 ∧ columnSum g L 13=9 ∧ columnSum f L 13=9 ∧ columnSum e L 13=9) ∨
    (columnSum i L 13=14 ∧ columnSum h L 13=9 ∧ columnSum g L 13=9 ∧ columnSum f L 13=9 ∧ columnSum e L 13=9)) := by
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
  have result := refine_fourteen_arm R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12
  obtain ⟨_twelve,_incoming,hH,hG,hF,hE,hA,hP,hC,hnext⟩ := result
  exact ⟨saved,hH,hG,hF,hE,hA,hP,hC,hnext⟩

end Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement

#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.refine_fourteen_arm
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement.actual_fourteen_arm_fields
