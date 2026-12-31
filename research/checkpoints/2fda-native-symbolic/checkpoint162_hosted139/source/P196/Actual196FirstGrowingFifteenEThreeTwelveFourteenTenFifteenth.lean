import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext
import P196.GrowingZeroReverseNineTailObstruction

/-!
The SAME actual I12=14,I13=10 branch has I14=5. Four original nongrowing
maps give two next-column shapes. The first would force I15=0,J15=9,
zero reverse ports at16 and lower carry1, contradicting the accepted
whole-word growing source-nine obstruction on the SAME incoming J→I map.
The remaining shape forces I15=H15=G15=F15=E15=9. This is a finite
continuation; the surviving actual history is not excluded.
The copied lower-port setup and ten-column helper receive no new credit.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourteenTenFifteenth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext
private theorem ten_column_reverse_ports
    (bi bh bg bf : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ih : 1=SevenColumn.lowDigit 10 1+SevenColumn.lowDigit 10 bi)
    (hg : 4=SevenColumn.lowDigit 1 1+SevenColumn.lowDigit 1 bh)
    (gf : 9=SevenColumn.lowDigit 4 1+SevenColumn.lowDigit 4 bg)
    (fe : 9=SevenColumn.lowDigit 9 1+SevenColumn.lowDigit 9 bf) :
    bi=0 ∧ bh=1 ∧ bg=0 ∧ bf=0 := by
  unfold SevenColumn.lowDigit at *
  omega

private theorem fourteen_shapes
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2) (hbe : be<2)
    (rh : SevenColumn.carry h bh=1) (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0) (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit 5 1+SevenColumn.lowDigit 5 bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (h=11 ∧ g=2 ∧ f=4 ∧ e=9 ∧ bi=0 ∧ bh=0 ∧ bg=0 ∧ bf=0 ∧ be=0) ∨
    (h=12 ∧ g=4 ∧ f=9 ∧ e=9 ∧ bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=0 ∧ be=0) := by
  have _reverse_hypotheses := And.intro rh rg
  have hic : bi=0 ∨ bi=1 := by omega
  have hhc : bh=0 ∨ bh=1 := by omega
  have hgc : bg=0 ∨ bg=1 := by omega
  have hfc : bf=0 ∨ bf=1 := by omega
  have hec : be=0 ∨ be=1 := by omega
  rcases hic with rfl | rfl <;> rcases hhc with rfl | rfl <;>
    rcases hgc with rfl | rfl <;> rcases hfc with rfl | rfl <;>
    rcases hec with rfl | rfl
  all_goals
    unfold SevenColumn.lowDigit SevenColumn.carry at *
    omega

private theorem zero_fifteenth_forces_zero
    (i h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2) (hbe : be<2)
    (ri : SevenColumn.carry i bi=0) (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0) (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    i=0 ∧ bi=0 := by
  have _ports := And.intro hbi (And.intro hbh (And.intro hbg (And.intro hbf hbe)))
  have hi10 : i+bi<10 := by unfold SevenColumn.carry at ri; omega
  have hh10 : h+bh<10 := by unfold SevenColumn.carry at rh; omega
  have hg10 : g+bg<10 := by unfold SevenColumn.carry at rg; omega
  have hf10 : f+bf<10 := by unfold SevenColumn.carry at rf; omega
  have he10 : e+be<10 := by unfold SevenColumn.carry at re; omega
  have il : SevenColumn.lowDigit i 0=i := by
    unfold SevenColumn.lowDigit
    omega
  have ib : SevenColumn.lowDigit i bi=i+bi := Nat.mod_eq_of_lt hi10
  have gb : SevenColumn.lowDigit g bg=g+bg := Nat.mod_eq_of_lt hg10
  have gl : SevenColumn.lowDigit g 0=g := by
    unfold SevenColumn.lowDigit
    omega
  have fb : SevenColumn.lowDigit f bf=f+bf := Nat.mod_eq_of_lt hf10
  have fl : SevenColumn.lowDigit f 0=f := by
    unfold SevenColumn.lowDigit
    omega
  rw [il,ib] at ih
  rw [gl,gb] at gf
  rw [fl,fb] at fe
  have hg2 : g≤2 := by omega
  by_cases hh9 : h=9
  · have hbh0 : bh=0 := by omega
    have hg9 : g=9 := by simpa [hh9,hbh0,SevenColumn.lowDigit] using hg
    omega
  · have hh8 : h≤8 := by omega
    have hl : SevenColumn.lowDigit h 1=h+1 := by
      unfold SevenColumn.lowDigit
      omega
    have hb : SevenColumn.lowDigit h bh=h+bh := Nat.mod_eq_of_lt hh10
    rw [hl,hb] at hg
    omega

private theorem zero_incoming_middle
    (j w : Nat) (hj : j≤18) (hw : w<2)
    (he : 0=SevenColumn.lowDigit j 1+SevenColumn.lowDigit 10 w) :
    j=9 ∧ w=0 := by
  unfold SevenColumn.lowDigit at *
  omega

private theorem one_fifteenth_forces_nine
    (i h g f e bi bh bg bf be : Nat)
    (hi : i≤10)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2) (hbe : be<2)
    (ri : SevenColumn.carry i bi=1) (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=1) (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    i=9 ∧ h=9 ∧ g=9 ∧ f=9 ∧ e=9 ∧
    bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=0 ∧ be=0 := by
  have _port_hypotheses := And.intro hbi (And.intro hbh (And.intro hbg (And.intro hbf hbe)))
  have hi9 : i=9 ∨ i=10 := by
    unfold SevenColumn.carry at ri
    omega
  rcases hi9 with rfl | rfl
  · have hbi1 : bi=1 := by
      unfold SevenColumn.carry at ri
      omega
    have hh9 : h=9 := by simpa [hbi1,SevenColumn.lowDigit] using ih
    have hbh0 : bh=0 := by
      rw [hh9] at rh
      unfold SevenColumn.carry at rh
      omega
    have hg9 : g=9 := by simpa [hh9,hbh0,SevenColumn.lowDigit] using hg
    have hbg1 : bg=1 := by
      rw [hg9] at rg
      unfold SevenColumn.carry at rg
      omega
    have hf9 : f=9 := by simpa [hg9,hbg1,SevenColumn.lowDigit] using gf
    have hbf0 : bf=0 := by
      rw [hf9] at rf
      unfold SevenColumn.carry at rf
      omega
    have he9 : e=9 := by simpa [hf9,hbf0,SevenColumn.lowDigit] using fe
    have hbe0 : be=0 := by
      rw [he9] at re
      unfold SevenColumn.carry at re
      omega
    exact ⟨rfl,hh9,hg9,hf9,he9,hbi1,hbh0,hbg1,hbf0,hbe0⟩
  · have hh1 : h≤1 := by
      unfold SevenColumn.lowDigit at ih
      omega
    have hg4 : g≤4 := by
      unfold SevenColumn.lowDigit at hg
      omega
    unfold SevenColumn.carry at rg
    omega

theorem refine_fourteen_ten_fifteenth
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    I 14=5 ∧ j 14=10 ∧ H 14=12 ∧ G 14=4 ∧ F 14=9 ∧ E 14=9 ∧
    I 15=9 ∧ H 15=9 ∧ G 15=9 ∧ F 15=9 ∧ E 15=9 ∧
    DecimalDigits.carry I (L-16)=1 ∧ DecimalDigits.carry H (L-16)=0 ∧
    DecimalDigits.carry G (L-16)=1 ∧ DecimalDigits.carry F (L-16)=0 ∧
    DecimalDigits.carry E (L-16)=0 := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h12K,h12S,h12L,_h12N,_h12M,_h12V⟩ := history.twelfth_widths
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
  have _previous_E_lower := hel12
  have refined := refine_fourteen_arm R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n history hi12
  obtain ⟨_saved,_hincoming,hh12,hg12,hf12,he12,_ha12,_hp12,_hc12,hnext13⟩ := refined
  have hvalues : H 13=1 ∧ G 13=4 ∧ F 13=9 ∧ E 13=9 := by
    rcases hnext13 with h9 | h10 | h11 | h14
    · have hb := h9.1
      omega
    · exact h10.2
    · have hb := h11.1
      omega
    · have hb := h14.1
      omega
  obtain ⟨hh13,hg13,hf13,he13⟩ := hvalues
  have _retained_E12 := he12
  have hKS := incoming.width_qj
  have hSL := incoming.width_ji
  have h13S : 13<S := by omega
  have h13L : 13<L := by omega
  have h14L : 14<L := by omega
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
  have hIH13 := (eThreeSevenFolded% nongrowing_emission) I L 13
    base.admissible_I h13L base.mode_I
  simp only [Nat.reduceAdd] at hIH13
  rw [base.map_IH 13 h13L,hil13,hi13,hh13] at hIH13
  have hHG13 := (eThreeSevenFolded% nongrowing_emission) H L 13
    base.admissible_H h13L base.mode_H
  simp only [Nat.reduceAdd] at hHG13
  rw [base.map_HG 13 h13L,hhl13,hh13,hg13] at hHG13
  have hGF13 := (eThreeSevenFolded% nongrowing_emission) G L 13
    base.admissible_G h13L base.mode_G
  simp only [Nat.reduceAdd] at hGF13
  rw [base.map_GF 13 h13L,hgl13,hg13,hf13] at hGF13
  have hFE13 := (eThreeSevenFolded% nongrowing_emission) F L 13
    base.admissible_F h13L base.mode_F
  simp only [Nat.reduceAdd] at hFE13
  rw [base.map_FE 13 h13L,hfl13,hf13,he13] at hFE13
  obtain ⟨_hiR14,hhR14,hgR14,hfR14⟩ := ten_column_reverse_ports
    (DecimalDigits.carry I (L-14)) (DecimalDigits.carry H (L-14))
    (DecimalDigits.carry G (L-14)) (DecimalDigits.carry F (L-14))
    ((eThreeSevenFolded% port_bit) I L 14 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 14 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 14 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 14 base.admissible_F)
    hIH13 hHG13 hGF13 hFE13
  have hil14 : DecimalDigits.carry I 14=1 := by
    change SevenColumn.carry (I 13) (DecimalDigits.carry I 13)=1
    rw [hi13,hil13]
    all_goals decide +kernel
  have hhl14 : DecimalDigits.carry H 14=0 := by
    change SevenColumn.carry (H 13) (DecimalDigits.carry H 13)=0
    rw [hh13,hhl13]
    all_goals decide +kernel
  have hgl14 : DecimalDigits.carry G 14=0 := by
    change SevenColumn.carry (G 13) (DecimalDigits.carry G 13)=0
    rw [hg13,hgl13]
    all_goals decide +kernel
  have hfl14 : DecimalDigits.carry F 14=1 := by
    change SevenColumn.carry (F 13) (DecimalDigits.carry F 13)=1
    rw [hf13,hfl13]
    all_goals decide +kernel
  obtain ⟨_kept,hj13,hq13,hi14,hj14⟩ := refine_fourteen_ten_next
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  have hj0 : j 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.source_seven
  have hKne13 : K≠13 := by
    intro hk
    have hs : S=14 := by omega
    have heq := incoming.j_admissible.2.2.2.1 0 incoming.j_admissible.1
    simp only [hs,Nat.sub_zero,Nat.reduceSub] at heq
    omega
  have hKne14 : K≠14 := by
    intro hk
    have heq := incoming.q_admissible.2.2.2.1 0 incoming.q_admissible.1
    simp only [hk,Nat.sub_zero,Nat.reduceSub] at heq
    rcases hq13 with hq3 | hq12 | hq14 <;> omega
  have h14K : 14<K := by omega
  have h15S : 15<S := by omega
  have h15L : 15<L := by omega
  have hEr12 := (eThreeSevenFolded% reverse_frame) E L 12 base.admissible_E h12L
  simp only [Nat.reduceAdd] at hEr12
  rw [her12,he12] at hEr12
  have heR13 : DecimalDigits.carry E (L-13)=0 := by
    have hb := (eThreeSevenFolded% port_bit) E L 13 base.admissible_E
    unfold SevenColumn.carry at hEr12
    omega
  have hEr13 := (eThreeSevenFolded% reverse_frame) E L 13 base.admissible_E h13L
  simp only [Nat.reduceAdd] at hEr13
  rw [heR13,he13] at hEr13
  have heR14 : DecimalDigits.carry E (L-14)=0 := by
    have hb := (eThreeSevenFolded% port_bit) E L 14 base.admissible_E
    unfold SevenColumn.carry at hEr13
    omega
  have hHr14 := (eThreeSevenFolded% reverse_frame) H L 14 base.admissible_H h14L
  simp only [Nat.reduceAdd] at hHr14
  rw [hhR14] at hHr14
  have hGr14 := (eThreeSevenFolded% reverse_frame) G L 14 base.admissible_G h14L
  simp only [Nat.reduceAdd] at hGr14
  rw [hgR14] at hGr14
  have hFr14 := (eThreeSevenFolded% reverse_frame) F L 14 base.admissible_F h14L
  simp only [Nat.reduceAdd] at hFr14
  rw [hfR14] at hFr14
  have hEr14 := (eThreeSevenFolded% reverse_frame) E L 14 base.admissible_E h14L
  simp only [Nat.reduceAdd] at hEr14
  rw [heR14] at hEr14
  have hIH14 := (eThreeSevenFolded% nongrowing_emission) I L 14
    base.admissible_I h14L base.mode_I
  simp only [Nat.reduceAdd] at hIH14
  rw [base.map_IH 14 h14L,hil14,hi14] at hIH14
  have hHG14 := (eThreeSevenFolded% nongrowing_emission) H L 14
    base.admissible_H h14L base.mode_H
  simp only [Nat.reduceAdd] at hHG14
  rw [base.map_HG 14 h14L,hhl14] at hHG14
  have hGF14 := (eThreeSevenFolded% nongrowing_emission) G L 14
    base.admissible_G h14L base.mode_G
  simp only [Nat.reduceAdd] at hGF14
  rw [base.map_GF 14 h14L,hgl14] at hGF14
  have hFE14 := (eThreeSevenFolded% nongrowing_emission) F L 14
    base.admissible_F h14L base.mode_F
  simp only [Nat.reduceAdd] at hFE14
  rw [base.map_FE 14 h14L,hfl14] at hFE14
  have shapes := fourteen_shapes (H 14) (G 14) (F 14) (E 14)
    (DecimalDigits.carry I (L-15)) (DecimalDigits.carry H (L-15))
    (DecimalDigits.carry G (L-15)) (DecimalDigits.carry F (L-15))
    (DecimalDigits.carry E (L-15))
    ((eThreeSevenFolded% port_bit) I L 15 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 15 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 15 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 15 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 15 base.admissible_E)
    hHr14 hGr14 hFr14 hEr14 hIH14 hHG14 hGF14 hFE14
  have hil15 : DecimalDigits.carry I 15=0 := by
    change SevenColumn.carry (I 14) (DecimalDigits.carry I 14)=0
    rw [hi14,hil14]
    all_goals decide +kernel
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 14 (by omega)
    unfold SevenColumn.carry
    omega
  have hJI15 := (eThreeSevenFolded% growing_emission) j S 15
    incoming.j_admissible h15S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI15
  rw [incoming.map_ji 15 h15L,hjl15,hj14] at hJI15
  have hi15le : I 15≤10 := by
    have hb := (eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible
    unfold SevenColumn.lowDigit at hJI15
    omega
  rcases shapes with low | high
  · obtain ⟨hh14,hg14,hf14,_he14,hiR15,hhR15,hgR15,hfR15,heR15⟩ := low
    have hhl15 : DecimalDigits.carry H 15=1 := by
      change SevenColumn.carry (H 14) (DecimalDigits.carry H 14)=1
      rw [hh14,hhl14]
      all_goals decide +kernel
    have hgl15 : DecimalDigits.carry G 15=0 := by
      change SevenColumn.carry (G 14) (DecimalDigits.carry G 14)=0
      rw [hg14,hgl14]
      all_goals decide +kernel
    have hfl15 : DecimalDigits.carry F 15=0 := by
      change SevenColumn.carry (F 14) (DecimalDigits.carry F 14)=0
      rw [hf14,hfl14]
      all_goals decide +kernel
    have hIr15 := (eThreeSevenFolded% reverse_frame) I L 15 base.admissible_I h15L
    simp only [Nat.reduceAdd] at hIr15
    rw [hiR15] at hIr15
    have hHr15 := (eThreeSevenFolded% reverse_frame) H L 15 base.admissible_H h15L
    simp only [Nat.reduceAdd] at hHr15
    rw [hhR15] at hHr15
    have hGr15 := (eThreeSevenFolded% reverse_frame) G L 15 base.admissible_G h15L
    simp only [Nat.reduceAdd] at hGr15
    rw [hgR15] at hGr15
    have hFr15 := (eThreeSevenFolded% reverse_frame) F L 15 base.admissible_F h15L
    simp only [Nat.reduceAdd] at hFr15
    rw [hfR15] at hFr15
    have hEr15 := (eThreeSevenFolded% reverse_frame) E L 15 base.admissible_E h15L
    simp only [Nat.reduceAdd] at hEr15
    rw [heR15] at hEr15
    have hIH15 := (eThreeSevenFolded% nongrowing_emission) I L 15
      base.admissible_I h15L base.mode_I
    simp only [Nat.reduceAdd] at hIH15
    rw [base.map_IH 15 h15L,hil15] at hIH15
    have hHG15 := (eThreeSevenFolded% nongrowing_emission) H L 15
      base.admissible_H h15L base.mode_H
    simp only [Nat.reduceAdd] at hHG15
    rw [base.map_HG 15 h15L,hhl15] at hHG15
    have hGF15 := (eThreeSevenFolded% nongrowing_emission) G L 15
      base.admissible_G h15L base.mode_G
    simp only [Nat.reduceAdd] at hGF15
    rw [base.map_GF 15 h15L,hgl15] at hGF15
    have hFE15 := (eThreeSevenFolded% nongrowing_emission) F L 15
      base.admissible_F h15L base.mode_F
    simp only [Nat.reduceAdd] at hFE15
    rw [base.map_FE 15 h15L,hfl15] at hFE15
    obtain ⟨hi15,hiR16⟩ := zero_fifteenth_forces_zero
      (I 15) (H 15) (G 15) (F 15) (E 15)
      (DecimalDigits.carry I (L-16)) (DecimalDigits.carry H (L-16))
      (DecimalDigits.carry G (L-16)) (DecimalDigits.carry F (L-16))
      (DecimalDigits.carry E (L-16))
      ((eThreeSevenFolded% port_bit) I L 16 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 16 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 16 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 16 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 16 base.admissible_E)
      hIr15 hHr15 hGr15 hFr15 hEr15 hIH15 hHG15 hGF15 hFE15
    have hzero := hJI15
    rw [hi15] at hzero
    obtain ⟨hj15,hjR15⟩ := zero_incoming_middle (j 15) (DecimalDigits.carry j (S-15))
      (incoming.j_admissible.2.2.1 15 h15S)
      ((eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible) hzero
    have hJr15 := (eThreeSevenFolded% reverse_frame) j S 15 incoming.j_admissible h15S
    simp only [Nat.reduceAdd] at hJr15
    rw [hjR15,hj15] at hJr15
    have hjR16 : DecimalDigits.carry j (S-16)=0 := by
      have hb := (eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible
      unfold SevenColumn.carry at hJr15
      omega
    have hSne16 : S≠16 := by
      intro hs
      have heq := incoming.j_admissible.2.2.2.1 0 incoming.j_admissible.1
      simp only [hs,Nat.sub_zero,Nat.reduceSub] at heq
      omega
    have h16S : 16<S := by omega
    have hjl16 : DecimalDigits.carry j 16=1 := by
      change SevenColumn.carry (j 15) (DecimalDigits.carry j 15)=1
      rw [hj15,hjl15]
      all_goals decide +kernel
    exact (GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
      j I S L 16 incoming.j_admissible base.admissible_I incoming.width_ji
      incoming.map_ji incoming.grow_j (by decide) h16S
      (by simpa using hj15) hjl16 hjR16 hiR16).elim
  · obtain ⟨hh14,hg14,hf14,he14,hiR15,hhR15,hgR15,hfR15,heR15⟩ := high
    have hhl15 : DecimalDigits.carry H 15=1 := by
      change SevenColumn.carry (H 14) (DecimalDigits.carry H 14)=1
      rw [hh14,hhl14]
      all_goals decide +kernel
    have hgl15 : DecimalDigits.carry G 15=0 := by
      change SevenColumn.carry (G 14) (DecimalDigits.carry G 14)=0
      rw [hg14,hgl14]
      all_goals decide +kernel
    have hfl15 : DecimalDigits.carry F 15=1 := by
      change SevenColumn.carry (F 14) (DecimalDigits.carry F 14)=1
      rw [hf14,hfl14]
      all_goals decide +kernel
    have hIr15 := (eThreeSevenFolded% reverse_frame) I L 15 base.admissible_I h15L
    simp only [Nat.reduceAdd] at hIr15
    rw [hiR15] at hIr15
    have hHr15 := (eThreeSevenFolded% reverse_frame) H L 15 base.admissible_H h15L
    simp only [Nat.reduceAdd] at hHr15
    rw [hhR15] at hHr15
    have hGr15 := (eThreeSevenFolded% reverse_frame) G L 15 base.admissible_G h15L
    simp only [Nat.reduceAdd] at hGr15
    rw [hgR15] at hGr15
    have hFr15 := (eThreeSevenFolded% reverse_frame) F L 15 base.admissible_F h15L
    simp only [Nat.reduceAdd] at hFr15
    rw [hfR15] at hFr15
    have hEr15 := (eThreeSevenFolded% reverse_frame) E L 15 base.admissible_E h15L
    simp only [Nat.reduceAdd] at hEr15
    rw [heR15] at hEr15
    have hIH15 := (eThreeSevenFolded% nongrowing_emission) I L 15
      base.admissible_I h15L base.mode_I
    simp only [Nat.reduceAdd] at hIH15
    rw [base.map_IH 15 h15L,hil15] at hIH15
    have hHG15 := (eThreeSevenFolded% nongrowing_emission) H L 15
      base.admissible_H h15L base.mode_H
    simp only [Nat.reduceAdd] at hHG15
    rw [base.map_HG 15 h15L,hhl15] at hHG15
    have hGF15 := (eThreeSevenFolded% nongrowing_emission) G L 15
      base.admissible_G h15L base.mode_G
    simp only [Nat.reduceAdd] at hGF15
    rw [base.map_GF 15 h15L,hgl15] at hGF15
    have hFE15 := (eThreeSevenFolded% nongrowing_emission) F L 15
      base.admissible_F h15L base.mode_F
    simp only [Nat.reduceAdd] at hFE15
    rw [base.map_FE 15 h15L,hfl15] at hFE15
    obtain ⟨hi15,hh15,hg15,hf15,he15,hiR16,hhR16,hgR16,hfR16,heR16⟩ :=
      one_fifteenth_forces_nine
        (I 15) (H 15) (G 15) (F 15) (E 15)
        (DecimalDigits.carry I (L-16)) (DecimalDigits.carry H (L-16))
        (DecimalDigits.carry G (L-16)) (DecimalDigits.carry F (L-16))
        (DecimalDigits.carry E (L-16))
        hi15le
        ((eThreeSevenFolded% port_bit) I L 16 base.admissible_I)
        ((eThreeSevenFolded% port_bit) H L 16 base.admissible_H)
        ((eThreeSevenFolded% port_bit) G L 16 base.admissible_G)
        ((eThreeSevenFolded% port_bit) F L 16 base.admissible_F)
        ((eThreeSevenFolded% port_bit) E L 16 base.admissible_E)
        hIr15 hHr15 hGr15 hFr15 hEr15 hIH15 hHG15 hGF15 hFE15
    exact ⟨history,hi14,hj14,hh14,hg14,hf14,he14,hi15,hh15,hg15,hf15,he15,
      hiR16,hhR16,hgR16,hfR16,heR16⟩

theorem actual_fourteen_ten_fifteenth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧ columnSum i L 14=5 ∧ columnSum i L 15=9 := by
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
  have result := refine_fourteen_ten_fifteenth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  exact ⟨saved,result.2.1,result.2.2.2.2.2.2.2.1⟩

end Actual196FirstGrowingFifteenEThreeTwelveFourteenTenFifteenth

#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenFifteenth.refine_fourteen_ten_fifteenth
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenFifteenth.actual_fourteen_ten_fifteenth
