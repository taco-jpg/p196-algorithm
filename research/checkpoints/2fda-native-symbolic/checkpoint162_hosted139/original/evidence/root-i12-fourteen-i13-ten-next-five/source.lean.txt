import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement

/-!
Under the SAME selected actual history and I12=14,I13=10, three nongrowing maps
leave I14=4 or5. The two original incoming growing maps force J13=4 and
Q13 in3/12/14; their reflected boundaries force the necessary strict widths.
Then J14>=2 excludes I14=4 and forces I14=5,J14=10.
The previous full frame and actual witness tuple are retained.
This finite continuation does not exclude the surviving branch.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext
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

private theorem incoming_fourteen_ten_middle
    (q0 q1 j0 j1 u v z w : Nat)
    (hq : q1≤18) (hj : j1≤18)
    (hu : u<2) (hv : v<2) (hz : z<2) (hw : w<2)
    (hc : (j0=6 ∧ (q0=1 ∨ q0=10)) ∨ (j0=15 ∧ q0=9 ∧ u=0 ∧ v=1))
    (hr : SevenColumn.carry q1 z=v)
    (hqj : j1=SevenColumn.lowDigit q1 (SevenColumn.carry q0 u)+
      SevenColumn.lowDigit q0 v)
    (hji : 10=SevenColumn.lowDigit j1 (SevenColumn.carry j0 0)+
      SevenColumn.lowDigit j0 (SevenColumn.carry j1 w)) :
    j1=4 ∧ (q1=3 ∨ q1=12 ∨ q1=14) := by
  have huc : u=0 ∨ u=1 := by omega
  have hvc : v=0 ∨ v=1 := by omega
  have hjc : SevenColumn.carry j1 w=0 ∨ SevenColumn.carry j1 w=1 := by
    unfold SevenColumn.carry
    omega
  rcases hc with ⟨rfl,hq0⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · rcases hq0 with rfl | rfl <;>
      rcases huc with rfl | rfl <;>
      rcases hvc with rfl | rfl <;>
      rcases hjc with hjb | hjb
    all_goals
      rw [hjb] at hji
      unfold SevenColumn.lowDigit SevenColumn.carry at *
      omega
  · rcases hjc with hjb | hjb
    all_goals
      rw [hjb] at hji
      unfold SevenColumn.lowDigit SevenColumn.carry at *
      omega

private theorem ten_middle_boundary_impossible
    (j w : Nat) (hj : j=6 ∨ j=15) (hw : w<2)
    (he : 10=SevenColumn.lowDigit 10 (SevenColumn.carry j 0)+
      SevenColumn.lowDigit j w) : False := by
  rcases hj with rfl | rfl <;>
    simp_all [SevenColumn.lowDigit,SevenColumn.carry] <;> omega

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

private theorem three_next_maps_four_or_five
    (i h g f bi bh bg bf : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg) :
    i=4 ∨ i=5 := by
  have _ports_preserved : bi<2 ∧ bh<2 ∧ bg<2 ∧ bf<2 := ⟨hbi,hbh,hbg,hbf⟩
  have hi10 : i+bi<10 := by unfold SevenColumn.carry at ri; omega
  have hg10 : g+bg<10 := by unfold SevenColumn.carry at rg; omega
  have hf10 : f+bf<10 := by unfold SevenColumn.carry at rf; omega
  have hhlo : 10≤h+bh := by unfold SevenColumn.carry at rh; omega
  have hhhi : h+bh<20 := by unfold SevenColumn.carry at rh; omega
  have hh9 : 9≤h := by omega
  by_cases heq : h=9
  · have hbh1 : bh=1 := by omega
    have hgeq : g=9 := by
      simpa [heq,hbh1,SevenColumn.lowDigit] using hg
    have hbg0 : bg=0 := by omega
    have hfeq : f=18 := by
      simpa [hgeq,hbg0,SevenColumn.lowDigit] using gf
    omega
  · have hh10 : 10≤h := by omega
    have hlow : SevenColumn.lowDigit h 0=h-10 := by
      unfold SevenColumn.lowDigit
      omega
    have hback : SevenColumn.lowDigit h bh=h+bh-10 := by
      unfold SevenColumn.lowDigit
      omega
    rw [hlow,hback] at hg
    have hg0 : g+0<10 := by omega
    have gl : SevenColumn.lowDigit g 0=g := by
      simpa only [Nat.add_zero] using (Nat.mod_eq_of_lt hg0)
    have gb : SevenColumn.lowDigit g bg=g+bg := Nat.mod_eq_of_lt hg10
    rw [gl,gb] at gf
    have hg4 : g≤4 := by omega
    have hh12 : h≤12 := by omega
    by_cases hieq : i=9
    · have hbi0 : bi=0 := by omega
      have hh_eq : h=9 := by
        simpa [hieq,hbi0,SevenColumn.lowDigit] using ih
      omega
    · have hi8 : i≤8 := by omega
      have hi1 : i+1<10 := by omega
      have il : SevenColumn.lowDigit i 1=i+1 := Nat.mod_eq_of_lt hi1
      have ib : SevenColumn.lowDigit i bi=i+bi := Nat.mod_eq_of_lt hi10
      rw [il,ib] at ih
      omega

private theorem five_after_nontrivial_middle
    (i j w : Nat) (hi : i=4 ∨ i=5) (hj : j≤18)
    (hw : w<2) (hlo : 2≤j)
    (he : i=SevenColumn.lowDigit j 0+
      SevenColumn.lowDigit 4 (SevenColumn.carry j w)) :
    i=5 ∧ j=10 := by
  have hc : SevenColumn.carry j w=0 ∨ SevenColumn.carry j w=1 := by
    unfold SevenColumn.carry
    omega
  rcases hi with rfl | rfl <;> rcases hc with hb | hb
  all_goals
    rw [hb] at he
    unfold SevenColumn.lowDigit SevenColumn.carry at *
    omega

theorem refine_fourteen_ten_next
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    j 13=4 ∧ (q 13=3 ∨ q 13=12 ∨ q 13=14) ∧ I 14=5 ∧ j 14=10 := by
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
  obtain ⟨_saved,hincoming,hh12,hg12,hf12,he12,_ha12,_hp12,_hc12,hnext13⟩ := refined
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
  obtain ⟨hiR14,hhR14,hgR14,hfR14⟩ := ten_column_reverse_ports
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
  have hIr14 := (eThreeSevenFolded% reverse_frame) I L 14 base.admissible_I h14L
  simp only [Nat.reduceAdd] at hIr14
  rw [hiR14] at hIr14
  have hHr14 := (eThreeSevenFolded% reverse_frame) H L 14 base.admissible_H h14L
  simp only [Nat.reduceAdd] at hHr14
  rw [hhR14] at hHr14
  have hGr14 := (eThreeSevenFolded% reverse_frame) G L 14 base.admissible_G h14L
  simp only [Nat.reduceAdd] at hGr14
  rw [hgR14] at hGr14
  have hFr14 := (eThreeSevenFolded% reverse_frame) F L 14 base.admissible_F h14L
  simp only [Nat.reduceAdd] at hFr14
  rw [hfR14] at hFr14
  have hIH14 := (eThreeSevenFolded% nongrowing_emission) I L 14
    base.admissible_I h14L base.mode_I
  simp only [Nat.reduceAdd] at hIH14
  rw [base.map_IH 14 h14L,hil14] at hIH14
  have hHG14 := (eThreeSevenFolded% nongrowing_emission) H L 14
    base.admissible_H h14L base.mode_H
  simp only [Nat.reduceAdd] at hHG14
  rw [base.map_HG 14 h14L,hhl14] at hHG14
  have hGF14 := (eThreeSevenFolded% nongrowing_emission) G L 14
    base.admissible_G h14L base.mode_G
  simp only [Nat.reduceAdd] at hGF14
  rw [base.map_GF 14 h14L,hgl14] at hGF14
  have hi14cases := three_next_maps_four_or_five (I 14) (H 14) (G 14) (F 14)
    (DecimalDigits.carry I (L-15)) (DecimalDigits.carry H (L-15))
    (DecimalDigits.carry G (L-15)) (DecimalDigits.carry F (L-15))
    ((eThreeSevenFolded% port_bit) I L 15 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 15 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 15 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 15 base.admissible_F)
    hIr14 hHr14 hGr14 hFr14 hIH14 hHG14 hGF14
  have hjl12 : DecimalDigits.carry j 12=0 := by
    change SevenColumn.carry (j 11) (DecimalDigits.carry j 11)=0
    rw [hj11]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 11 (by omega)
    unfold SevenColumn.carry
    omega
  have hjl13 : DecimalDigits.carry j 13=SevenColumn.carry (j 12) 0 := by
    change SevenColumn.carry (j 12) (DecimalDigits.carry j 12)=_
    rw [hjl12]
  have hJI13 := (eThreeSevenFolded% growing_emission) j S 13
    incoming.j_admissible h13S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI13
  rw [incoming.map_ji 13 h13L,hjl13,hi13] at hJI13
  have hj12cases : j 12=6 ∨ j 12=15 := by
    rcases hincoming with hc | hc
    · exact Or.inl hc.1
    · exact Or.inr hc.1
  have hj0 : j 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
  have hKne13 : K≠13 := by
    intro hK13
    have hS14 : S=14 := by omega
    have hs := incoming.j_admissible.2.2.2.1 0 incoming.j_admissible.1
    simp only [hS14,Nat.sub_zero,Nat.reduceSub] at hs
    have hjlast : j 13=10 := hs.symm.trans hj0
    have hbad := hJI13
    rw [hjlast] at hbad
    exact ten_middle_boundary_impossible (j 12)
      (DecimalDigits.carry j (S-13)) hj12cases
      ((eThreeSevenFolded% port_bit) j S 13 incoming.j_admissible) hbad
  have h13K : 13<K := by omega
  have hql13 : DecimalDigits.carry q 13=
      SevenColumn.carry (q 12) (DecimalDigits.carry q (K-11)) := by
    change SevenColumn.carry (q 12) (DecimalDigits.carry q 12)=_
    rw [eleven.source_eleventh.2]
  have hQr13 := (eThreeSevenFolded% reverse_frame) q K 13 incoming.q_admissible h13K
  have hJr13 := (eThreeSevenFolded% reverse_frame) j S 13 incoming.j_admissible h13S
  simp only [Nat.reduceAdd] at hQr13 hJr13
  have hQJ13 := (eThreeSevenFolded% growing_emission) q K 13
    incoming.q_admissible h13K (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ13
  rw [incoming.map_qj 13 h13S,hql13] at hQJ13
  rw [←hJr13] at hJI13
  obtain ⟨hj13,hq13⟩ := incoming_fourteen_ten_middle (q 12) (q 13) (j 12) (j 13)
    (DecimalDigits.carry q (K-11)) (DecimalDigits.carry q (K-13))
    (DecimalDigits.carry q (K-14)) (DecimalDigits.carry j (S-14))
    (incoming.q_admissible.2.2.1 13 h13K)
    (incoming.j_admissible.2.2.1 13 h13S)
    ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 13 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 14 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) j S 14 incoming.j_admissible)
    hincoming hQr13 hQJ13 hJI13
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.source_seven
  have hKne14 : K≠14 := by
    intro hK14
    have hs := incoming.q_admissible.2.2.2.1 0 incoming.q_admissible.1
    simp only [hK14,Nat.sub_zero,Nat.reduceSub] at hs
    rw [hq0] at hs
    rcases hq13 with hc | hc | hc <;> omega
  have h14K : 14<K := by omega
  have h14S : 14<S := by omega
  have hQJ14 := (eThreeSevenFolded% growing_emission) q K 14
    incoming.q_admissible h14K (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ14
  rw [incoming.map_qj 14 h14S] at hQJ14
  have hpreviousLower : 2≤SevenColumn.lowDigit (q 13) (DecimalDigits.carry q (K-14)) := by
    have hb := (eThreeSevenFolded% port_bit) q K 14 incoming.q_admissible
    rcases hq13 with hc | hc | hc <;> rw [hc] <;>
      unfold SevenColumn.lowDigit <;> omega
  have hj14lo : 2≤j 14 := by omega
  have hjl14 : DecimalDigits.carry j 14=0 := by
    change SevenColumn.carry (j 13) (DecimalDigits.carry j 13)=0
    rw [hj13]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 13 (by omega)
    unfold SevenColumn.carry
    omega
  have hJr14 := (eThreeSevenFolded% reverse_frame) j S 14 incoming.j_admissible h14S
  simp only [Nat.reduceAdd] at hJr14
  have hJI14 := (eThreeSevenFolded% growing_emission) j S 14
    incoming.j_admissible h14S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI14
  rw [incoming.map_ji 14 h14L,hjl14,hj13,←hJr14] at hJI14
  obtain ⟨hi14,hj14⟩ := five_after_nontrivial_middle (I 14) (j 14)
    (DecimalDigits.carry j (S-15)) hi14cases
    (incoming.j_admissible.2.2.1 14 h14S)
    ((eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible)
    hj14lo hJI14
  exact ⟨history,hj13,hq13,hi14,hj14⟩

theorem actual_fourteen_ten_next
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧ columnSum i L 14=5 := by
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
  have result := refine_fourteen_ten_next R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  exact ⟨saved,result.2.2.2.1⟩

end Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext

#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.refine_fourteen_ten_next
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext.actual_fourteen_ten_next
