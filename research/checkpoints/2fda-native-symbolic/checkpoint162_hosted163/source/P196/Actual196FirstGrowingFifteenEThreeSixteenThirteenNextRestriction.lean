import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSixExclusion

/-!
Refine the SAME k=16 contact13 history without a new entrance premise.
The next coefficient is 7, 8, or 9. In the 8 arm, the next column is 4 and the
source-nine alternative fixes all displayed downstream cells and ports.
The complete word/actual histories remain unchanged; no k=16 closure is claimed.

The contact theorem, I17=4/6 exclusions, middle-width proof, incoming
J setup, balance APIs, and finite-word source-nine tail obstruction are
reused exactly without new credit. The two local I18 alternatives are
retained until the SAME incoming map and accepted whole-word guard remove 2.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem contact_thirteen_next_values
    (i h g bi bh bg : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=1)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh) :
    i=4 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by
  have hi9 : i≤9 := by
    unfold SevenColumn.carry at ri
    omega
  have hh9 : 9≤h := by
    unfold SevenColumn.carry at rh
    omega
  have hg9 : 9≤g := by
    unfold SevenColumn.carry at rg
    omega
  by_cases hiNine : i=9
  · exact Or.inr (Or.inr (Or.inr (Or.inr hiNine)))
  · have hi1 : i+1<10 := by omega
    have hib : i+bi<10 := by
      unfold SevenColumn.carry at ri
      omega
    have him1 : SevenColumn.lowDigit i 1=i+1 := Nat.mod_eq_of_lt hi1
    have himb : SevenColumn.lowDigit i bi=i+bi := Nat.mod_eq_of_lt hib
    rw [him1,himb] at ih
    have hi4 : 4≤i := by omega
    have hne5 : i≠5 := by
      intro hiFive
      have hh11 : 11≤h := by omega
      have hh12 : h≤12 := by omega
      have hhm0 : SevenColumn.lowDigit h 0=h-10 := by
        unfold SevenColumn.lowDigit
        omega
      have hhmb : SevenColumn.lowDigit h bh=h-10+bh := by
        unfold SevenColumn.lowDigit
        omega
      rw [hhm0,hhmb] at hg
      omega
    omega

private theorem thirteen_eight_next_ports
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2) (hbe : be<2)
    (rf : SevenColumn.carry f bf=0) (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit 8 1+SevenColumn.lowDigit 8 bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    h=17 ∧ g=14 ∧ f=9 ∧ e=9 ∧
      bi=0 ∧ bh=0 ∧ bg=0 ∧ bf=0 ∧ be=0 := by
  have _preserved_tail_bounds : bf<2 ∧ be<2 := ⟨hbf,hbe⟩
  have h8b : 8+bi<10 := by omega
  have h8mb : SevenColumn.lowDigit 8 bi=8+bi := Nat.mod_eq_of_lt h8b
  have h8m1 : SevenColumn.lowDigit 8 1=9 := by decide
  rw [h8m1,h8mb] at ih
  have hh17 : 17≤h := by omega
  have hh18 : h≤18 := by omega
  have hhm0 : SevenColumn.lowDigit h 0=h-10 := by
    unfold SevenColumn.lowDigit
    omega
  have hhmb : SevenColumn.lowDigit h bh=h-10+bh := by
    unfold SevenColumn.lowDigit
    omega
  rw [hhm0,hhmb] at hg
  have hg14 : 14≤g := by omega
  have hg17 : g≤17 := by omega
  have hgm1 : SevenColumn.lowDigit g 1=g-9 := by
    unfold SevenColumn.lowDigit
    omega
  have hgmb : SevenColumn.lowDigit g bg=g-10+bg := by
    unfold SevenColumn.lowDigit
    omega
  rw [hgm1,hgmb] at gf
  have hf10 : f+bf<10 := by
    unfold SevenColumn.carry at rf
    omega
  have hf9 : f=9 := by omega
  have hgFourteen : g=14 := by omega
  have hbg0 : bg=0 := by omega
  have hhSeventeen : h=17 := by omega
  have hbh0 : bh=0 := by omega
  have hbi0 : bi=0 := by omega
  have hbf0 : bf=0 := by omega
  have he9 : e=9 := by
    simpa only [hf9,hbf0,SevenColumn.lowDigit] using fe
  have hbe0 : be=0 := by
    rw [he9] at re
    unfold SevenColumn.carry at re
    omega
  exact ⟨hhSeventeen,hgFourteen,hf9,he9,hbi0,hbh0,hbg0,hbf0,hbe0⟩

private theorem zero_reverse_two_or_four
    (i h g f e bi bh bg bf be : Nat)
    (hi2 : 2≤i)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2) (hbe : be<2)
    (ri : SevenColumn.carry i bi=0) (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0) (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (i=2 ∧ h=4 ∧ g=9 ∧ f=9 ∧ e=9 ∧
      bi=0 ∧ bh=0 ∧ bg=0 ∧ bf=0 ∧ be=0) ∨
    (i=4 ∧ h=9 ∧ g=9 ∧ f=9 ∧ e=9 ∧
      bi=1 ∧ bh=0 ∧ bg=0 ∧ bf=0 ∧ be=0) := by
  have _preserved_tail_bounds : bh<2 ∧ bg<2 ∧ bf<2 ∧ be<2 :=
    ⟨hbh,hbg,hbf,hbe⟩
  have him : i<10 := by
    unfold SevenColumn.carry at ri
    omega
  have hib : i+bi<10 := by
    unfold SevenColumn.carry at ri
    omega
  have hih : h=2*i+bi := by
    have he := ih
    simp only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt him,Nat.mod_eq_of_lt hib] at he
    omega
  have hh10 : h+bh<10 := by
    unfold SevenColumn.carry at rh
    omega
  have hg10 : g+bg<10 := by
    unfold SevenColumn.carry at rg
    omega
  have hfirst :
      (i=2 ∧ h=4 ∧ g=9 ∧ bi=0 ∧ bh=0 ∧ bg=0) ∨
      (i=4 ∧ h=9 ∧ g=9 ∧ bi=1 ∧ bh=0 ∧ bg=0) := by
    by_cases hh9 : h=9
    · have hbh0 : bh=0 := by omega
      have hg9 : g=9 := by
        simpa only [hh9,hbh0,SevenColumn.lowDigit] using hg
      have hbg0 : bg=0 := by omega
      exact Or.inr ⟨by omega,hh9,hg9,by omega,hbh0,hbg0⟩
    · have hh1 : h+1<10 := by omega
      have hhm1 : SevenColumn.lowDigit h 1=h+1 := Nat.mod_eq_of_lt hh1
      have hhmb : SevenColumn.lowDigit h bh=h+bh := Nat.mod_eq_of_lt hh10
      rw [hhm1,hhmb] at hg
      have hh4 : h=4 := by omega
      have hbh0 : bh=0 := by omega
      have hg9 : g=9 := by omega
      have hbg0 : bg=0 := by omega
      exact Or.inl ⟨by omega,hh4,hg9,by omega,hbh0,hbg0⟩
  have hg9 : g=9 := hfirst.elim (fun hcase => hcase.2.2.1)
    (fun hcase => hcase.2.2.1)
  have hbg0 : bg=0 := hfirst.elim (fun hcase => hcase.2.2.2.2.2)
    (fun hcase => hcase.2.2.2.2.2)
  have hf9 : f=9 := by
    simpa only [hg9,hbg0,SevenColumn.lowDigit] using gf
  have hbf0 : bf=0 := by
    rw [hf9] at rf
    unfold SevenColumn.carry at rf
    omega
  have he9 : e=9 := by
    simpa only [hf9,hbf0,SevenColumn.lowDigit] using fe
  have hbe0 : be=0 := by
    rw [he9] at re
    unfold SevenColumn.carry at re
    omega
  rcases hfirst with hfirst|hfirst
  · obtain ⟨hiTwo,hhFour,_hgNine,hbiZero,hbhZero,_hbgZero⟩ := hfirst
    exact Or.inl ⟨hiTwo,hhFour,hg9,hf9,he9,hbiZero,hbhZero,hbg0,hbf0,hbe0⟩
  · obtain ⟨hiFour,hhNine,_hgNine,hbiOne,hbhZero,_hbgZero⟩ := hfirst
    exact Or.inr ⟨hiFour,hhNine,hg9,hf9,he9,hbiOne,hbhZero,hbg0,hbf0,hbe0⟩

private theorem growing_two_after_three
    (D p r s : Nat)
    (hD : D<19) (hp : p<2) (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry D s=r)
    (he : 2=SevenColumn.lowDigit D p+SevenColumn.lowDigit (3+9*p) r) :
    D=9 ∧ SevenColumn.carry D p=1 ∧ s=0 := by
  have _preserved_reverse_bound : s<2 := hs
  have hp1 : p=1 := by
    by_cases hp0 : p=0
    · have hm : 3+r<10 := by omega
      have hmb : SevenColumn.lowDigit 3 r=3+r := Nat.mod_eq_of_lt hm
      have heq := he
      simp only [hp0,Nat.mul_zero,Nat.add_zero,hmb] at heq
      omega
    · omega
  have hprev : SevenColumn.lowDigit (3+9*p) r=2+r := by
    rw [hp1]
    change (12+r)%10=2+r
    omega
  rw [hprev] at he
  have hr0 : r=0 := by omega
  have hmod : (D+1)%10=0 := by
    have heq := he
    rw [hp1] at heq
    unfold SevenColumn.lowDigit at heq
    omega
  have hD9 : D=9 := by omega
  have hs0 : s=0 := by
    rw [hD9,hr0] at hreverse
    unfold SevenColumn.carry at hreverse
    omega
  refine ⟨hD9,?_,hs0⟩
  rw [hD9,hp1]
  all_goals decide +kernel

theorem refine_sixteen_thirteen_next
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    (I 17=7 ∨ I 17=8 ∨ I 17=9) ∧
    (I 17=8 →
      H 17=17 ∧ G 17=14 ∧ F 17=9 ∧ E 17=9 ∧
      DecimalDigits.carry I (L-18)=0 ∧ DecimalDigits.carry H (L-18)=0 ∧
      DecimalDigits.carry G (L-18)=0 ∧ DecimalDigits.carry F (L-18)=0 ∧
      DecimalDigits.carry E (L-18)=0 ∧
      I 18=4 ∧ H 18=9 ∧ G 18=9 ∧ F 18=9 ∧ E 18=9 ∧
      DecimalDigits.carry I (L-19)=1 ∧ DecimalDigits.carry H (L-19)=0 ∧
      DecimalDigits.carry G (L-19)=0 ∧ DecimalDigits.carry F (L-19)=0 ∧
      DecimalDigits.carry E (L-19)=0) := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  have result := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,
    hi15,_hh15,_hg15,_hf15,_he15,_hir16,_hhr16,_hgr16,_hfr16,_her16,
    h16L,_hcases,k,hk16,hkL,_hkcases,hilk,hhlk,hglk,hflk,
    _hirk,_hhrk,_hgrk,_hfrk,_herk,run,_even,contact13,_contact14,_contact12⟩ := result
  have hk : k=16 := by
    by_cases heq : k=16
    · exact heq
    · have h16k : 16<k := by omega
      have hnine := (run 16 (by omega) h16k).1
      omega
  subst k
  obtain ⟨hh16,hg16,hf16,_he16,hiR17,hhR17,hgR17,hfR17,heR17⟩ :=
    contact13 hi16
  simp only [Nat.reduceAdd] at hiR17 hhR17 hgR17 hfR17 heR17
  have h17L : 17<L := hkL
  have hil17 : DecimalDigits.carry I 17=1 := by
    change SevenColumn.carry (I 16) (DecimalDigits.carry I 16)=1
    rw [hi16,hilk]
    all_goals decide +kernel
  have hhl17 : DecimalDigits.carry H 17=0 := by
    change SevenColumn.carry (H 16) (DecimalDigits.carry H 16)=0
    rw [hh16,hhlk]
    all_goals decide +kernel
  have hgl17 : DecimalDigits.carry G 17=1 := by
    change SevenColumn.carry (G 16) (DecimalDigits.carry G 16)=1
    rw [hg16,hglk]
    all_goals decide +kernel
  have hfl17 : DecimalDigits.carry F 17=1 := by
    change SevenColumn.carry (F 16) (DecimalDigits.carry F 16)=1
    rw [hf16,hflk]
    all_goals decide +kernel
  have hIr17 := (eThreeSevenFolded% reverse_frame) I L 17
    base.admissible_I h17L
  simp only [Nat.reduceAdd] at hIr17
  rw [hiR17] at hIr17
  have hHr17 := (eThreeSevenFolded% reverse_frame) H L 17
    base.admissible_H h17L
  simp only [Nat.reduceAdd] at hHr17
  rw [hhR17] at hHr17
  have hGr17 := (eThreeSevenFolded% reverse_frame) G L 17
    base.admissible_G h17L
  simp only [Nat.reduceAdd] at hGr17
  rw [hgR17] at hGr17
  have hFr17 := (eThreeSevenFolded% reverse_frame) F L 17
    base.admissible_F h17L
  simp only [Nat.reduceAdd] at hFr17
  rw [hfR17] at hFr17
  have hEr17 := (eThreeSevenFolded% reverse_frame) E L 17
    base.admissible_E h17L
  simp only [Nat.reduceAdd] at hEr17
  rw [heR17] at hEr17
  have hIH17 := (eThreeSevenFolded% nongrowing_emission) I L 17
    base.admissible_I h17L base.mode_I
  simp only [Nat.reduceAdd] at hIH17
  rw [base.map_IH 17 h17L,hil17] at hIH17
  have hHG17 := (eThreeSevenFolded% nongrowing_emission) H L 17
    base.admissible_H h17L base.mode_H
  simp only [Nat.reduceAdd] at hHG17
  rw [base.map_HG 17 h17L,hhl17] at hHG17
  have hGF17 := (eThreeSevenFolded% nongrowing_emission) G L 17
    base.admissible_G h17L base.mode_G
  simp only [Nat.reduceAdd] at hGF17
  rw [base.map_GF 17 h17L,hgl17] at hGF17
  have hFE17 := (eThreeSevenFolded% nongrowing_emission) F L 17
    base.admissible_F h17L base.mode_F
  simp only [Nat.reduceAdd] at hFE17
  rw [base.map_FE 17 h17L,hfl17] at hFE17
  have hbI18 := (eThreeSevenFolded% port_bit) I L 18 base.admissible_I
  have hbH18 := (eThreeSevenFolded% port_bit) H L 18 base.admissible_H
  have hbG18 := (eThreeSevenFolded% port_bit) G L 18 base.admissible_G
  have hbF18 := (eThreeSevenFolded% port_bit) F L 18 base.admissible_F
  have hbE18 := (eThreeSevenFolded% port_bit) E L 18 base.admissible_E
  have possible := contact_thirteen_next_values (I 17) (H 17) (G 17)
    (DecimalDigits.carry I (L-18)) (DecimalDigits.carry H (L-18))
    (DecimalDigits.carry G (L-18)) hbI18 hbH18 hbG18
    hIr17 hHr17 hGr17 hIH17 hHG17
  have restricted : I 17=7 ∨ I 17=8 ∨ I 17=9 := by
    rcases possible with hfour|hsix|hseven|height|hnine
    · exact False.elim
        (Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.sixteen_thirteen_four_impossible
          R K S L N M V v r q j I H G F E A P C
          a b c d e f g h x y z v0 w n history hi12 hi13 hi16 hfour)
    · exact False.elim
        (Actual196FirstGrowingFifteenEThreeSixteenThirteenSixExclusion.sixteen_thirteen_six_impossible
          R K S L N M V v r q j I H G F E A P C
          a b c d e f g h x y z v0 w n history hi12 hi13 hi16 hsix)
    · exact Or.inl hseven
    · exact Or.inr (Or.inl height)
    · exact Or.inr (Or.inr hnine)
  refine ⟨history,restricted,?_⟩
  intro hi17
  have hIH8 := hIH17
  rw [hi17] at hIH8
  obtain ⟨hh17,hg17,hf17,he17,hiR18,hhR18,hgR18,hfR18,heR18⟩ :=
    thirteen_eight_next_ports (H 17) (G 17) (F 17) (E 17)
      (DecimalDigits.carry I (L-18)) (DecimalDigits.carry H (L-18))
      (DecimalDigits.carry G (L-18)) (DecimalDigits.carry F (L-18))
      (DecimalDigits.carry E (L-18)) hbI18 hbH18 hbG18 hbF18 hbE18
      hFr17 hEr17 hIH8 hHG17 hGF17 hFE17
  have hSL := incoming.width_ji
  have h18S := (sixteenSixWidth% middle_width) S L j incoming.j_admissible hSL h16L
    incoming.original_j_prefix hj14
  have h17S : 17<S := by omega
  have h16S : 16<S := by omega
  have h15S : 15<S := by omega
  have h15L : 15<L := by omega
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 14 (by omega)
    unfold SevenColumn.carry
    omega
  have hJI15 := (eThreeSevenFolded% growing_emission) j S 15
    incoming.j_admissible h15S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI15
  rw [incoming.map_ji 15 h15L,hjl15,hj14,hi15] at hJI15
  have hJr15 := (eThreeSevenFolded% reverse_frame) j S 15
    incoming.j_admissible h15S
  simp only [Nat.reduceAdd] at hJr15
  have hbJ15 := (eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible
  have hbJ16 := (eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible
  have hbJ17 := (eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible
  have hbJ18 := (eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible
  have hj15bound : j 15<19 := by
    have hb := incoming.j_admissible.2.2.1 15 h15S
    omega
  have hten : SevenColumn.carry (1+9*1) (DecimalDigits.carry j (S-15))=1 := by
    unfold SevenColumn.carry
    omega
  obtain ⟨hj15,hj15carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 8 1 (j 15) (DecimalDigits.carry j (S-15)) (DecimalDigits.carry j (S-16))
      (by decide) (by decide) (by decide) hj15bound hbJ15 hbJ16
      hten hJI15 hJr15
  have hjl16 : DecimalDigits.carry j 16=DecimalDigits.carry j (S-15) := by
    change SevenColumn.carry (j 15) (DecimalDigits.carry j 15)=_
    rw [hjl15]
    exact hj15carry
  have hJI16 := (eThreeSevenFolded% growing_emission) j S 16
    incoming.j_admissible h16S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI16
  rw [incoming.map_ji 16 h16L,hjl16,hj15,hi16] at hJI16
  have hJr16 := (eThreeSevenFolded% reverse_frame) j S 16
    incoming.j_admissible h16S
  simp only [Nat.reduceAdd] at hJr16
  have hj16bound : j 16<19 := by
    have hb := incoming.j_admissible.2.2.1 16 h16S
    omega
  have hprevreverse : SevenColumn.carry (8+9*DecimalDigits.carry j (S-15))
      (DecimalDigits.carry j (S-16))=DecimalDigits.carry j (S-15) := by
    simpa only [hj15] using hJr15
  obtain ⟨hj16,hj16carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      8 5 (DecimalDigits.carry j (S-15)) (j 16)
      (DecimalDigits.carry j (S-16)) (DecimalDigits.carry j (S-17))
      (by decide) (by decide) hbJ15 hj16bound hbJ16 hbJ17
      hprevreverse hJI16 hJr16
  have hjl17 : DecimalDigits.carry j 17=DecimalDigits.carry j (S-16) := by
    change SevenColumn.carry (j 16) (DecimalDigits.carry j 16)=_
    rw [hjl16]
    exact hj16carry
  have hJI17 := (eThreeSevenFolded% growing_emission) j S 17
    incoming.j_admissible h17S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI17
  rw [incoming.map_ji 17 h17L,hjl17,hj16,hi17] at hJI17
  have hJr17 := (eThreeSevenFolded% reverse_frame) j S 17
    incoming.j_admissible h17S
  simp only [Nat.reduceAdd] at hJr17
  have hj17bound : j 17<19 := by
    have hb := incoming.j_admissible.2.2.1 17 h17S
    omega
  have hprevreverse17 :
      SevenColumn.carry (5+9*DecimalDigits.carry j (S-16))
        (DecimalDigits.carry j (S-17))=DecimalDigits.carry j (S-16) := by
    simpa only [hj16] using hJr16
  obtain ⟨hj17,hj17carry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 3 (DecimalDigits.carry j (S-16)) (j 17)
      (DecimalDigits.carry j (S-17)) (DecimalDigits.carry j (S-18))
      (by decide) (by decide) hbJ16 hj17bound hbJ17 hbJ18
      hprevreverse17 hJI17 hJr17
  have hjl18 : DecimalDigits.carry j 18=DecimalDigits.carry j (S-17) := by
    change SevenColumn.carry (j 17) (DecimalDigits.carry j 17)=_
    rw [hjl17]
    exact hj17carry
  have h18L : 18<L := by omega
  have hJI18 := (eThreeSevenFolded% growing_emission) j S 18
    incoming.j_admissible h18S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI18
  rw [incoming.map_ji 18 h18L,hjl18,hj17] at hJI18
  have hprevreverse18 :
      SevenColumn.carry (3+9*DecimalDigits.carry j (S-17))
        (DecimalDigits.carry j (S-18))=DecimalDigits.carry j (S-17) := by
    simpa only [hj17] using hJr17
  have hi18lower : 2≤I 18 := by
    have bound := (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      3 (DecimalDigits.carry j (S-17)) (I 18) (j 18)
      (DecimalDigits.carry j (S-18)) hbJ17 hbJ18 hprevreverse18 hJI18).1
    omega
  have hil18 : DecimalDigits.carry I 18=0 := by
    change SevenColumn.carry (I 17) (DecimalDigits.carry I 17)=0
    rw [hi17,hil17]
    all_goals decide +kernel
  have hhl18 : DecimalDigits.carry H 18=1 := by
    change SevenColumn.carry (H 17) (DecimalDigits.carry H 17)=1
    rw [hh17,hhl17]
    all_goals decide +kernel
  have hgl18 : DecimalDigits.carry G 18=1 := by
    change SevenColumn.carry (G 17) (DecimalDigits.carry G 17)=1
    rw [hg17,hgl17]
    all_goals decide +kernel
  have hfl18 : DecimalDigits.carry F 18=1 := by
    change SevenColumn.carry (F 17) (DecimalDigits.carry F 17)=1
    rw [hf17,hfl17]
    all_goals decide +kernel
  have hIr18 := (eThreeSevenFolded% reverse_frame) I L 18
    base.admissible_I h18L
  simp only [Nat.reduceAdd] at hIr18
  rw [hiR18] at hIr18
  have hHr18 := (eThreeSevenFolded% reverse_frame) H L 18
    base.admissible_H h18L
  simp only [Nat.reduceAdd] at hHr18
  rw [hhR18] at hHr18
  have hGr18 := (eThreeSevenFolded% reverse_frame) G L 18
    base.admissible_G h18L
  simp only [Nat.reduceAdd] at hGr18
  rw [hgR18] at hGr18
  have hFr18 := (eThreeSevenFolded% reverse_frame) F L 18
    base.admissible_F h18L
  simp only [Nat.reduceAdd] at hFr18
  rw [hfR18] at hFr18
  have hEr18 := (eThreeSevenFolded% reverse_frame) E L 18
    base.admissible_E h18L
  simp only [Nat.reduceAdd] at hEr18
  rw [heR18] at hEr18
  have hIH18 := (eThreeSevenFolded% nongrowing_emission) I L 18
    base.admissible_I h18L base.mode_I
  simp only [Nat.reduceAdd] at hIH18
  rw [base.map_IH 18 h18L,hil18] at hIH18
  have hHG18 := (eThreeSevenFolded% nongrowing_emission) H L 18
    base.admissible_H h18L base.mode_H
  simp only [Nat.reduceAdd] at hHG18
  rw [base.map_HG 18 h18L,hhl18] at hHG18
  have hGF18 := (eThreeSevenFolded% nongrowing_emission) G L 18
    base.admissible_G h18L base.mode_G
  simp only [Nat.reduceAdd] at hGF18
  rw [base.map_GF 18 h18L,hgl18] at hGF18
  have hFE18 := (eThreeSevenFolded% nongrowing_emission) F L 18
    base.admissible_F h18L base.mode_F
  simp only [Nat.reduceAdd] at hFE18
  rw [base.map_FE 18 h18L,hfl18] at hFE18
  have nextRows := zero_reverse_two_or_four (I 18) (H 18) (G 18) (F 18) (E 18)
    (DecimalDigits.carry I (L-19)) (DecimalDigits.carry H (L-19))
    (DecimalDigits.carry G (L-19)) (DecimalDigits.carry F (L-19))
    (DecimalDigits.carry E (L-19)) hi18lower
    ((eThreeSevenFolded% port_bit) I L 19 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 19 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 19 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 19 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 19 base.admissible_E)
    hIr18 hHr18 hGr18 hFr18 hEr18 hIH18 hHG18 hGF18 hFE18
  have fourth :
      I 18=4 ∧ H 18=9 ∧ G 18=9 ∧ F 18=9 ∧ E 18=9 ∧
      DecimalDigits.carry I (L-19)=1 ∧ DecimalDigits.carry H (L-19)=0 ∧
      DecimalDigits.carry G (L-19)=0 ∧ DecimalDigits.carry F (L-19)=0 ∧
      DecimalDigits.carry E (L-19)=0 := by
    rcases nextRows with two|four
    · obtain ⟨hi18,_hh18,_hg18,_hf18,_he18,hiR19,
        _hhR19,_hgR19,_hfR19,_heR19⟩ := two
      have hJr18 := (eThreeSevenFolded% reverse_frame) j S 18
        incoming.j_admissible h18S
      simp only [Nat.reduceAdd] at hJr18
      have hbJ19 := (eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible
      have hj18bound : j 18<19 := by
        have hb := incoming.j_admissible.2.2.1 18 h18S
        omega
      rw [hi18] at hJI18
      obtain ⟨hj18,hj18carry,hj19back⟩ := growing_two_after_three (j 18)
        (DecimalDigits.carry j (S-17)) (DecimalDigits.carry j (S-18))
        (DecimalDigits.carry j (S-19)) hj18bound hbJ17 hbJ18 hbJ19 hJr18 hJI18
      have hjl19 : DecimalDigits.carry j 19=1 := by
        change SevenColumn.carry (j 18) (DecimalDigits.carry j 18)=1
        rw [hjl18]
        exact hj18carry
      have h19S : 19<S := by
        by_cases hlt : 19<S
        · exact hlt
        · have hS : S=19 := by omega
          have hj0 : j 0=10 := by
            have hhead := congrArg (fun xs : List Nat => xs.headD 0)
              incoming.original_j_prefix
            exact hhead
          have href := incoming.j_admissible.2.2.2.1 0 (by omega)
          rw [hS] at href
          change j 0=j 18 at href
          omega
      exact False.elim
        (GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
          j I S L 19 incoming.j_admissible base.admissible_I hSL incoming.map_ji
          incoming.grow_j (by decide) h19S hj18 hjl19 hj19back hiR19)
    · exact four
  exact ⟨hh17,hg17,hf17,he17,hiR18,hhR18,hgR18,hfR18,heR18,fourth⟩

theorem actual_sixteen_thirteen_next
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 17=7 ∨ columnSum i L 17=8 ∨ columnSum i L 17=9) ∧
    (columnSum i L 17=8 →
      columnSum h L 17=17 ∧ columnSum g L 17=14 ∧
      columnSum f L 17=9 ∧ columnSum e L 17=9 ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      columnSum i L 18=4 ∧ columnSum h L 18=9 ∧
      columnSum g L 18=9 ∧ columnSum f L 18=9 ∧ columnSum e L 18=9 ∧
      DecimalDigits.carry (columnSum i L) (L-19)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-19)=0) := by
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
  have refined := refine_sixteen_thirteen_next R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16

  exact ⟨saved,refined.2.1,refined.2.2⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction.refine_sixteen_thirteen_next
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction.actual_sixteen_thirteen_next
