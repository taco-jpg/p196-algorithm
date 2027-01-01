import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
import P196.Direct196Nongrowth.GrowingZeroLowNineTail
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
The SAME selected k=16 contact with I16=12 cannot have E16=9.
The two retained outer contact families force the two already accepted
forbidden growing source-nine tail orientations on the identical J -> I map.
The two middle contact families and the I16=13/14 cases remain open.
The complete original actual history is retained at the public entrance.
Existing contact classification, folded transport, and both whole-word
nine-tail obstructions are reused without new credit.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenTwelveNineExclusion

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

private theorem digit_balance (a b : Nat) :
    SevenColumn.lowDigit a b+10*SevenColumn.carry a b=a+b := by
  exact Nat.mod_add_div (a+b) 10

private theorem left_contact_next
    (i h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    i≤3 ∧ (i=3 → bi=0) := by
  have hi9 : i≤9 := by
    unfold SevenColumn.carry at ri
    omega
  have hh9 : h≤9 := by
    unfold SevenColumn.carry at rh
    omega
  have hf9 : f≤9 := by
    unfold SevenColumn.carry at rf
    omega
  have he9 : e≤9 := by
    unfold SevenColumn.carry at re
    omega
  by_cases hi : i=9
  · have hbi0 : bi=0 := by
      unfold SevenColumn.carry at ri
      omega
    have hh : h=9 := by
      rw [hi,hbi0] at ih
      exact ih
    have hbh0 : bh=0 := by
      unfold SevenColumn.carry at rh
      omega
    have hgg : g=18 := by
      rw [hh,hbh0] at hg
      exact hg
    have hff : 16≤f := by
      rw [hgg] at gf
      unfold SevenColumn.lowDigit at gf
      omega
    omega
  · have hi8 : i≤8 := by omega
    have ci1 : SevenColumn.carry i 1=0 := by
      unfold SevenColumn.carry
      omega
    have ch0 : SevenColumn.carry h 0=0 := by
      unfold SevenColumn.carry
      omega
    have di1 := digit_balance i 1
    have dib := digit_balance i bi
    have dh0 := digit_balance h 0
    have dhb := digit_balance h bh
    rw [ci1] at di1
    rw [ri] at dib
    rw [ch0] at dh0
    rw [rh] at dhb
    have eh : h=2*i+1+bi := by omega
    have eg : g=2*h+bh := by omega
    have hg9 : 9≤g := by
      unfold SevenColumn.carry at rg
      omega
    by_cases hgnine : g=9
    · have hbg1 : bg=1 := by
        unfold SevenColumn.carry at rg
        omega
      have hff : f=9 := by
        rw [hgnine,hbg1] at gf
        exact gf
      constructor
      · omega
      · intro hi3
        omega
    · have hg10 : 10≤g := by omega
      have cg0 : SevenColumn.carry g 0=1 := by
        unfold SevenColumn.carry at rg ⊢
        omega
      have dg0 := digit_balance g 0
      have dgb := digit_balance g bg
      rw [cg0] at dg0
      rw [rg] at dgb
      have ef : f+20=2*g+bg := by omega
      by_cases hfnine : f=9
      · constructor
        · omega
        · intro hi3
          omega
      · have hf8 : f≤8 := by omega
        have cf1 : SevenColumn.carry f 1=0 := by
          unfold SevenColumn.carry
          omega
        have df1 := digit_balance f 1
        have dfb := digit_balance f bf
        rw [cf1] at df1
        rw [rf] at dfb
        have ee : e=2*f+1+bf := by omega
        constructor
        · omega
        · intro hi3
          omega

private theorem right_contact_next
    (i h g f e bi bh bg bf be : Nat)
    (hi : i<19) (hbi : bi<2) (hbh : bh<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    i=14 ∧ bi=1 := by
  have hi9 : 9≤i := by
    unfold SevenColumn.carry at ri
    omega
  have hh9 : 9≤h := by
    unfold SevenColumn.carry at rh
    omega
  have hg9 : g≤9 := by
    unfold SevenColumn.carry at rg
    omega
  have hf9 : f≤9 := by
    unfold SevenColumn.carry at rf
    omega
  have he9 : e≤9 := by
    unfold SevenColumn.carry at re
    omega
  have hfne : f≠9 := by
    intro hf
    have hbf : bf=0 := by
      unfold SevenColumn.carry at rf
      omega
    rw [hf,hbf] at fe
    change e=18 at fe
    omega
  have hgne : g≠9 := by
    intro hg9'
    have hbg : bg=0 := by
      unfold SevenColumn.carry at rg
      omega
    rw [hg9',hbg] at gf
    change f=9 at gf
    exact hfne gf
  have hg8 : g≤8 := by omega
  have hf8 : f≤8 := by omega
  have cg1 : SevenColumn.carry g 1=0 := by
    unfold SevenColumn.carry
    omega
  have cf0 : SevenColumn.carry f 0=0 := by
    unfold SevenColumn.carry
    omega
  have dg1 := digit_balance g 1
  have dgb := digit_balance g bg
  have df0 := digit_balance f 0
  have dfb := digit_balance f bf
  rw [cg1] at dg1
  rw [rg] at dgb
  rw [cf0] at df0
  rw [rf] at dfb
  have ef : f=2*g+1+bg := by omega
  have ee : e=2*f+bf := by omega
  have hg1 : g≤1 := by omega
  have hhne : h≠9 := by
    intro hh
    have hbh1 : bh=1 := by
      unfold SevenColumn.carry at rh
      omega
    rw [hh,hbh1] at hg
    change g=9 at hg
    omega
  have hh10 : 10≤h := by omega
  have ch0 : SevenColumn.carry h 0=1 := by
    unfold SevenColumn.carry at rh ⊢
    omega
  have dh0 := digit_balance h 0
  have dhb := digit_balance h bh
  rw [ch0] at dh0
  rw [rh] at dhb
  have eg : g+20=2*h+bh := by omega
  have hh : h=10 := by omega
  have hine : i≠9 := by
    intro hi'
    have hbi1 : bi=1 := by
      unfold SevenColumn.carry at ri
      omega
    rw [hi',hbi1] at ih
    change h=0 at ih
    omega
  have hi10 : 10≤i := by omega
  have ci1 : SevenColumn.carry i 1=1 := by
    unfold SevenColumn.carry
    omega
  have di1 := digit_balance i 1
  have dib := digit_balance i bi
  rw [ci1] at di1
  rw [ri] at dib
  have eh : h+20=2*i+1+bi := by omega
  constructor <;> omega

private theorem growing_next_extremes
    (D p r s B : Nat)
    (hD : D<19) (hp : p<2) (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry D s=r)
    (he : B=SevenColumn.lowDigit D p+SevenColumn.lowDigit (4+9*p) r) :
    (B≤3 → B=3 ∧ D=9 ∧ SevenColumn.carry D p=1 ∧ s=0) ∧
    (B=14 → D=9 ∧ SevenColumn.carry D p=0 ∧ s=1) := by
  have hp' : p=0 ∨ p=1 := by omega
  have hr' : r=0 ∨ r=1 := by omega
  have hs' : s=0 ∨ s=1 := by omega
  rcases hp' with rfl|rfl <;> rcases hr' with rfl|rfl <;>
    rcases hs' with rfl|rfl <;>
    simp_all [SevenColumn.carry,SevenColumn.lowDigit]
  all_goals omega

private theorem middle_width
    (S L : Nat) (j : Nat → Nat)
    (hj : Admissible S j) (hSL : S+1=L) (h16 : 16<L)
    (hprefix : wordPrefix j 6=[10,2,4,4,9,8]) (hj14 : j 14=10) :
    18<S := by
  have hj1 : j 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have hj2 : j 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have hj3 : j 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  have h14S : 14<S := by omega
  have hmirror := hj.2.2.2.1 14 h14S
  have hne16 : S≠16 := by
    intro hs
    simp only [hs,Nat.reduceSub] at hmirror
    omega
  have hne17 : S≠17 := by
    intro hs
    simp only [hs,Nat.reduceSub] at hmirror
    omega
  have hne18 : S≠18 := by
    intro hs
    simp only [hs,Nat.reduceSub] at hmirror
    omega
  omega

theorem sixteen_twelve_nine_impossible
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10)
    (hi16 : I 16=12) (he16 : E 16=9) : False := by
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
    _hirk,_hhrk,_hgrk,_hfrk,_herk,run,_even,_contact13,_contact14,contact12⟩ := result
  have hk : k=16 := by
    by_cases heq : k=16
    · exact heq
    · have h16k : 16<k := by omega
      have hnine := (run 16 (by omega) h16k).1
      omega
  subst k
  have hSL := incoming.width_ji
  have h18S := middle_width S L j incoming.j_admissible hSL h16L
    incoming.original_j_prefix hj14
  have h17S : 17<S := by omega
  have h17L : 17<L := by omega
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
      8 4 (DecimalDigits.carry j (S-15)) (j 16)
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
  rw [incoming.map_ji 17 h17L,hjl17,hj16] at hJI17
  have hJr17 := (eThreeSevenFolded% reverse_frame) j S 17
    incoming.j_admissible h17S
  simp only [Nat.reduceAdd] at hJr17
  have hj17bound : j 17<19 := by
    have hb := incoming.j_admissible.2.2.1 17 h17S
    omega
  have extremes := growing_next_extremes (j 17)
    (DecimalDigits.carry j (S-16)) (DecimalDigits.carry j (S-17))
    (DecimalDigits.carry j (S-18)) (I 17)
    hj17bound hbJ16 hbJ17 hbJ18 hJr17 hJI17
  have hil17 : DecimalDigits.carry I 17=1 := by
    change SevenColumn.carry (I 16) (DecimalDigits.carry I 16)=1
    rw [hi16,hilk]
    all_goals decide +kernel
  have hIH17 := (eThreeSevenFolded% nongrowing_emission) I L 17
    base.admissible_I h17L base.mode_I
  simp only [Nat.reduceAdd] at hIH17
  rw [base.map_IH 17 h17L,hil17] at hIH17
  have hHG17 := (eThreeSevenFolded% nongrowing_emission) H L 17
    base.admissible_H h17L base.mode_H
  simp only [Nat.reduceAdd] at hHG17
  rw [base.map_HG 17 h17L] at hHG17
  have hGF17 := (eThreeSevenFolded% nongrowing_emission) G L 17
    base.admissible_G h17L base.mode_G
  simp only [Nat.reduceAdd] at hGF17
  rw [base.map_GF 17 h17L] at hGF17
  have hFE17 := (eThreeSevenFolded% nongrowing_emission) F L 17
    base.admissible_F h17L base.mode_F
  simp only [Nat.reduceAdd] at hFE17
  rw [base.map_FE 17 h17L] at hFE17
  have hIr17 := (eThreeSevenFolded% reverse_frame) I L 17 base.admissible_I h17L
  have hHr17 := (eThreeSevenFolded% reverse_frame) H L 17 base.admissible_H h17L
  have hGr17 := (eThreeSevenFolded% reverse_frame) G L 17 base.admissible_G h17L
  have hFr17 := (eThreeSevenFolded% reverse_frame) F L 17 base.admissible_F h17L
  have hEr17 := (eThreeSevenFolded% reverse_frame) E L 17 base.admissible_E h17L
  simp only [Nat.reduceAdd] at hIr17 hHr17 hGr17 hFr17 hEr17
  have hbI18 := (eThreeSevenFolded% port_bit) I L 18 base.admissible_I
  have hbH18 := (eThreeSevenFolded% port_bit) H L 18 base.admissible_H
  have hbG18 := (eThreeSevenFolded% port_bit) G L 18 base.admissible_G
  rcases contact12 hi16 with left | middle1 | middle2 | right
  · obtain ⟨hh16,hg16,hf16,_he16,hiR17,hhR17,hgR17,hfR17,heR17⟩ := left
    have hhl17 : DecimalDigits.carry H 17=0 := by
      change SevenColumn.carry (H 16) (DecimalDigits.carry H 16)=0
      rw [hh16,hhlk]
      all_goals decide +kernel
    have hgl17 : DecimalDigits.carry G 17=0 := by
      change SevenColumn.carry (G 16) (DecimalDigits.carry G 16)=0
      rw [hg16,hglk]
      all_goals decide +kernel
    have hfl17 : DecimalDigits.carry F 17=1 := by
      change SevenColumn.carry (F 16) (DecimalDigits.carry F 16)=1
      rw [hf16,hflk]
      all_goals decide +kernel
    rw [hhl17] at hHG17
    rw [hgl17] at hGF17
    rw [hfl17] at hFE17
    rw [hiR17] at hIr17
    rw [hhR17] at hHr17
    rw [hgR17] at hGr17
    rw [hfR17] at hFr17
    rw [heR17] at hEr17
    obtain ⟨hi17le,hi17port⟩ := left_contact_next (I 17) (H 17) (G 17) (F 17) (E 17)
      (DecimalDigits.carry I (L-18)) (DecimalDigits.carry H (L-18))
      (DecimalDigits.carry G (L-18)) (DecimalDigits.carry F (L-18))
      (DecimalDigits.carry E (L-18)) hbI18 hbH18 hbG18
      hIr17 hHr17 hGr17 hFr17 hEr17 hIH17 hHG17 hGF17 hFE17
    obtain ⟨hi17,hj17,hj17low,hj18back⟩ := extremes.1 hi17le
    have hjl18 : DecimalDigits.carry j 18=1 := by
      change SevenColumn.carry (j 17) (DecimalDigits.carry j 17)=1
      rw [hjl17]
      exact hj17low
    exact GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
      j I S L 18 incoming.j_admissible base.admissible_I hSL incoming.map_ji
      incoming.grow_j (by decide) h18S hj17 hjl18 hj18back (hi17port hi17)
  · obtain ⟨_hh16,_hg16,_hiR17,_hhR17,hf16,hevalue⟩ := middle1
    simp only [Nat.reduceAdd] at hf16 hevalue
    have hbG17 := (eThreeSevenFolded% port_bit) G L 17 base.admissible_G
    have hbF17 := (eThreeSevenFolded% port_bit) F L 17 base.admissible_F
    omega
  · obtain ⟨_hh16,_hg16,_hiR17,_hhR17,hf16,hevalue⟩ := middle2
    simp only [Nat.reduceAdd] at hf16 hevalue
    have hbG17 := (eThreeSevenFolded% port_bit) G L 17 base.admissible_G
    have hbF17 := (eThreeSevenFolded% port_bit) F L 17 base.admissible_F
    omega
  · obtain ⟨hh16,hg16,hf16,_he16,hiR17,hhR17,hgR17,hfR17,heR17⟩ := right
    have hhl17 : DecimalDigits.carry H 17=0 := by
      change SevenColumn.carry (H 16) (DecimalDigits.carry H 16)=0
      rw [hh16,hhlk]
      all_goals decide +kernel
    have hgl17 : DecimalDigits.carry G 17=1 := by
      change SevenColumn.carry (G 16) (DecimalDigits.carry G 16)=1
      rw [hg16,hglk]
      all_goals decide +kernel
    have hfl17 : DecimalDigits.carry F 17=0 := by
      change SevenColumn.carry (F 16) (DecimalDigits.carry F 16)=0
      rw [hf16,hflk]
      all_goals decide +kernel
    rw [hhl17] at hHG17
    rw [hgl17] at hGF17
    rw [hfl17] at hFE17
    rw [hiR17] at hIr17
    rw [hhR17] at hHr17
    rw [hgR17] at hGr17
    rw [hfR17] at hFr17
    rw [heR17] at hEr17
    have hi17bound : I 17<19 := by
      have hb := base.admissible_I.2.2.1 17 h17L
      omega
    obtain ⟨hi17,hi18back⟩ := right_contact_next (I 17) (H 17) (G 17) (F 17) (E 17)
      (DecimalDigits.carry I (L-18)) (DecimalDigits.carry H (L-18))
      (DecimalDigits.carry G (L-18)) (DecimalDigits.carry F (L-18))
      (DecimalDigits.carry E (L-18)) hi17bound hbI18 hbH18
      hIr17 hHr17 hGr17 hFr17 hEr17 hIH17 hHG17 hGF17 hFE17
    obtain ⟨hj17,hj17low,hj18back⟩ := extremes.2 hi17
    have hjl18 : DecimalDigits.carry j 18=0 := by
      change SevenColumn.carry (j 17) (DecimalDigits.carry j 17)=0
      rw [hjl17]
      exact hj17low
    exact P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_tail_impossible
      j I S L 17 incoming.j_admissible base.admissible_I hSL.symm h17S
      incoming.grow_j incoming.map_ji hj17 hjl18 hj18back hi18back

theorem actual_sixteen_twelve_nine_impossible
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10)
    (hi16 : columnSum i L 16=12) (he16 : columnSum e L 16=9) : False := by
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
  exact sixteen_twelve_nine_impossible R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16 he16

end Actual196FirstGrowingFifteenEThreeSixteenTwelveNineExclusion

#print axioms Actual196FirstGrowingFifteenEThreeSixteenTwelveNineExclusion.sixteen_twelve_nine_impossible
#print axioms Actual196FirstGrowingFifteenEThreeSixteenTwelveNineExclusion.actual_sixteen_twelve_nine_impossible
