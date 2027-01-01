import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenTwelveNineExclusion

/-!
The SAME k=16 contact with I16=13 cannot continue with I17=4.
The contact ports and the identical J -> I map force the accepted forbidden
source-nine tail. The other continuations remain open.
Existing contact classification, width transport, folded emission APIs,
and the whole-word tail obstruction are reused without new credit.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion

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

macro "sixteenTwelvePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenTwelveNineExclusion
    (`Actual196FirstGrowingFifteenEThreeSixteenTwelveNineExclusion ++ n.getId)))

private theorem thirteen_four_next_reverse
    (h g bi bh bg : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (ih : h=SevenColumn.lowDigit 4 1+SevenColumn.lowDigit 4 bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (rg : SevenColumn.carry g bg=1) : bi=0 := by
  by_cases hb : bi=0
  · exact hb
  · have hb1 : bi=1 := by omega
    have hh : h=10 := by
      rw [hb1] at ih
      exact ih
    have hbh' : bh=0 ∨ bh=1 := by omega
    rcases hbh' with hzero | hone
    · rw [hh,hzero] at hg
      have hg0 : g=0 := hg
      rw [hg0] at rg
      unfold SevenColumn.carry at rg
      omega
    · rw [hh,hone] at hg
      have hg1 : g=1 := hg
      rw [hg1] at rg
      unfold SevenColumn.carry at rg
      omega

private theorem growing_four_after_five
    (D p r s : Nat)
    (hD : D<19) (hp : p<2) (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry D s=r)
    (he : 4=SevenColumn.lowDigit D p+SevenColumn.lowDigit (5+9*p) r) :
    D=9 ∧ SevenColumn.carry D p=1 ∧ s=0 := by
  have hp' : p=0 ∨ p=1 := by omega
  have hr' : r=0 ∨ r=1 := by omega
  have hs' : s=0 ∨ s=1 := by omega
  rcases hp' with rfl|rfl <;> rcases hr' with rfl|rfl <;>
    rcases hs' with rfl|rfl <;>
    simp_all [SevenColumn.carry,SevenColumn.lowDigit]
  all_goals omega

theorem sixteen_thirteen_four_impossible
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10)
    (hi16 : I 16=13) (hi17 : I 17=4) : False := by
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
    h16L,_hcases,k,hk16,hkL,_hkcases,hilk,hhlk,_hglk,_hflk,
    _hirk,_hhrk,_hgrk,_hfrk,_herk,run,_even,contact13,_contact14,_contact12⟩ := result
  have hk : k=16 := by
    by_cases heq : k=16
    · exact heq
    · have h16k : 16<k := by omega
      have hnine := (run 16 (by omega) h16k).1
      omega
  subst k
  obtain ⟨hh16,_hg16,_hf16,_he16,_hiR17,_hhR17,hgR17,_hfR17,_heR17⟩ :=
    contact13 hi16
  have hSL := incoming.width_ji
  have h18S := (sixteenTwelvePrior% middle_width) S L j incoming.j_admissible hSL h16L
    incoming.original_j_prefix hj14
  have h17S : 17<S := by omega
  have h17L : 17<L := hkL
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
  obtain ⟨hj17,hj17low,hj18back⟩ := growing_four_after_five (j 17)
    (DecimalDigits.carry j (S-16)) (DecimalDigits.carry j (S-17))
    (DecimalDigits.carry j (S-18)) hj17bound hbJ16 hbJ17 hbJ18 hJr17 hJI17
  have hjl18 : DecimalDigits.carry j 18=1 := by
    change SevenColumn.carry (j 17) (DecimalDigits.carry j 17)=1
    rw [hjl17]
    exact hj17low
  have hil17 : DecimalDigits.carry I 17=1 := by
    change SevenColumn.carry (I 16) (DecimalDigits.carry I 16)=1
    rw [hi16,hilk]
    all_goals decide +kernel
  have hhl17 : DecimalDigits.carry H 17=0 := by
    change SevenColumn.carry (H 16) (DecimalDigits.carry H 16)=0
    rw [hh16,hhlk]
    all_goals decide +kernel
  have hIH17 := (eThreeSevenFolded% nongrowing_emission) I L 17
    base.admissible_I h17L base.mode_I
  simp only [Nat.reduceAdd] at hIH17
  rw [base.map_IH 17 h17L,hil17,hi17] at hIH17
  have hHG17 := (eThreeSevenFolded% nongrowing_emission) H L 17
    base.admissible_H h17L base.mode_H
  simp only [Nat.reduceAdd] at hHG17
  rw [base.map_HG 17 h17L,hhl17] at hHG17
  have hGr17 := (eThreeSevenFolded% reverse_frame) G L 17
    base.admissible_G h17L
  simp only [Nat.reduceAdd] at hGr17
  rw [hgR17] at hGr17
  have hbI18 := (eThreeSevenFolded% port_bit) I L 18 base.admissible_I
  have hbH18 := (eThreeSevenFolded% port_bit) H L 18 base.admissible_H
  have hbG18 := (eThreeSevenFolded% port_bit) G L 18 base.admissible_G
  have hi18back := thirteen_four_next_reverse (H 17) (G 17)
    (DecimalDigits.carry I (L-18)) (DecimalDigits.carry H (L-18))
    (DecimalDigits.carry G (L-18)) hbI18 hbH18 hbG18 hIH17 hHG17 hGr17
  exact GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
    j I S L 18 incoming.j_admissible base.admissible_I hSL incoming.map_ji
    incoming.grow_j (by decide) h18S hj17 hjl18 hj18back hi18back

theorem actual_sixteen_thirteen_four_impossible
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10)
    (hi16 : columnSum i L 16=13) (hi17 : columnSum i L 17=4) : False := by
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
  exact sixteen_thirteen_four_impossible R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16 hi17

end Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.sixteen_thirteen_four_impossible
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenFourExclusion.actual_sixteen_thirteen_four_impossible
