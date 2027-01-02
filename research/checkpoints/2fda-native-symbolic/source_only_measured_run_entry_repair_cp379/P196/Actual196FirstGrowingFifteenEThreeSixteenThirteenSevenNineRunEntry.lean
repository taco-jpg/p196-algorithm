import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo

/-!
The SAME original seven/nine branch enters an all-nine row at column20 under
its retained E17..20=9 guards. The complete prior folded/actual results remain
the first conjuncts. Widths come from the same actual incoming j history.
The high column20 alternative is excluded by that history, not by a new premise.
Generic tracked growth and folded emission results retain their prior credit.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry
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

macro "sevenNineRunIncoming%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo ++ n.getId)))

private theorem nineteen_nine_rows
    (h g f bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry 9 be=0)
    (ih : h=SevenColumn.lowDigit 13 0+SevenColumn.lowDigit 13 bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : 9=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    (h=6 ∧ g=14 ∧ f=9 ∧ bi=0 ∧ bh=1 ∧ bg=0 ∧ bf=1 ∧ be=0) ∨
    (h=7 ∧ g=16 ∧ f=14 ∧ bi=1 ∧ bh=1 ∧ bg=1 ∧ bf=1 ∧ be=0) := by
  have hh : h=6+bi := by unfold SevenColumn.lowDigit at ih; omega
  have hgEq : g=2*h+1+bh := by unfold SevenColumn.lowDigit at hg; omega
  have hfEq : f+19=2*g+bg := by unfold SevenColumn.lowDigit at gf; omega
  have hf9 : 9≤f := by unfold SevenColumn.carry at rf; omega
  have hfb : f+bf<20 := by unfold SevenColumn.carry at rf; omega
  have hbe : be=0 := by unfold SevenColumn.carry at re; omega
  by_cases hfNine : f=9
  · have hbfOne : bf=1 := by unfold SevenColumn.carry at rf; omega
    left
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  have hf10 : 10≤f := by omega
  have heEq : 29=2*f+bf := by unfold SevenColumn.lowDigit at fe; omega
  right
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega


private theorem low_row_with_incoming_bound
    (i h g f bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (hi7 : 7≤i)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry 9 be=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg) :
    i=9 ∧ h=9 ∧ g=9 ∧ f=9 ∧
      bi=0 ∧ bh=1 ∧ bg=0 ∧ bf=1 ∧ be=0 := by
  have hib : i+bi<10 := by unfold SevenColumn.carry at ri; omega
  have hiNine : i=9 := by
    by_cases hne : i=9
    · exact hne
    · have hi8 : i≤8 := by omega
      have hhEq : h=2*i+1+bi := by unfold SevenColumn.lowDigit at ih; omega
      have hh15 : 15≤h := by omega
      have hh18 : h≤18 := by omega
      have hgEq : g+20=2*h+bh := by unfold SevenColumn.lowDigit at hg; omega
      have hg10 : g<10 := by unfold SevenColumn.carry at rg; omega
      omega
  have hbiZero : bi=0 := by omega
  have hhNine : h=9 := by
    simpa only [hiNine,hbiZero,SevenColumn.lowDigit] using ih
  have hbhOne : bh=1 := by unfold SevenColumn.carry at rh; omega
  have hgNine : g=9 := by
    simpa only [hhNine,hbhOne,SevenColumn.lowDigit] using hg
  have hbgZero : bg=0 := by unfold SevenColumn.carry at rg; omega
  have hfNine : f=9 := by
    simpa only [hgNine,hbgZero,SevenColumn.lowDigit] using gf
  have hbfOne : bf=1 := by unfold SevenColumn.carry at rf; omega
  have hbeZero : be=0 := by unfold SevenColumn.carry at re; omega
  exact ⟨hiNine,hhNine,hgNine,hfNine,hbiZero,hbhOne,hbgZero,hbfOne,hbeZero⟩


private theorem high_row_nine_output
    (i h g f bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry 9 be=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : 9=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    i=18 ∧ h=18 ∧ g=16 ∧ f=14 ∧
      bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=0 ∧ be=0 := by
  have hf9 : 9≤f := by unfold SevenColumn.carry at rf; omega
  have hfb : f+bf<20 := by unfold SevenColumn.carry at rf; omega
  have hfNe : f≠9 := by
    intro h9
    have hb1 : bf=1 := by unfold SevenColumn.carry at rf; omega
    have hbad : 9=0 := by simpa only [h9,hb1,SevenColumn.lowDigit] using fe
    omega
  have hf10 : 10≤f := by omega
  have hfBound : f<19 := by
    have hleft : SevenColumn.lowDigit g 1<10 := Nat.mod_lt _ (by decide)
    have hright : SevenColumn.lowDigit g bg<10 := Nat.mod_lt _ (by decide)
    omega
  have hfEq : 28=2*f+bf := by unfold SevenColumn.lowDigit at fe; omega
  have hf14 : f=14 := by omega
  have hbfZero : bf=0 := by omega
  have hg9 : 9≤g := by unfold SevenColumn.carry at rg; omega
  have hgb : g+bg<20 := by unfold SevenColumn.carry at rg; omega
  have hgNe : g≠9 := by
    intro h9
    have hb1 : bg=1 := by unfold SevenColumn.carry at rg; omega
    have hzero : f=0 := by simpa only [h9,hb1,SevenColumn.lowDigit] using gf
    omega
  have hg10 : 10≤g := by omega
  have hgEq : f+19=2*g+bg := by unfold SevenColumn.lowDigit at gf; omega
  have hg16 : g=16 := by omega
  have hbgOne : bg=1 := by omega
  have hh9 : 9≤h := by unfold SevenColumn.carry at rh; omega
  have hhb : h+bh<20 := by unfold SevenColumn.carry at rh; omega
  have hhNe : h≠9 := by
    intro h9
    have hb1 : bh=1 := by unfold SevenColumn.carry at rh; omega
    have hnine : g=9 := by simpa only [h9,hb1,SevenColumn.lowDigit] using hg
    omega
  have hh10 : 10≤h := by omega
  have hhEq : g+20=2*h+bh := by unfold SevenColumn.lowDigit at hg; omega
  have hh18 : h=18 := by omega
  have hbhZero : bh=0 := by omega
  have hi9 : 9≤i := by unfold SevenColumn.carry at ri; omega
  have hib : i+bi<20 := by unfold SevenColumn.carry at ri; omega
  have hiNe : i≠9 := by
    intro h9
    have hb1 : bi=1 := by unfold SevenColumn.carry at ri; omega
    have hzero : h=0 := by simpa only [h9,hb1,SevenColumn.lowDigit] using ih
    omega
  have hi10 : 10≤i := by omega
  have hiEq : h+19=2*i+bi := by unfold SevenColumn.lowDigit at ih; omega
  have hbeZero : be=0 := by unfold SevenColumn.carry at re; omega
  refine ⟨?_,hh18,hg16,hf14,?_,hbhZero,hbgOne,hbfZero,hbeZero⟩ <;> omega


private theorem incoming_eighteen_endpoint
    (p a z r : Nat)
    (hp : p<2) (ha : a<19) (hz : z<2) (hr : r<2)
    (hy : SevenColumn.carry (8+9*p) z=p)
    (hv : 18=SevenColumn.lowDigit a p+SevenColumn.lowDigit (8+9*p) z)
    (hreverse : SevenColumn.carry a r=z) :
    a=9 ∧ p=0 ∧ z=1 ∧ r=1 ∧ SevenColumn.carry a p=0 := by
  have hp' : p=0 ∨ p=1 := by omega
  have hz' : z=0 ∨ z=1 := by omega
  have hr' : r=0 ∨ r=1 := by omega
  rcases hp' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;>
    rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv hreverse <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
    (try unfold SevenColumn.carry) <;> omega


private theorem same_seven_incoming_eight_base
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=7) (hi18 : I 18=7) (hi19 : I 19=13) :
    20<S ∧ j 19=8+9*DecimalDigits.carry j (S-19) ∧
      DecimalDigits.carry j 20=DecimalDigits.carry j (S-19) := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have first := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,
    hi15,_hh15,_hg15,_hf15,_he15,_hir16,_hhr16,_hgr16,_hfr16,_her16,
    h16L,_tail⟩ := first
  have hSL := incoming.width_ji
  have h18S := (sixteenSixWidth% middle_width) S L j incoming.j_admissible hSL h16L
    incoming.original_j_prefix hj14
  have hj0 : j 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 14 (by omega)
    unfold SevenColumn.carry
    omega
  obtain ⟨hj15,hjl16⟩ := (sevenNineRunIncoming% tracked_growing_step) S L 15 1 8
    1 j I incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    hj14 hjl15 hi15
  obtain ⟨hj16,hjl17⟩ := (sevenNineRunIncoming% tracked_growing_step) S L 16 8 5
    (DecimalDigits.carry j (S-15)) j I incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible)
    hj15 hjl16 hi16
  obtain ⟨hj17,hjl18⟩ := (sevenNineRunIncoming% tracked_growing_step) S L 17 5 2
    (DecimalDigits.carry j (S-16)) j I incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible)
    hj16 hjl17 hi17
  obtain ⟨hj18,hjl19⟩ := (sevenNineRunIncoming% tracked_growing_step) S L 18 2 5
    (DecimalDigits.carry j (S-17)) j I incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible)
    hj17 hjl18 hi18
  have h19S : 19<S := by
    by_cases hs : S=19
    · have hm := incoming.j_admissible.2.2.2.1 18 h18S
      simp only [hs,Nat.reduceSub] at hm
      have hb := (eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible
      omega
    · omega
  obtain ⟨hj19,hjl20⟩ := (sevenNineRunIncoming% tracked_growing_step) S L 19 5 8
    (DecimalDigits.carry j (S-18)) j I incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible)
    hj18 hjl19 hi19
  have h20S : 20<S := by
    by_cases hs : S=20
    · have hm := incoming.j_admissible.2.2.2.1 19 h19S
      simp only [hs,Nat.reduceSub] at hm
      have hb := (eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible
      omega
    · omega
  exact ⟨h20S,hj19,hjl20⟩


theorem refine_sixteen_thirteen_seven_nine_run_entry
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
    (((
   (
(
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
      DecimalDigits.carry E (L-19)=0)
    ) ∧
    (I 17=7 →
      H 17=15 ∧ G 17=10+DecimalDigits.carry H (L-18) ∧
      F 17=1+2*DecimalDigits.carry H (L-18)+DecimalDigits.carry G (L-18) ∧
      E 17=3+4*DecimalDigits.carry H (L-18)+2*DecimalDigits.carry G (L-18)+
        DecimalDigits.carry F (L-18) ∧
      DecimalDigits.carry I (L-18)=0 ∧ I 18≤9 ∧
      (DecimalDigits.carry H (L-18)=1 → DecimalDigits.carry G (L-18)=1 →
        DecimalDigits.carry F (L-18)=0 ∧ DecimalDigits.carry E (L-18)=0))
    ) ∧
    (I 17=7 → DecimalDigits.carry H (L-18)=1 →
      DecimalDigits.carry G (L-18)=1 → I 18=7)
    ) ∧
    (I 17=7 → I 18≤7)) ∧
    (I 17=7 → E 17=9 →
      I 18=7 ∧ DecimalDigits.carry H (L-18)=1 ∧
      DecimalDigits.carry G (L-18)=1 ∧ DecimalDigits.carry F (L-18)=0 ∧
      DecimalDigits.carry E (L-18)=0 ∧
      (E 18=9 →
        H 18=15 ∧ G 18=11 ∧ F 18=4 ∧
        DecimalDigits.carry I (L-19)=1 ∧ DecimalDigits.carry H (L-19)=0 ∧
        DecimalDigits.carry G (L-19)=1 ∧ DecimalDigits.carry F (L-19)=1 ∧
        DecimalDigits.carry E (L-19)=0 ∧ I 19=13))) ∧
    (I 17=7 → E 17=9 → E 18=9 → E 19=9 → E 20=9 →
      21<L ∧ I 20=9 ∧ H 20=9 ∧ G 20=9 ∧ F 20=9 ∧
      DecimalDigits.carry I (L-21)=0 ∧ DecimalDigits.carry H (L-21)=1 ∧
      DecimalDigits.carry G (L-21)=0 ∧ DecimalDigits.carry F (L-21)=1 ∧
      DecimalDigits.carry E (L-21)=0) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation.refine_sixteen_thirteen_seven_nine_continuation
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨hi18,_hHR18,_hGR18,_hFR18,_hER18,next⟩ := old.2 hi17 he17
  obtain ⟨hh18,hg18,hf18,hIR19,hHR19,hGR19,hFR19,hER19,hi19⟩ := next he18
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  have hSL := incoming.width_ji
  obtain ⟨h20S,hj19,hjl20⟩ := same_seven_incoming_eight_base
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16 hi17 hi18 hi19
  have h19L : 19<L := by omega
  have h20L : 20<L := by omega
  have h21L : 21<L := by omega
  have hIl19 : DecimalDigits.carry I 19=0 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 18 (by omega)
    change SevenColumn.carry (I 18) (DecimalDigits.carry I 18)=0
    rw [hi18]
    unfold SevenColumn.carry
    omega
  have hHl19 : DecimalDigits.carry H 19=1 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 18 (by omega)
    change SevenColumn.carry (H 18) (DecimalDigits.carry H 18)=1
    rw [hh18]
    unfold SevenColumn.carry
    omega
  have hGl19 : DecimalDigits.carry G 19=1 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 18 (by omega)
    change SevenColumn.carry (G 18) (DecimalDigits.carry G 18)=1
    rw [hg18]
    unfold SevenColumn.carry
    omega
  have hFl19 : DecimalDigits.carry F 19=0 := by
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 18 (by omega)
    change SevenColumn.carry (F 18) (DecimalDigits.carry F 18)=0
    rw [hf18]
    unfold SevenColumn.carry
    omega
  have hFr19 := (eThreeSevenFolded% reverse_frame) F L 19 base.admissible_F h19L
  simp only [Nat.reduceAdd] at hFr19
  rw [hFR19] at hFr19
  have hEr19 := (eThreeSevenFolded% reverse_frame) E L 19 base.admissible_E h19L
  simp only [Nat.reduceAdd] at hEr19
  rw [hER19] at hEr19
  have hIH19 := (eThreeSevenFolded% nongrowing_emission) I L 19
    base.admissible_I h19L base.mode_I
  simp only [Nat.reduceAdd] at hIH19
  rw [base.map_IH 19 h19L,hIl19] at hIH19
  have hHG19 := (eThreeSevenFolded% nongrowing_emission) H L 19
    base.admissible_H h19L base.mode_H
  simp only [Nat.reduceAdd] at hHG19
  rw [base.map_HG 19 h19L,hHl19] at hHG19
  have hGF19 := (eThreeSevenFolded% nongrowing_emission) G L 19
    base.admissible_G h19L base.mode_G
  simp only [Nat.reduceAdd] at hGF19
  rw [base.map_GF 19 h19L,hGl19] at hGF19
  have hFE19 := (eThreeSevenFolded% nongrowing_emission) F L 19
    base.admissible_F h19L base.mode_F
  simp only [Nat.reduceAdd] at hFE19
  rw [base.map_FE 19 h19L,hFl19] at hFE19
  rw [hi19] at hIH19
  rw [he19] at hFE19 hEr19
  have row19 := nineteen_nine_rows (H 19) (G 19) (F 19)
    (DecimalDigits.carry I (L-20)) (DecimalDigits.carry H (L-20)) (DecimalDigits.carry G (L-20)) (DecimalDigits.carry F (L-20)) (DecimalDigits.carry E (L-20))
      ((eThreeSevenFolded% port_bit) I L 20 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 20 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 20 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 20 base.admissible_F)
      hFr19 hEr19 hIH19 hHG19 hGF19 hFE19
  have hJI20 := (eThreeSevenFolded% growing_emission) j S 20
    incoming.j_admissible h20S (by decide) incoming.grow_j
  simp only [Nat.reduceSub,Nat.reduceAdd] at hJI20
  rw [incoming.map_ji 20 h20L,hj19,hjl20] at hJI20
  have hJr19 := (eThreeSevenFolded% reverse_frame) j S 19
    incoming.j_admissible (by omega)
  simp only [Nat.reduceAdd] at hJr19
  rw [hj19] at hJr19
  have hjp19 := (eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible
  have hjp20 := (eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible
  have hjp21 := (eThreeSevenFolded% port_bit) j S 21 incoming.j_admissible
  have incomingBound := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    8 (DecimalDigits.carry j (S-19)) (I 20) (j 20) (DecimalDigits.carry j (S-20))
    hjp19 hjp20 hJr19 hJI20
  have hi20Lower : 7≤I 20 := by omega
  rcases row19 with lowRow | highRow
  · obtain ⟨hh19,hg19,hf19,hIR20,hHR20,hGR20,hFR20,hER20⟩ := lowRow
    have hIl20 : DecimalDigits.carry I 20=1 := by
      have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 19 (by omega)
      change SevenColumn.carry (I 19) (DecimalDigits.carry I 19)=1
      rw [hi19]
      unfold SevenColumn.carry
      omega
    have hHl20 : DecimalDigits.carry H 20=0 := by
      have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 19 (by omega)
      change SevenColumn.carry (H 19) (DecimalDigits.carry H 19)=0
      rw [hh19]
      unfold SevenColumn.carry
      omega
    have hGl20 : DecimalDigits.carry G 20=1 := by
      have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 19 (by omega)
      change SevenColumn.carry (G 19) (DecimalDigits.carry G 19)=1
      rw [hg19]
      unfold SevenColumn.carry
      omega
    have hFl20 : DecimalDigits.carry F 20=0 := by
      have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 19 (by omega)
      change SevenColumn.carry (F 19) (DecimalDigits.carry F 19)=0
      rw [hf19,hFl19]
      unfold SevenColumn.carry
      omega
    have hIr20 := (eThreeSevenFolded% reverse_frame) I L 20 base.admissible_I h20L
    simp only [Nat.reduceAdd] at hIr20
    rw [hIR20] at hIr20
    have hHr20 := (eThreeSevenFolded% reverse_frame) H L 20 base.admissible_H h20L
    simp only [Nat.reduceAdd] at hHr20
    rw [hHR20] at hHr20
    have hGr20 := (eThreeSevenFolded% reverse_frame) G L 20 base.admissible_G h20L
    simp only [Nat.reduceAdd] at hGr20
    rw [hGR20] at hGr20
    have hFr20 := (eThreeSevenFolded% reverse_frame) F L 20 base.admissible_F h20L
    simp only [Nat.reduceAdd] at hFr20
    rw [hFR20] at hFr20
    have hEr20 := (eThreeSevenFolded% reverse_frame) E L 20 base.admissible_E h20L
    simp only [Nat.reduceAdd] at hEr20
    rw [hER20] at hEr20
    have hIH20 := (eThreeSevenFolded% nongrowing_emission) I L 20
      base.admissible_I h20L base.mode_I
    simp only [Nat.reduceAdd] at hIH20
    rw [base.map_IH 20 h20L,hIl20] at hIH20
    have hHG20 := (eThreeSevenFolded% nongrowing_emission) H L 20
      base.admissible_H h20L base.mode_H
    simp only [Nat.reduceAdd] at hHG20
    rw [base.map_HG 20 h20L,hHl20] at hHG20
    have hGF20 := (eThreeSevenFolded% nongrowing_emission) G L 20
      base.admissible_G h20L base.mode_G
    simp only [Nat.reduceAdd] at hGF20
    rw [base.map_GF 20 h20L,hGl20] at hGF20
    rw [he20] at hEr20
    have allNine := low_row_with_incoming_bound (I 20) (H 20) (G 20) (F 20)
      (DecimalDigits.carry I (L-21)) (DecimalDigits.carry H (L-21)) (DecimalDigits.carry G (L-21)) (DecimalDigits.carry F (L-21)) (DecimalDigits.carry E (L-21))
        ((eThreeSevenFolded% port_bit) I L 21 base.admissible_I)
        ((eThreeSevenFolded% port_bit) H L 21 base.admissible_H)
        ((eThreeSevenFolded% port_bit) G L 21 base.admissible_G)
        ((eThreeSevenFolded% port_bit) F L 21 base.admissible_F)
        hi20Lower hIr20 hHr20 hGr20 hFr20 hEr20 hIH20 hHG20 hGF20
    exact ⟨h21L,allNine⟩
  
  · obtain ⟨hh19,hg19,hf19,hIR20,hHR20,hGR20,hFR20,hER20⟩ := highRow
    have hIl20 : DecimalDigits.carry I 20=1 := by
      have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 19 (by omega)
      change SevenColumn.carry (I 19) (DecimalDigits.carry I 19)=1
      rw [hi19]
      unfold SevenColumn.carry
      omega
    have hHl20 : DecimalDigits.carry H 20=0 := by
      have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 19 (by omega)
      change SevenColumn.carry (H 19) (DecimalDigits.carry H 19)=0
      rw [hh19]
      unfold SevenColumn.carry
      omega
    have hGl20 : DecimalDigits.carry G 20=1 := by
      have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 19 (by omega)
      change SevenColumn.carry (G 19) (DecimalDigits.carry G 19)=1
      rw [hg19]
      unfold SevenColumn.carry
      omega
    have hFl20 : DecimalDigits.carry F 20=1 := by
      have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 19 (by omega)
      change SevenColumn.carry (F 19) (DecimalDigits.carry F 19)=1
      rw [hf19]
      unfold SevenColumn.carry
      omega
    have hIr20 := (eThreeSevenFolded% reverse_frame) I L 20 base.admissible_I h20L
    simp only [Nat.reduceAdd] at hIr20
    rw [hIR20] at hIr20
    have hHr20 := (eThreeSevenFolded% reverse_frame) H L 20 base.admissible_H h20L
    simp only [Nat.reduceAdd] at hHr20
    rw [hHR20] at hHr20
    have hGr20 := (eThreeSevenFolded% reverse_frame) G L 20 base.admissible_G h20L
    simp only [Nat.reduceAdd] at hGr20
    rw [hGR20] at hGr20
    have hFr20 := (eThreeSevenFolded% reverse_frame) F L 20 base.admissible_F h20L
    simp only [Nat.reduceAdd] at hFr20
    rw [hFR20] at hFr20
    have hEr20 := (eThreeSevenFolded% reverse_frame) E L 20 base.admissible_E h20L
    simp only [Nat.reduceAdd] at hEr20
    rw [hER20] at hEr20
    have hIH20 := (eThreeSevenFolded% nongrowing_emission) I L 20
      base.admissible_I h20L base.mode_I
    simp only [Nat.reduceAdd] at hIH20
    rw [base.map_IH 20 h20L,hIl20] at hIH20
    have hHG20 := (eThreeSevenFolded% nongrowing_emission) H L 20
      base.admissible_H h20L base.mode_H
    simp only [Nat.reduceAdd] at hHG20
    rw [base.map_HG 20 h20L,hHl20] at hHG20
    have hGF20 := (eThreeSevenFolded% nongrowing_emission) G L 20
      base.admissible_G h20L base.mode_G
    simp only [Nat.reduceAdd] at hGF20
    rw [base.map_GF 20 h20L,hGl20] at hGF20
    have hFE20 := (eThreeSevenFolded% nongrowing_emission) F L 20
      base.admissible_F h20L base.mode_F
    simp only [Nat.reduceAdd] at hFE20
    rw [base.map_FE 20 h20L,hFl20] at hFE20
    rw [he20] at hEr20 hFE20
    obtain ⟨hi20,hh20,_hg20,_hf20,hIR21,_hHR21,hGR21,_hFR21,_hER21⟩ :=
      high_row_nine_output (I 20) (H 20) (G 20) (F 20)
        (DecimalDigits.carry I (L-21)) (DecimalDigits.carry H (L-21)) (DecimalDigits.carry G (L-21)) (DecimalDigits.carry F (L-21)) (DecimalDigits.carry E (L-21))
        ((eThreeSevenFolded% port_bit) I L 21 base.admissible_I)
        ((eThreeSevenFolded% port_bit) H L 21 base.admissible_H)
        ((eThreeSevenFolded% port_bit) G L 21 base.admissible_G)
        ((eThreeSevenFolded% port_bit) F L 21 base.admissible_F)
        hIr20 hHr20 hGr20 hFr20 hEr20 hIH20 hHG20 hGF20 hFE20
    rw [hi20] at hJI20
    have hJr20 := (eThreeSevenFolded% reverse_frame) j S 20
      incoming.j_admissible h20S
    simp only [Nat.reduceAdd] at hJr20
    have hj20Bound : j 20<19 := by
      have hb := incoming.j_admissible.2.2.1 20 h20S
      omega
    obtain ⟨hj20,_hjp19Zero,hJR20One,hJR21One,hjNextZero⟩ :=
      incoming_eighteen_endpoint (DecimalDigits.carry j (S-19)) (j 20)
        (DecimalDigits.carry j (S-20)) (DecimalDigits.carry j (S-21))
        hjp19 hj20Bound hjp20 hjp21 hJr19 hJI20 hJr20
    have h21S : 21<S := by
      by_cases hs : S=21
      · have hj0 : j 0=10 :=
          congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
        have hm := incoming.j_admissible.2.2.2.1 20 h20S
        simp only [hs,Nat.reduceSub] at hm
        omega
      · omega
    have hjl21 : DecimalDigits.carry j 21=0 := by
      change SevenColumn.carry (j 20) (DecimalDigits.carry j 20)=0
      rw [hjl20]
      exact hjNextZero
    have hJI21 := (eThreeSevenFolded% growing_emission) j S 21
      incoming.j_admissible h21S (by decide) incoming.grow_j
    simp only [Nat.reduceSub,Nat.reduceAdd] at hJI21
    rw [incoming.map_ji 21 h21L,hj20,hjl21,hJR21One] at hJI21
    have hi21Upper : I 21≤9 := by
      simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hJI21
      have hb := Nat.mod_lt (j 21) (by decide : 0<10)
      omega
    have hIl21 : DecimalDigits.carry I 21=1 := by
      have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 20 (by omega)
      change SevenColumn.carry (I 20) (DecimalDigits.carry I 20)=1
      rw [hi20]
      unfold SevenColumn.carry
      omega
    have hHl21 : DecimalDigits.carry H 21=1 := by
      have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 20 (by omega)
      change SevenColumn.carry (H 20) (DecimalDigits.carry H 20)=1
      rw [hh20]
      unfold SevenColumn.carry
      omega
    have hIr21 := (eThreeSevenFolded% reverse_frame) I L 21 base.admissible_I h21L
    simp only [Nat.reduceAdd] at hIr21
    rw [hIR21] at hIr21
    have hGr21 := (eThreeSevenFolded% reverse_frame) G L 21 base.admissible_G h21L
    simp only [Nat.reduceAdd] at hGr21
    rw [hGR21] at hGr21
    have hIH21 := (eThreeSevenFolded% nongrowing_emission) I L 21
      base.admissible_I h21L base.mode_I
    simp only [Nat.reduceAdd] at hIH21
    rw [base.map_IH 21 h21L,hIl21] at hIH21
    have hHG21 := (eThreeSevenFolded% nongrowing_emission) H L 21
      base.admissible_H h21L base.mode_H
    simp only [Nat.reduceAdd] at hHG21
    rw [base.map_HG 21 h21L,hHl21] at hHG21
    have hiBit := (eThreeSevenFolded% port_bit) I L 22 base.admissible_I
    have hhBit := (eThreeSevenFolded% port_bit) H L 22 base.admissible_H
    have hgBit := (eThreeSevenFolded% port_bit) G L 22 base.admissible_G
    have hi21 : I 21=9 := by unfold SevenColumn.carry at hIr21; omega
    have hiNext : DecimalDigits.carry I (L-22)=1 := by
      unfold SevenColumn.carry at hIr21
      omega
    have hh21 : H 21=0 := by
      simpa only [hi21,hiNext,SevenColumn.lowDigit] using hIH21
    have hg21Upper : G 21≤2 := by
      rw [hh21] at hHG21
      unfold SevenColumn.lowDigit at hHG21
      omega
    have impossible : False := by
      unfold SevenColumn.carry at hGr21
      omega
    exact False.elim impossible
  
theorem actual_sixteen_thirteen_seven_nine_run_entry
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
    (((
   (
(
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
      DecimalDigits.carry (columnSum e L) (L-19)=0)
    ) ∧
    (columnSum i L 17=7 →
      columnSum h L 17=15 ∧ columnSum g L 17=10+DecimalDigits.carry (columnSum h L) (L-18) ∧
      columnSum f L 17=1+2*DecimalDigits.carry (columnSum h L) (L-18)+DecimalDigits.carry (columnSum g L) (L-18) ∧
      columnSum e L 17=3+4*DecimalDigits.carry (columnSum h L) (L-18)+2*DecimalDigits.carry (columnSum g L) (L-18)+
        DecimalDigits.carry (columnSum f L) (L-18) ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧ columnSum i L 18≤9 ∧
      (DecimalDigits.carry (columnSum h L) (L-18)=1 → DecimalDigits.carry (columnSum g L) (L-18)=1 →
        DecimalDigits.carry (columnSum f L) (L-18)=0 ∧ DecimalDigits.carry (columnSum e L) (L-18)=0))
    ) ∧
    (columnSum i L 17=7 → DecimalDigits.carry (columnSum h L) (L-18)=1 →
      DecimalDigits.carry (columnSum g L) (L-18)=1 → columnSum i L 18=7)
    ) ∧
    (columnSum i L 17=7 → columnSum i L 18≤7)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum i L 18=7 ∧ DecimalDigits.carry (columnSum h L) (L-18)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=1 ∧ DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      (columnSum e L 18=9 →
        columnSum h L 18=15 ∧ columnSum g L 18=11 ∧ columnSum f L 18=4 ∧
        DecimalDigits.carry (columnSum i L) (L-19)=1 ∧ DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-19)=1 ∧ DecimalDigits.carry (columnSum f L) (L-19)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-19)=0 ∧ columnSum i L 19=13))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      21<L ∧ columnSum i L 20=9 ∧ columnSum h L 20=9 ∧ columnSum g L 20=9 ∧ columnSum f L 20=9 ∧
      DecimalDigits.carry (columnSum i L) (L-21)=0 ∧ DecimalDigits.carry (columnSum h L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-21)=0 ∧ DecimalDigits.carry (columnSum f L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-21)=0) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation.actual_sixteen_thirteen_seven_nine_continuation
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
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
  exact (refine_sixteen_thirteen_seven_nine_run_entry R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2 hi17 he17 he18 he19 he20

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.refine_sixteen_thirteen_seven_nine_run_entry
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry.actual_sixteen_thirteen_seven_nine_run_entry
