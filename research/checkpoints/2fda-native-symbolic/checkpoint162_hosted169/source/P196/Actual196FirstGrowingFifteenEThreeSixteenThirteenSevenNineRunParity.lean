import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases

/-!
Retain both complete prior SAME-history conclusions. The first later I-exit
from the all-nine20 continuation must be odd and have weight4,5,or6, at every
interior length. The original selected contact is not changed or reselected.
The invariant keeps all five rows and every source-nine port. Accepted growth
tracking is reused with its original credit. No global closure is claimed.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunParity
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

macro "sevenNineParityEntry%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry ++ n.getId)))

macro "sevenNineParityNext%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases ++ n.getId)))

private def NineBoundary (L k : Nat) (I H G F E : Nat → Nat) : Prop :=
  DecimalDigits.carry I k=1 ∧ DecimalDigits.carry H k=0 ∧
  DecimalDigits.carry G k=1 ∧ DecimalDigits.carry F k=0 ∧
  DecimalDigits.carry I (L-k)=0 ∧ DecimalDigits.carry H (L-k)=1 ∧
  DecimalDigits.carry G (L-k)=0 ∧ DecimalDigits.carry F (L-k)=1 ∧
  DecimalDigits.carry E (L-k)=0

private theorem nine_boundary_step
    (L m : Nat) (I H G F E : Nat → Nat)
    (hI : Admissible L I) (hH : Admissible L H)
    (hG : Admissible L G) (hF : Admissible L F) (hE : Admissible L E)
    (modeI : DecimalDigits.carry I L=0) (modeH : DecimalDigits.carry H L=0)
    (modeG : DecimalDigits.carry G L=0) (modeF : DecimalDigits.carry F L=0)
    (mapIH : ∀ u, u<L → nextColumns I L u=H u)
    (mapHG : ∀ u, u<L → nextColumns H L u=G u)
    (mapGF : ∀ u, u<L → nextColumns G L u=F u)
    (mapFE : ∀ u, u<L → nextColumns F L u=E u)
    (hm : m<L) (hb : NineBoundary L m I H G F E) (hi : I m=9) :
    H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9 ∧ NineBoundary L (m+1) I H G F E := by
  obtain ⟨hIl,hHl,hGl,hFl,hIR,hHR,hGR,hFR,hER⟩ := hb
  have hIr := (eThreeSevenFolded% reverse_frame) I L m hI hm
  rw [hIR,hi] at hIr
  have hbi : DecimalDigits.carry I (L-(m+1))=0 := by
    unfold SevenColumn.carry at hIr
    omega
  have hIH := (eThreeSevenFolded% nongrowing_emission) I L m hI hm modeI
  rw [mapIH m hm,hIl,hi,hbi] at hIH
  have hh : H m=9 := by simpa only [SevenColumn.lowDigit] using hIH
  have hHr := (eThreeSevenFolded% reverse_frame) H L m hH hm
  rw [hHR,hh] at hHr
  have hbh : DecimalDigits.carry H (L-(m+1))=1 := by
    have hb1 := (eThreeSevenFolded% port_bit) H L (m+1) hH
    unfold SevenColumn.carry at hHr
    omega
  have hHG := (eThreeSevenFolded% nongrowing_emission) H L m hH hm modeH
  rw [mapHG m hm,hHl,hh,hbh] at hHG
  have hg : G m=9 := by simpa only [SevenColumn.lowDigit] using hHG
  have hGr := (eThreeSevenFolded% reverse_frame) G L m hG hm
  rw [hGR,hg] at hGr
  have hbg : DecimalDigits.carry G (L-(m+1))=0 := by
    unfold SevenColumn.carry at hGr
    omega
  have hGF := (eThreeSevenFolded% nongrowing_emission) G L m hG hm modeG
  rw [mapGF m hm,hGl,hg,hbg] at hGF
  have hf : F m=9 := by simpa only [SevenColumn.lowDigit] using hGF
  have hFr := (eThreeSevenFolded% reverse_frame) F L m hF hm
  rw [hFR,hf] at hFr
  have hbf : DecimalDigits.carry F (L-(m+1))=1 := by
    have hb1 := (eThreeSevenFolded% port_bit) F L (m+1) hF
    unfold SevenColumn.carry at hFr
    omega
  have hFE := (eThreeSevenFolded% nongrowing_emission) F L m hF hm modeF
  rw [mapFE m hm,hFl,hf,hbf] at hFE
  have he : E m=9 := by simpa only [SevenColumn.lowDigit] using hFE
  have hEr := (eThreeSevenFolded% reverse_frame) E L m hE hm
  rw [hER,he] at hEr
  have hbe : DecimalDigits.carry E (L-(m+1))=0 := by
    unfold SevenColumn.carry at hEr
    omega
  have hIlNext : DecimalDigits.carry I (m+1)=1 := by
    change SevenColumn.carry (I m) (DecimalDigits.carry I m)=1
    rw [hi,hIl]
    decide +kernel
  have hHlNext : DecimalDigits.carry H (m+1)=0 := by
    change SevenColumn.carry (H m) (DecimalDigits.carry H m)=0
    rw [hh,hHl]
    decide +kernel
  have hGlNext : DecimalDigits.carry G (m+1)=1 := by
    change SevenColumn.carry (G m) (DecimalDigits.carry G m)=1
    rw [hg,hGl]
    decide +kernel
  have hFlNext : DecimalDigits.carry F (m+1)=0 := by
    change SevenColumn.carry (F m) (DecimalDigits.carry F m)=0
    rw [hf,hFl]
    decide +kernel
  exact ⟨hh,hg,hf,he,hIlNext,hHlNext,hGlNext,hFlNext,hbi,hbh,hbg,hbf,hbe⟩

private theorem even_seven_run_previous
    (S L k : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ u, u<L → nextColumns j S u=I u)
    (hmode : DecimalDigits.carry j S=1)
    (hk20 : 20≤k) (hk : k<S)
    (hj19 : j 19=8+9*DecimalDigits.carry j (S-19))
    (hjl20 : DecimalDigits.carry j 20=DecimalDigits.carry j (S-19))
    (run : ∀ m, 20≤m → m<k → I m=9) (heven : k%2=0) :
    j (k-1)=8+9*DecimalDigits.carry j (S-(k-1)) ∧
      DecimalDigits.carry j k=DecimalDigits.carry j (S-(k-1)) := by
  have track : ∀ u : Nat, 20+u≤k →
      j (20+u-1)=(if u%2=0 then 8 else 1)+
        9*DecimalDigits.carry j (S-(20+u-1)) ∧
      DecimalDigits.carry j (20+u)=DecimalDigits.carry j (S-(20+u-1)) := by
    intro u
    induction u with
    | zero =>
      intro _h
      change j 19=8+9*DecimalDigits.carry j (S-19) ∧
        DecimalDigits.carry j 20=DecimalDigits.carry j (S-19)
      exact ⟨hj19,hjl20⟩
    | succ u ih =>
      intro hnext
      have previous := ih (by omega)
      have hidx : 20+(u+1)-1=20+u := by omega
      have hbit := (eThreeSevenFolded% port_bit) j S (20+u-1) hj
      have hvalue : I (20+u)=9 := run (20+u) (by omega) (by omega)
      by_cases he : u%2=0
      · have hn : (u+1)%2≠0 := by omega
        simp only [if_pos he] at previous
        have next := (sevenNineRunIncoming% tracked_growing_step)
          S L (20+u) 8 1 (DecimalDigits.carry j (S-(20+u-1))) j I
          hj hSL hmap hmode (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide)
          hbit previous.1 previous.2 hvalue
        simpa only [Nat.succ_eq_add_one,hidx,if_neg hn,Nat.add_assoc] using next
      · have hn : (u+1)%2=0 := by omega
        simp only [if_neg he] at previous
        have next := (sevenNineRunIncoming% tracked_growing_step)
          S L (20+u) 1 8 (DecimalDigits.carry j (S-(20+u-1))) j I
          hj hSL hmap hmode (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide)
          hbit previous.1 previous.2 hvalue
        simpa only [Nat.succ_eq_add_one,hidx,if_pos hn,Nat.add_assoc] using next
  have last := track (k-20) (by omega)
  have hidx : 20+(k-20)=k := by omega
  have hp : (k-20)%2=0 := by omega
  simpa only [hidx,if_pos hp] using last

theorem refine_sixteen_thirteen_seven_nine_run_parity
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
    (((((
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
      DecimalDigits.carry E (L-21)=0)) ∧
    (I 17=7 → E 17=9 → E 18=9 → E 19=9 → E 20=9 →
      (I 21=4 ∨ I 21=5 ∨ I 21=6 ∨ I 21=9) ∧
      (E 21=9 →
        (I 21=4 ∧ H 21=9 ∧ G 21=9 ∧ F 21=9 ∧ DecimalDigits.carry I (L-22)=0 ∧ DecimalDigits.carry H (L-22)=1 ∧ DecimalDigits.carry G (L-22)=0 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0) ∨
        (I 21=5 ∧ H 21=12 ∧ G 21=4 ∧ F 21=9 ∧ DecimalDigits.carry I (L-22)=1 ∧ DecimalDigits.carry H (L-22)=0 ∧ DecimalDigits.carry G (L-22)=0 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0) ∨
        (I 21=6 ∧ H 21=13 ∧ G 21=6 ∧ F 21=14 ∧ DecimalDigits.carry I (L-22)=0 ∧ DecimalDigits.carry H (L-22)=0 ∧ DecimalDigits.carry G (L-22)=1 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0) ∨
        (I 21=6 ∧ H 21=14 ∧ G 21=9 ∧ F 21=9 ∧ DecimalDigits.carry I (L-22)=1 ∧ DecimalDigits.carry H (L-22)=1 ∧ DecimalDigits.carry G (L-22)=0 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0) ∨
        (I 21=9 ∧ H 21=9 ∧ G 21=9 ∧ F 21=9 ∧ DecimalDigits.carry I (L-22)=0 ∧ DecimalDigits.carry H (L-22)=1 ∧ DecimalDigits.carry G (L-22)=0 ∧ DecimalDigits.carry F (L-22)=1 ∧ DecimalDigits.carry E (L-22)=0)))) ∧
    (I 17=7 → E 17=9 → E 18=9 → E 19=9 → E 20=9 →
      ∀ k, 21≤k → k+1<L →
        (∀ m, 20≤m → m<k → I m=9) → I k≠9 →
        k%2=1 ∧ (I k=4 ∨ I k=5 ∨ I k=6)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases.refine_sixteen_thirteen_seven_nine_next_cases
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20 k hk21 hkWide run hnot
  obtain ⟨h21L,hi20,hh20,hg20,hf20,hIR21,hHR21,hGR21,hFR21,hER21⟩ :=
    old.1.2 hi17 he17 he18 he19 he20
  obtain ⟨hi18,_hHR18,_hGR18,_hFR18,_hER18,continue18⟩ :=
    old.1.1.2 hi17 he17
  obtain ⟨_hh18,_hg18,_hf18,_hIR19,_hHR19,_hGR19,_hFR19,_hER19,hi19⟩ :=
    continue18 he18
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  have hSL := incoming.width_ji
  have hkS : k<S := by omega
  have hkL : k<L := by omega
  have h20L : 20<L := by omega
  have hIH20 := (eThreeSevenFolded% nongrowing_emission) I L 20
    base.admissible_I h20L base.mode_I
  simp only [Nat.reduceAdd] at hIH20
  rw [base.map_IH 20 h20L,hh20,hi20,hIR21] at hIH20
  have hIl20 : DecimalDigits.carry I 20=1 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 20 (by omega)
    unfold SevenColumn.lowDigit at hIH20
    omega
  have hIl21 : DecimalDigits.carry I 21=1 := by
    change SevenColumn.carry (I 20) (DecimalDigits.carry I 20)=1
    rw [hi20,hIl20]
    decide +kernel
  have hHG20 := (eThreeSevenFolded% nongrowing_emission) H L 20
    base.admissible_H h20L base.mode_H
  simp only [Nat.reduceAdd] at hHG20
  rw [base.map_HG 20 h20L,hg20,hh20,hHR21] at hHG20
  have hHl20 : DecimalDigits.carry H 20=0 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 20 (by omega)
    unfold SevenColumn.lowDigit at hHG20
    omega
  have hHl21 : DecimalDigits.carry H 21=0 := by
    change SevenColumn.carry (H 20) (DecimalDigits.carry H 20)=0
    rw [hh20,hHl20]
    decide +kernel
  have hGF20 := (eThreeSevenFolded% nongrowing_emission) G L 20
    base.admissible_G h20L base.mode_G
  simp only [Nat.reduceAdd] at hGF20
  rw [base.map_GF 20 h20L,hf20,hg20,hGR21] at hGF20
  have hGl20 : DecimalDigits.carry G 20=1 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 20 (by omega)
    unfold SevenColumn.lowDigit at hGF20
    omega
  have hGl21 : DecimalDigits.carry G 21=1 := by
    change SevenColumn.carry (G 20) (DecimalDigits.carry G 20)=1
    rw [hg20,hGl20]
    decide +kernel
  have hFE20 := (eThreeSevenFolded% nongrowing_emission) F L 20
    base.admissible_F h20L base.mode_F
  simp only [Nat.reduceAdd] at hFE20
  rw [base.map_FE 20 h20L,he20,hf20,hFR21] at hFE20
  have hFl20 : DecimalDigits.carry F 20=0 := by
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 20 (by omega)
    unfold SevenColumn.lowDigit at hFE20
    omega
  have hFl21 : DecimalDigits.carry F 21=0 := by
    change SevenColumn.carry (F 20) (DecimalDigits.carry F 20)=0
    rw [hf20,hFl20]
    decide +kernel
  have hBoundary21 : NineBoundary L 21 I H G F E :=
    ⟨hIl21,hHl21,hGl21,hFl21,hIR21,hHR21,hGR21,hFR21,hER21⟩
  have boundaryRun : ∀ u : Nat, 21+u≤k → NineBoundary L (21+u) I H G F E := by
    intro u
    induction u with
    | zero =>
      intro _h
      simpa only [Nat.add_zero] using hBoundary21
    | succ u ih =>
      intro hnext
      have previous := ih (by omega)
      have step := nine_boundary_step L (21+u) I H G F E
        base.admissible_I base.admissible_H base.admissible_G base.admissible_F
        base.admissible_E base.mode_I base.mode_H base.mode_G base.mode_F
        base.map_IH base.map_HG base.map_GF base.map_FE (by omega)
        previous (run (21+u) (by omega) (by omega))
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using step.2.2.2.2
  have hBoundary : NineBoundary L k I H G F E := by
    have result := boundaryRun (k-21) (by omega)
    have hidx : 21+(k-21)=k := by omega
    simpa only [hidx] using result
  obtain ⟨hIl,hHl,_hGl,_hFl,hIR,hHR,hGR,_hFR,_hER⟩ := hBoundary
  have hIr := (eThreeSevenFolded% reverse_frame) I L k base.admissible_I hkL
  rw [hIR] at hIr
  have hHr := (eThreeSevenFolded% reverse_frame) H L k base.admissible_H hkL
  rw [hHR] at hHr
  have hGr := (eThreeSevenFolded% reverse_frame) G L k base.admissible_G hkL
  rw [hGR] at hGr
  have hIH := (eThreeSevenFolded% nongrowing_emission) I L k
    base.admissible_I hkL base.mode_I
  rw [base.map_IH k hkL,hIl] at hIH
  have hHG := (eThreeSevenFolded% nongrowing_emission) H L k
    base.admissible_H hkL base.mode_H
  rw [base.map_HG k hkL,hHl] at hHG
  have choices := (sevenNineParityNext% next_i_choices) (I k) (H k) (G k)
    (DecimalDigits.carry I (L-(k+1))) (DecimalDigits.carry H (L-(k+1)))
    (DecimalDigits.carry G (L-(k+1)))
    ((eThreeSevenFolded% port_bit) I L (k+1) base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L (k+1) base.admissible_H)
    hIr hHr hGr hIH hHG
  have short : I k=4 ∨ I k=5 ∨ I k=6 := by
    rcases choices with h4 | h5 | h6 | h9
    · exact Or.inl h4
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr h6)
    · exact False.elim (hnot h9)
  obtain ⟨_h20S,hj19,hjl20⟩ :=
    (sevenNineParityEntry% same_seven_incoming_eight_base)
      R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n history hi12 hi13 hi16 hi17 hi18 hi19
  have noEven : k%2≠0 := by
    intro heven
    obtain ⟨hjPrevious,hjLower⟩ := even_seven_run_previous S L k j I
      incoming.j_admissible hSL incoming.map_ji incoming.grow_j
      (by omega) hkS hj19 hjl20 run heven
    have hJI := (eThreeSevenFolded% growing_emission) j S k
      incoming.j_admissible hkS (by omega) incoming.grow_j
    rw [incoming.map_ji k hkL,hjPrevious,hjLower] at hJI
    have hJr := (eThreeSevenFolded% reverse_frame) j S (k-1)
      incoming.j_admissible (by omega)
    have hidx : k-1+1=k := by omega
    rw [hidx,hjPrevious] at hJr
    have hp := (eThreeSevenFolded% port_bit) j S (k-1) incoming.j_admissible
    have hz := (eThreeSevenFolded% port_bit) j S k incoming.j_admissible
    have bounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      8 (DecimalDigits.carry j (S-(k-1))) (I k) (j k)
      (DecimalDigits.carry j (S-k)) hp hz hJr hJI
    rcases short with h4 | h5 | h6 <;> omega
  exact ⟨by omega,short⟩

theorem actual_sixteen_thirteen_seven_nine_run_parity
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
    (((((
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
      DecimalDigits.carry (columnSum e L) (L-21)=0)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      (columnSum i L 21=4 ∨ columnSum i L 21=5 ∨ columnSum i L 21=6 ∨ columnSum i L 21=9) ∧
      (columnSum e L 21=9 →
        (columnSum i L 21=4 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=5 ∧ columnSum h L 21=12 ∧ columnSum g L 21=4 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=13 ∧ columnSum g L 21=6 ∧ columnSum f L 21=14 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=1 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=14 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=9 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∀ k, 21≤k → k+1<L →
        (∀ m, 20≤m → m<k → columnSum i L m=9) → columnSum i L k≠9 →
        k%2=1 ∧ (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineNextCases.actual_sixteen_thirteen_seven_nine_next_cases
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
  exact (refine_sixteen_thirteen_seven_nine_run_parity R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2 hi17 he17 he18 he19 he20


end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunParity

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunParity.refine_sixteen_thirteen_seven_nine_run_parity
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunParity.actual_sixteen_thirteen_seven_nine_run_parity
