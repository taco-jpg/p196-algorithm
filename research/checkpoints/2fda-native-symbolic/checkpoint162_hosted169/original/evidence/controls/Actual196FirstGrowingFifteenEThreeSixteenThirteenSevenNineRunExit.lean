import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunParity

/-!
The SAME all-nine20 continuation has a first interior exit, without a new
existence premise. Finite induction carries all five rows and their original
ports to the first non-nine. Actual head1 and reflection exclude the terminal
column; the previous exact parity theorem supplies odd phase and weights4,5,6.
The complete previous folded/actual conclusions remain first conjuncts.
The earlier original selected contact is never replaced. Accepted terminal
head arithmetic and prior boundary transport retain their original credit.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunExit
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

macro "sevenNineExitPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunParity
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunParity ++ n.getId)))

theorem refine_sixteen_thirteen_seven_nine_run_exit
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) :
    ((((((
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
        k%2=1 ∧ (I k=4 ∨ I k=5 ∨ I k=6))) ∧
    (I 17=7 → E 17=9 → E 18=9 → E 19=9 → E 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧ (I k=4 ∨ I k=5 ∨ I k=6) ∧
        DecimalDigits.carry I k=1 ∧ DecimalDigits.carry H k=0 ∧
        DecimalDigits.carry G k=1 ∧ DecimalDigits.carry F k=0 ∧
        DecimalDigits.carry I (L-k)=0 ∧ DecimalDigits.carry H (L-k)=1 ∧
        DecimalDigits.carry G (L-k)=0 ∧ DecimalDigits.carry F (L-k)=1 ∧
        DecimalDigits.carry E (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          I m=9 ∧ H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunParity.refine_sixteen_thirteen_seven_nine_run_parity
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20
  obtain ⟨h21L,hi20,hh20,hg20,hf20,hIR21,hHR21,hGR21,hFR21,hER21⟩ :=
    old.1.1.2 hi17 he17 he18 he19 he20
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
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
  have hBoundary21 : (sevenNineExitPrior% NineBoundary) L 21 I H G F E :=
    ⟨hIl21,hHl21,hGl21,hFl21,hIR21,hHR21,hGR21,hFR21,hER21⟩
  have finiteExit : ∀ n k : Nat, k+n<L → 21≤k →
      (sevenNineExitPrior% NineBoundary) L k I H G F E →
      I (k+n)≠9 →
      ∃ m, k≤m ∧ m≤k+n ∧ I m≠9 ∧
        (sevenNineExitPrior% NineBoundary) L m I H G F E ∧
        (∀ u, k≤u → u<m →
          I u=9 ∧ H u=9 ∧ G u=9 ∧ F u=9 ∧ E u=9) := by
    intro n
    induction n with
    | zero =>
      intro k _hk _hmin boundary hnot
      refine ⟨k,by omega,by omega,?_,boundary,?_⟩
      · simpa only [Nat.add_zero] using hnot
      · intro u hu hum
        omega
    | succ n ih =>
      intro k hk hmin boundary hnot
      by_cases hi : I k=9
      · have step := (sevenNineExitPrior% nine_boundary_step) L k I H G F E
          base.admissible_I base.admissible_H base.admissible_G base.admissible_F
          base.admissible_E base.mode_I base.mode_H base.mode_G base.mode_F
          base.map_IH base.map_HG base.map_GF base.map_FE (by omega) boundary hi
        have hn : I ((k+1)+n)≠9 := by
          have hidx : (k+1)+n=k+Nat.succ n := by omega
          simpa only [hidx] using hnot
        obtain ⟨m,hkm,hmn,hmnot,mboundary,all⟩ :=
          ih (k+1) (by omega) (by omega) step.2.2.2.2 hn
        refine ⟨m,by omega,by omega,hmnot,mboundary,?_⟩
        intro u hu hum
        by_cases huk : u=k
        · subst u
          exact ⟨hi,step.1,step.2.1,step.2.2.1,step.2.2.2.1⟩
        · exact all u (by omega) hum
      · refine ⟨k,by omega,by omega,hi,boundary,?_⟩
        intro u hu hum
        omega
  have hj0 : j 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
  have htop : extended j S S=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,incoming.grow_j]
  have hhead := folded_emission_overflow j S 0
    incoming.j_admissible.1 incoming.grow_j
  rw [incoming.map_ji 0 (by omega),hj0,
    show DecimalDigits.carry j 0=0 from rfl] at hhead
  change I 0=(10+0)%10+extended j S S at hhead
  rw [htop] at hhead
  have hi0 : I 0=1 := hhead
  have reflection := base.admissible_I.2.2.2.1 0 base.admissible_I.1
  simp only [Nat.sub_zero] at reflection
  have hlast : I (L-1)=1 := by
    rw [←reflection,hi0]
  have hindex : 21+(L-1-21)=L-1 := by omega
  have hterminal : I (21+(L-1-21))≠9 := by
    rw [hindex,hlast]
    decide
  obtain ⟨k,hk21,hkEnd,hnot,hBoundary,all⟩ :=
    finiteExit (L-1-21) 21 (by omega) (by decide) hBoundary21 hterminal
  have hkL0 : k<L := by omega
  obtain ⟨hIl,hHl,hGl,hFl,hIR,hHR,hGR,hFR,hER⟩ := hBoundary
  have hIr := (eThreeSevenFolded% reverse_frame) I L k base.admissible_I hkL0
  rw [hIR] at hIr
  have hHr := (eThreeSevenFolded% reverse_frame) H L k base.admissible_H hkL0
  rw [hHR] at hHr
  have hGr := (eThreeSevenFolded% reverse_frame) G L k base.admissible_G hkL0
  rw [hGR] at hGr
  have hIH := (eThreeSevenFolded% nongrowing_emission) I L k
    base.admissible_I hkL0 base.mode_I
  rw [base.map_IH k hkL0,hIl] at hIH
  have hHG := (eThreeSevenFolded% nongrowing_emission) H L k
    base.admissible_H hkL0 base.mode_H
  rw [base.map_HG k hkL0,hHl] at hHG
  have choices := (sevenNineParityNext% next_i_choices) (I k) (H k) (G k)
    (DecimalDigits.carry I (L-(k+1))) (DecimalDigits.carry H (L-(k+1)))
    (DecimalDigits.carry G (L-(k+1)))
    ((eThreeSevenFolded% port_bit) I L (k+1) base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L (k+1) base.admissible_H)
    hIr hHr hGr hIH hHG
  have hnotLast : k≠L-1 := by
    intro hlastIndex
    rw [hlastIndex,hlast] at choices
    omega
  have hkInterior : k+1<L := by omega
  have fullRun : ∀ m, 20≤m → m<k →
      I m=9 ∧ H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9 := by
    intro m hm hmk
    by_cases hm20 : m=20
    · subst m
      exact ⟨hi20,hh20,hg20,hf20,he20⟩
    · exact all m (by omega) hmk
  have runI : ∀ m, 20≤m → m<k → I m=9 := by
    intro m hm hmk
    exact (fullRun m hm hmk).1
  obtain ⟨hodd,hcases⟩ := old.2 hi17 he17 he18 he19 he20
    k hk21 hkInterior runI hnot
  exact ⟨k,hk21,hkInterior,hodd,hcases,hIl,hHl,hGl,hFl,hIR,hHR,hGR,hFR,hER,fullRun⟩

theorem actual_sixteen_thirteen_seven_nine_run_exit
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
    ((((((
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
        k%2=1 ∧ (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧ (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧ DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧ DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧ DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧ DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧ columnSum f L m=9 ∧ columnSum e L m=9)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunParity.actual_sixteen_thirteen_seven_nine_run_parity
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
  exact (refine_sixteen_thirteen_seven_nine_run_exit R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16).2 hi17 he17 he18 he19 he20



end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunExit

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunExit.refine_sixteen_thirteen_seven_nine_run_exit
#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunExit.actual_sixteen_thirteen_seven_nine_run_exit
