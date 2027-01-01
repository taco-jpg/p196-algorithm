import Lean
import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual

/-!
Continue only the surviving I7=11, I8=8, I9=7 branch.
The accepted eleventh frame and the identical actual history remain inputs.
The next column has I12 in {9,10,12,14}, E12 in [7,9], and
A12=P12=C12=E12+9. No surviving alternative is silently discarded.
All incoming and outgoing maps are retained by the previous frame.
-/ 
namespace Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem four_nongrowing_low_ports
    (i h g f e bi bh bg bf be : Nat)
    (hi : i≤18)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (hbf : bf<2) (hbe : be<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (i=9 ∨ i=10 ∨ i=12 ∨ i=14) ∧ 7≤e ∧ e≤9 := by
  have hb : h≤9 := by unfold SevenColumn.carry at rh; omega
  have gb : g≤9 := by unfold SevenColumn.carry at rg; omega
  have fb : f≤9 := by unfold SevenColumn.carry at rf; omega
  have eb : e≤9 := by unfold SevenColumn.carry at re; omega
  have hcases : h=0 ∨ h=1 ∨ h=4 ∨ h=9 := by
    by_cases hh9 : h=9
    · exact Or.inr (Or.inr (Or.inr hh9))
    · have hh8 : h≤8 := by omega
      have hh1 : h+1<10 := by omega
      have hhb : h+bh<10 := by omega
      have hlinear : g=h+1+(h+bh) := by
        simpa only [SevenColumn.lowDigit, Nat.mod_eq_of_lt hh1,
          Nat.mod_eq_of_lt hhb] using hg
      by_cases hg9 : g=9
      · have hh4 : h=4 := by omega
        exact Or.inr (Or.inr (Or.inl hh4))
      · have hg8 : g≤8 := by omega
        have hg1 : g+1<10 := by omega
        have hgb : g+bg<10 := by omega
        have glinear : f=g+1+(g+bg) := by
          simpa only [SevenColumn.lowDigit, Nat.mod_eq_of_lt hg1,
            Nat.mod_eq_of_lt hgb] using gf
        omega
  have icases : i=9 ∨ i=10 ∨ i=12 ∨ i=14 := by
    unfold SevenColumn.lowDigit at ih
    unfold SevenColumn.carry at ri
    omega
  have elo : 7≤e := by
    unfold SevenColumn.lowDigit at hg gf fe
    unfold SevenColumn.carry at rh rg rf
    omega
  exact ⟨icases,elo,eb⟩

private theorem growing_terminal_after_nines
    (e a p c ba bp : Nat)
    (he0 : 7≤e) (he1 : e≤9) (hba : ba<2) (hbp : bp<2)
    (ea : a=SevenColumn.lowDigit e 0+SevenColumn.lowDigit 9 0)
    (ap : p=SevenColumn.lowDigit a 1+
      SevenColumn.lowDigit 18 (SevenColumn.carry a ba))
    (pc : c=SevenColumn.lowDigit p 1+
      SevenColumn.lowDigit 18 (SevenColumn.carry p bp)) :
    a=e+9 ∧ p=a ∧ c=p := by
  have ha : a=e+9 := by
    unfold SevenColumn.lowDigit at ea
    omega
  have hp : p=a := by
    unfold SevenColumn.lowDigit SevenColumn.carry at ap
    omega
  have hc : c=p := by
    unfold SevenColumn.lowDigit SevenColumn.carry at pc
    omega
  exact ⟨ha,hp,hc⟩

structure FifteenEThreeTwelveSevenTwelfthFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous : FifteenEThreeTwelveSevenElevenFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n
  twelfth_widths : 12<K ∧ 12<S ∧ 12<L ∧ 12<N ∧ 12<M ∧ 12<V
  target_cases : I 12=9 ∨ I 12=10 ∨ I 12=12 ∨ I 12=14
  e_bounds : 7≤E 12 ∧ E 12≤9
  terminal : A 12=E 12+9 ∧ P 12=A 12 ∧ C 12=P 12

theorem refine_fifteen_e_three_twelve_seven_twelfth
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenElevenFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  have tenth := history.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h11K,h11S,h11L,h11N,h11M,h11V⟩ := history.eleventh_widths
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.source_seven
  have hKne : K≠12 := by
    intro hK12
    have hs := incoming.q_admissible.2.2.2.1 0 incoming.q_admissible.1
    simp only [hK12,Nat.sub_zero,Nat.reduceSub] at hs
    rw [hq0,history.source_eleventh.1] at hs
    omega
  have h12K : 12<K := by omega
  have hKS := incoming.width_qj
  have hSL := incoming.width_ji
  have hLN := base.width_EA
  have hNM := base.width_AP
  have hMV := base.width_PC
  have h12S : 12<S := by omega
  have h12L : 12<L := by omega
  have h12N : 12<N := by omega
  have h12M : 12<M := by omega
  have h12V : 12<V := by omega
  obtain ⟨hi10,_hir11,hh10,_hj10,_hjr10⟩ := history.selected_tenth
  obtain ⟨_hj11,hi11,hir12,_hjr11⟩ := history.incoming_eleventh
  obtain ⟨hh11,hhr12,hg11,hgr12,hf11,hfr12,he11,her12⟩ :=
    history.nongrowing_eleventh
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
  obtain ⟨hcases,heLo,heHi⟩ := four_nongrowing_low_ports
    (I 12) (H 12) (G 12) (F 12) (E 12)
    (DecimalDigits.carry I (L-13)) (DecimalDigits.carry H (L-13))
    (DecimalDigits.carry G (L-13)) (DecimalDigits.carry F (L-13))
    (DecimalDigits.carry E (L-13))
    (base.admissible_I.2.2.1 12 h12L)
    ((eThreeSevenFolded% port_bit) I L 13 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 13 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 13 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 13 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 13 base.admissible_E)
    hIr hHr hGr hFr hEr hIH hHG hGF hFE
  obtain ⟨ha11,hp11,_hc11,_har11,_hpr11⟩ := history.terminal_eleventh
  have hal12 : DecimalDigits.carry A 12=1 := by
    change SevenColumn.carry (A 11) (DecimalDigits.carry A 11)=1
    rw [ha11]
    exact (eThreeEightAccepted% high_column_carry) 18 (DecimalDigits.carry A 11)
      (by decide) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded A N base.admissible_A.2.2.1
        11 (Nat.le_of_lt h11N)))
  have hpl12 : DecimalDigits.carry P 12=1 := by
    change SevenColumn.carry (P 11) (DecimalDigits.carry P 11)=1
    rw [hp11]
    exact (eThreeEightAccepted% high_column_carry) 18 (DecimalDigits.carry P 11)
      (by decide) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded P M base.admissible_P.2.2.1
        11 (Nat.le_of_lt h11M)))
  have hAr := (eThreeSevenFolded% reverse_frame) A N 12 base.admissible_A h12N
  have hPr := (eThreeSevenFolded% reverse_frame) P M 12 base.admissible_P h12M
  simp only [Nat.reduceAdd] at hAr hPr
  have hEA := (eThreeSevenFolded% growing_emission) E L 12
    base.admissible_E h12L (by decide) base.mode_E
  have hAP := (eThreeSevenFolded% growing_emission) A N 12
    base.admissible_A h12N (by decide) base.mode_A
  have hPC := (eThreeSevenFolded% growing_emission) P M 12
    base.admissible_P h12M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA hAP hPC
  rw [base.map_EA 12 h12N,hel12,he11,her12] at hEA
  rw [base.map_AP 12 h12M,hal12,ha11,←hAr] at hAP
  rw [base.map_PC 12 h12V,hpl12,hp11,←hPr] at hPC
  have hterminal := growing_terminal_after_nines
    (E 12) (A 12) (P 12) (C 12)
    (DecimalDigits.carry A (N-13)) (DecimalDigits.carry P (M-13))
    heLo heHi
    ((eThreeSevenFolded% port_bit) A N 13 base.admissible_A)
    ((eThreeSevenFolded% port_bit) P M 13 base.admissible_P) hEA hAP hPC
  exact ⟨history,⟨h12K,h12S,h12L,h12N,h12M,h12V⟩,
    hcases,⟨heLo,heHi⟩,hterminal⟩

theorem fifteen_e_three_twelve_seven_twelfth_actual_fields
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 12=9 ∨ columnSum i L 12=10 ∨
      columnSum i L 12=12 ∨ columnSum i L 12=14) ∧
    7≤columnSum e L 12 ∧ columnSum e L 12≤9 ∧
    columnSum a N 12=columnSum e L 12+9 ∧
    columnSum p M 12=columnSum a N 12 ∧
    columnSum c V 12=columnSum p M 12 ∧
    16≤columnSum c V 12 ∧ columnSum c V 12≤18 := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have result := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  obtain ⟨heLo,heHi⟩ := result.e_bounds
  obtain ⟨ha,hp,hc⟩ := result.terminal
  exact ⟨saved,result.target_cases,heLo,heHi,ha,hp,hc,by omega,by omega⟩

#print axioms refine_fifteen_e_three_twelve_seven_twelfth
#print axioms fifteen_e_three_twelve_seven_twelfth_actual_fields

end Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
