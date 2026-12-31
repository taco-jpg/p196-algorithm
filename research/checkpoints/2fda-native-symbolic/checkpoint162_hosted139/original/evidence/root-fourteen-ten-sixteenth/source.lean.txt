import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenFifteenth

/-!
A further restriction of the SAME I12=14,I13=10 actual branch.
The prior complete fifteenth tuple is retained. No infinite extension is claimed.
Existing frame extraction, width argument and folded interfaces are reused.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourteenTenSixteenth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNext
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenFifteenth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nine_lower_balance
    (u v : Nat) (hu : u<2) (hv : v<2)
    (he : 9=SevenColumn.lowDigit 9 u+SevenColumn.lowDigit 9 v) :
    SevenColumn.carry 9 u+v=1 := by
  unfold SevenColumn.lowDigit SevenColumn.carry at *
  omega

private theorem stable_incoming_values
    (i h g bi bh bg : Nat) (hi : i≤18)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=1)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh) :
    i=9 ∨ i=12 ∨ i=13 ∨ i=14 := by
  by_cases hi9 : i=9
  · exact Or.inl hi9
  · unfold SevenColumn.lowDigit SevenColumn.carry at *
    have hi10 : 10≤i := by omega
    have hh10 : h+bh<10 := by omega
    have him : (i+0)%10=i-10 := by omega
    have hibm : (i+bi)%10=i+bi-10 := by omega
    rw [him,hibm] at ih
    have hi14 : i≤14 := by omega
    have hi12 : 12≤i := by
      by_cases hn : 12≤i
      · exact hn
      · have hh3 : h≤3 := by omega
        have hm1 : (h+1)%10=h+1 := Nat.mod_eq_of_lt (by omega)
        have hmb : (h+bh)%10=h+bh := Nat.mod_eq_of_lt hh10
        rw [hm1,hmb] at hg
        omega
    exact Or.inr (by omega)

theorem refine_fourteen_ten_sixteenth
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
    DecimalDigits.carry E (L-16)=0 ∧
    16<L ∧ (I 16=9 ∨ I 16=12 ∨ I 16=13 ∨ I 16=14) := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h12K,_h12S,_h12L,_h12N,_h12M,_h12V⟩ := history.twelfth_widths
  have hKS := incoming.width_qj
  have hSL := incoming.width_ji
  obtain ⟨_old,hj13,hq13,_hi14,_hj14⟩ := refine_fourteen_ten_next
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
  have h16L : 16<L := by omega
  have h15L : 15<L := by omega
  obtain ⟨kept,hi14,hj14,hh14,hg14,hf14,he14,
    hi15,hh15,hg15,hf15,he15,hiR16,hhR16,hgR16,hfR16,heR16⟩ :=
    refine_fourteen_ten_fifteenth R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n history hi12 hi13
  have hIH15 := (eThreeSevenFolded% nongrowing_emission) I L 15
    base.admissible_I h15L base.mode_I
  simp only [Nat.reduceAdd] at hIH15
  rw [base.map_IH 15 h15L,hi15,hh15,hiR16] at hIH15
  have hHG15 := (eThreeSevenFolded% nongrowing_emission) H L 15
    base.admissible_H h15L base.mode_H
  simp only [Nat.reduceAdd] at hHG15
  rw [base.map_HG 15 h15L,hh15,hg15,hhR16] at hHG15
  have hil16 : DecimalDigits.carry I 16=0 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 15 (by omega)
    have he := nine_lower_balance (DecimalDigits.carry I 15) 1 (by omega) (by decide) hIH15
    change SevenColumn.carry (I 15) (DecimalDigits.carry I 15)=0
    rw [hi15]
    omega
  have hhl16 : DecimalDigits.carry H 16=1 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 15 (by omega)
    have he := nine_lower_balance (DecimalDigits.carry H 15) 0 (by omega) (by decide) hHG15
    change SevenColumn.carry (H 15) (DecimalDigits.carry H 15)=1
    rw [hh15]
    omega
  have hIr16 := (eThreeSevenFolded% reverse_frame) I L 16 base.admissible_I h16L
  simp only [Nat.reduceAdd] at hIr16
  rw [hiR16] at hIr16
  have hHr16 := (eThreeSevenFolded% reverse_frame) H L 16 base.admissible_H h16L
  simp only [Nat.reduceAdd] at hHr16
  rw [hhR16] at hHr16
  have hGr16 := (eThreeSevenFolded% reverse_frame) G L 16 base.admissible_G h16L
  simp only [Nat.reduceAdd] at hGr16
  rw [hgR16] at hGr16
  have hIH16 := (eThreeSevenFolded% nongrowing_emission) I L 16
    base.admissible_I h16L base.mode_I
  simp only [Nat.reduceAdd] at hIH16
  rw [base.map_IH 16 h16L,hil16] at hIH16
  have hHG16 := (eThreeSevenFolded% nongrowing_emission) H L 16
    base.admissible_H h16L base.mode_H
  simp only [Nat.reduceAdd] at hHG16
  rw [base.map_HG 16 h16L,hhl16] at hHG16
  have hcases := stable_incoming_values (I 16) (H 16) (G 16)
    (DecimalDigits.carry I (L-17)) (DecimalDigits.carry H (L-17))
    (DecimalDigits.carry G (L-17)) (base.admissible_I.2.2.1 16 h16L)
    ((eThreeSevenFolded% port_bit) I L 17 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 17 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 17 base.admissible_G)
    hIr16 hHr16 hGr16 hIH16 hHG16
  exact ⟨kept,hi14,hj14,hh14,hg14,hf14,he14,hi15,hh15,hg15,hf15,he15,
    hiR16,hhR16,hgR16,hfR16,heR16,h16L,hcases⟩

theorem actual_fourteen_ten_sixteenth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧ columnSum i L 14=5 ∧ columnSum i L 15=9 ∧
    16<L ∧ (columnSum i L 16=9 ∨ columnSum i L 16=12 ∨
      columnSum i L 16=13 ∨ columnSum i L 16=14) := by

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
  have result := refine_fourteen_ten_sixteenth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_kept,hi14,_hj14,_hh14,_hg14,_hf14,_he14,hi15,
    _hh15,_hg15,_hf15,_he15,_hiR16,_hhR16,_hgR16,_hfR16,_heR16,h16L,hcases⟩ := result
  exact ⟨saved,hi14,hi15,h16L,hcases⟩

end Actual196FirstGrowingFifteenEThreeTwelveFourteenTenSixteenth

#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenSixteenth.refine_fourteen_ten_sixteenth
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourteenTenSixteenth.actual_fourteen_ten_sixteenth
