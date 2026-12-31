import P196.Actual196FirstGrowingOneSixteenFourteenScalar
import P196.Actual196C2BOneJZeroPositiveEarlierActual

/-!
A full SAME-word contradiction for v=1, I6=16, I7=14 and I8>=5.
The complete original C-to-B-to-D-to-R-to-S maps remain explicit.
The original S5 alternative supplies the reverse port of the SAME B.
No actual predecessor or original first-hit premise is inferred by this module.
-/
namespace Actual196FirstGrowingOneSixteenFourteenCoupling

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure OneOriginalSuccessorFrame
    (V W : Nat) (C B D R S : Nat → Nat) : Prop where
  width : 8≤V
  width_RS : V+1=W
  admissible_C : Admissible V C
  admissible_B : Admissible V B
  admissible_D : Admissible V D
  admissible_R : Admissible V R
  admissible_S : Admissible W S
  mode_C : DecimalDigits.carry C V=0
  mode_B : DecimalDigits.carry B V=0
  mode_D : DecimalDigits.carry D V=0
  mode_R : DecimalDigits.carry R V=1
  map_CB : ∀ k, k<V → nextColumns C V k=B k
  map_BD : ∀ k, k<V → nextColumns B V k=D k
  map_DR : ∀ k, k<V → nextColumns D V k=R k
  map_RS : ∀ k, k<W → nextColumns R V k=S k
  prefix_C : wordPrefix C 6=[1,4,7,4,5,8]
  prefix_B : wordPrefix B 5=[2,8,14,8,10]
  prefix_D : wordPrefix D 5=[4,17,8,18,1]
  prefix_R : wordPrefix R 5=[9,14,18,16,4]
  back_C_six : DecimalDigits.carry C (V-6)=1
  terminal_sixth : S 5=7 ∨ S 5=8

private theorem back_bit (q : Nat → Nat) (K k : Nat)
    (ha : Admissible K q) : DecimalDigits.carry q (K-k)<2 := by
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-k) (Nat.sub_le K k)
  omega

private theorem nongrowing_cell
    (K k : Nat) (q z : Nat → Nat)
    (ha : Admissible K q) (hk : k<K)
    (hm : DecimalDigits.carry q K=0)
    (hz : ∀ j, j<K → nextColumns q K j=z j) :
    z k=SevenColumn.lowDigit (q k) (DecimalDigits.carry q k)+
      SevenColumn.lowDigit (q k) (DecimalDigits.carry q (K-(k+1))) := by
  have he := (positiveBoundaryAccepted% nongrowing_emission) q K k ha hk hm
  rw [hz k hk] at he
  exact he

private theorem growing_cell
    (K T k : Nat) (q z : Nat → Nat)
    (ha : Admissible K q) (hKT : K+1=T) (hk : k<K) (hkpos : 0<k)
    (hm : DecimalDigits.carry q K=1)
    (hz : ∀ j, j<T → nextColumns q K j=z j) :
    z k=SevenColumn.lowDigit (q k) (DecimalDigits.carry q k)+
      SevenColumn.lowDigit (q (k-1)) (DecimalDigits.carry q (K-k)) := by
  have he := (positiveBoundaryAccepted% growing_emission) q K k ha hk hkpos hm
  rw [hz k (by omega)] at he
  exact he

private theorem one_original_initial_ports
    (V W : Nat) (C B D R S : Nat → Nat)
    (original : OneOriginalSuccessorFrame V W C B D R S) :
    DecimalDigits.carry C 6=0 ∧ DecimalDigits.carry B (V-6)=1 := by
  have hV := original.width
  have hc0 : C 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) original.prefix_C
  have hc1 : C 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) original.prefix_C
  have hc2 : C 2=7 := congrArg (fun xs : List Nat => xs.getD 2 0) original.prefix_C
  have hc3 : C 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) original.prefix_C
  have hc4 : C 4=5 := congrArg (fun xs : List Nat => xs.getD 4 0) original.prefix_C
  have hc5 : C 5=8 := congrArg (fun xs : List Nat => xs.getD 5 0) original.prefix_C
  have hb0 : B 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) original.prefix_B
  have hb1 : B 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) original.prefix_B
  have hb2 : B 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) original.prefix_B
  have hb3 : B 3=8 := congrArg (fun xs : List Nat => xs.getD 3 0) original.prefix_B
  have hb4 : B 4=10 := congrArg (fun xs : List Nat => xs.getD 4 0) original.prefix_B
  have hd0 : D 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) original.prefix_D
  have hd1 : D 1=17 := congrArg (fun xs : List Nat => xs.getD 1 0) original.prefix_D
  have hd2 : D 2=8 := congrArg (fun xs : List Nat => xs.getD 2 0) original.prefix_D
  have hd3 : D 3=18 := congrArg (fun xs : List Nat => xs.getD 3 0) original.prefix_D
  have hd4 : D 4=1 := congrArg (fun xs : List Nat => xs.getD 4 0) original.prefix_D
  have hr0 : R 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) original.prefix_R
  have hr1 : R 1=14 := congrArg (fun xs : List Nat => xs.getD 1 0) original.prefix_R
  have hr2 : R 2=18 := congrArg (fun xs : List Nat => xs.getD 2 0) original.prefix_R
  have hr3 : R 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) original.prefix_R
  have hr4 : R 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) original.prefix_R
  have hloC : DecimalDigits.carry C 5=0 := by
    simp only [DecimalDigits.carry,hc0,hc1,hc2,hc3,hc4,Nat.reduceAdd,Nat.reduceDiv]
  have hloC6 : DecimalDigits.carry C 6=0 := by
    change (C 5+DecimalDigits.carry C 5)/10=0
    simp only [hc5,hloC,Nat.reduceAdd,Nat.reduceDiv]
  have hloB : DecimalDigits.carry B 5=1 := by
    simp only [DecimalDigits.carry,hb0,hb1,hb2,hb3,hb4,Nat.reduceAdd,Nat.reduceDiv]
  have hloD : DecimalDigits.carry D 5=0 := by
    simp only [DecimalDigits.carry,hd0,hd1,hd2,hd3,hd4,Nat.reduceAdd,Nat.reduceDiv]
  have hloR : DecimalDigits.carry R 5=0 := by
    simp only [DecimalDigits.carry,hr0,hr1,hr2,hr3,hr4,Nat.reduceAdd,Nat.reduceDiv]
  have hCB := nongrowing_cell V 5 C B original.admissible_C
    (by omega) original.mode_C original.map_CB
  have hb5 : B 5=17 := by
    simpa only [Nat.reduceAdd,hc5,hloC,original.back_C_six,
      SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] using hCB
  have hBD := nongrowing_cell V 5 B D original.admissible_B
    (by omega) original.mode_B original.map_BD
  have hDR := nongrowing_cell V 5 D R original.admissible_D
    (by omega) original.mode_D original.map_DR
  have hRS := growing_cell V W 5 R S original.admissible_R original.width_RS
    (by omega) (by decide) original.mode_R original.map_RS
  have hrevR := (positiveBoundaryAccepted% reverse_frame) R V 5
    original.admissible_R (by omega)
  have hBD' : D 5=SevenColumn.lowDigit 17 1+
      SevenColumn.lowDigit 17 (DecimalDigits.carry B (V-6)) := by
    simpa only [Nat.reduceAdd,hb5,hloB] using hBD
  have hDR' : R 5=SevenColumn.lowDigit (D 5) 0+
      SevenColumn.lowDigit (D 5) (DecimalDigits.carry D (V-6)) := by
    simpa only [Nat.reduceAdd,hloD] using hDR
  have hRS' : S 5=SevenColumn.lowDigit (R 5) 0+
      SevenColumn.lowDigit 4
        (SevenColumn.carry (R 5) (DecimalDigits.carry R (V-6))) := by
    rw [← hrevR] at hRS
    simpa only [Nat.reduceAdd,Nat.reduceSub,hloR,hr4] using hRS
  exact ⟨hloC6,(one_original_fifth_reverse_one (D 5) (R 5) (S 5)
    (DecimalDigits.carry B (V-6)) (DecimalDigits.carry D (V-6))
    (DecimalDigits.carry R (V-6))
    (back_bit B V 6 original.admissible_B)
    (back_bit D V 6 original.admissible_D)
    (back_bit R V 6 original.admissible_R)
    hBD' hDR' hRS' original.terminal_sixth).1⟩

theorem one_sixteen_fourteen_full_successor_impossible
    (L N M V W : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (original : OneOriginalSuccessorFrame V W C B D R S)
    (hL : 9≤L) (hi6 : I 6=16) (hi7 : I 7=14) (hi8 : 5≤I 8) :
    False := by
  have hLN := input.width_EA
  have hNM := input.width_AP
  have hMV := input.width_PC
  obtain ⟨loC6,backB6⟩ := one_original_initial_ports V W C B D R S original
  have bitsI (j : Nat) : DecimalDigits.carry I (L-j)<2 :=
    back_bit I L j input.admissible_I
  have bitsH (j : Nat) : DecimalDigits.carry H (L-j)<2 :=
    back_bit H L j input.admissible_H
  have bitsG (j : Nat) : DecimalDigits.carry G (L-j)<2 :=
    back_bit G L j input.admissible_G
  have bitsF (j : Nat) : DecimalDigits.carry F (L-j)<2 :=
    back_bit F L j input.admissible_F
  have bitsE (j : Nat) : DecimalDigits.carry E (L-j)<2 :=
    back_bit E L j input.admissible_E
  have bitsA (j : Nat) : DecimalDigits.carry A (N-j)<2 :=
    back_bit A N j input.admissible_A
  have bitsP (j : Nat) : DecimalDigits.carry P (M-j)<2 :=
    back_bit P M j input.admissible_P
  have bitsC (j : Nat) : DecimalDigits.carry C (V-j)<2 :=
    back_bit C V j input.admissible_C
  have bitsB (j : Nat) : DecimalDigits.carry B (V-j)<2 :=
    back_bit B V j original.admissible_B
  have revG6 : SevenColumn.carry (G 6)
      (DecimalDigits.carry G (L-7))=DecimalDigits.carry G (L-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) G L 6
        input.admissible_G (by omega))
  rw [input.back_G_six] at revG6
  have revE6 : SevenColumn.carry (E 6)
      (DecimalDigits.carry E (L-7))=DecimalDigits.carry E (L-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) E L 6
        input.admissible_E (by omega))
  have revA6 : SevenColumn.carry (A 6)
      (DecimalDigits.carry A (N-7))=DecimalDigits.carry A (N-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) A N 6
        input.admissible_A (by omega))
  have revP6 : SevenColumn.carry (P 6)
      (DecimalDigits.carry P (M-7))=DecimalDigits.carry P (M-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) P M 6
        input.admissible_P (by omega))
  have revC6 : SevenColumn.carry (C 6)
      (DecimalDigits.carry C (V-7))=DecimalDigits.carry C (V-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) C V 6
        input.admissible_C (by omega))
  rw [input.back_C_six] at revC6
  have revB6 : SevenColumn.carry (B 6)
      (DecimalDigits.carry B (V-7))=DecimalDigits.carry B (V-6) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) B V 6
        original.admissible_B (by omega))
  rw [backB6] at revB6
  have mapIH6 := nongrowing_cell L 6 I H
    input.admissible_I (by omega)
    input.mode_I input.map_IH
  change H 6=SevenColumn.lowDigit (I 6) (DecimalDigits.carry I 6)+
    SevenColumn.lowDigit (I 6) (DecimalDigits.carry I (L-7)) at mapIH6
  rw [input.low_I_six,hi6] at mapIH6
  have mapHG6 := nongrowing_cell L 6 H G
    input.admissible_H (by omega)
    input.mode_H input.map_HG
  change G 6=SevenColumn.lowDigit (H 6) (DecimalDigits.carry H 6)+
    SevenColumn.lowDigit (H 6) (DecimalDigits.carry H (L-7)) at mapHG6
  rw [input.low_H_six] at mapHG6
  have mapGF6 := nongrowing_cell L 6 G F
    input.admissible_G (by omega)
    input.mode_G input.map_GF
  change F 6=SevenColumn.lowDigit (G 6) (DecimalDigits.carry G 6)+
    SevenColumn.lowDigit (G 6) (DecimalDigits.carry G (L-7)) at mapGF6
  rw [input.low_G_six] at mapGF6
  have mapFE6 := nongrowing_cell L 6 F E
    input.admissible_F (by omega)
    input.mode_F input.map_FE
  change E 6=SevenColumn.lowDigit (F 6) (DecimalDigits.carry F 6)+
    SevenColumn.lowDigit (F 6) (DecimalDigits.carry F (L-7)) at mapFE6
  rw [input.low_F_six] at mapFE6
  have mapEA6 := growing_cell L N 6 E A
    input.admissible_E input.width_EA (by omega) (by decide)
    input.mode_E input.map_EA
  change A 6=SevenColumn.lowDigit (E 6) (DecimalDigits.carry E 6)+
    SevenColumn.lowDigit (E 5) (DecimalDigits.carry E (L-6)) at mapEA6
  rw [input.low_E_six,input.previous_E,← revE6] at mapEA6
  have mapAP6 := growing_cell N M 6 A P
    input.admissible_A input.width_AP (by omega) (by decide)
    input.mode_A input.map_AP
  change P 6=SevenColumn.lowDigit (A 6) (DecimalDigits.carry A 6)+
    SevenColumn.lowDigit (A 5) (DecimalDigits.carry A (N-6)) at mapAP6
  rw [input.low_A_six,input.previous_A,← revA6] at mapAP6
  have mapPC6 := growing_cell M V 6 P C
    input.admissible_P input.width_PC (by omega) (by decide)
    input.mode_P input.map_PC
  change C 6=SevenColumn.lowDigit (P 6) (DecimalDigits.carry P 6)+
    SevenColumn.lowDigit (P 5) (DecimalDigits.carry P (M-6)) at mapPC6
  rw [input.low_P_six,input.previous_P,← revP6] at mapPC6
  have mapCB6 := nongrowing_cell V 6 C B
    original.admissible_C (by omega)
    original.mode_C original.map_CB
  change B 6=SevenColumn.lowDigit (C 6) (DecimalDigits.carry C 6)+
    SevenColumn.lowDigit (C 6) (DecimalDigits.carry C (V-7)) at mapCB6
  rw [loC6] at mapCB6
  have boundP6 := input.admissible_P.2.2.1 6 (by omega)
  obtain ⟨valH6,valG6,valF6,valE6,valA6,valP6,valC6,_valB6,
      _backI7,backH7,backG7,_backF7,backC7,backB7⟩ :=
    one_sixteen_sixth_values (H 6) (G 6) (F 6) (E 6) (A 6) (P 6) (C 6) (B 6)
      (DecimalDigits.carry I (L-7)) (DecimalDigits.carry H (L-7))
      (DecimalDigits.carry G (L-7)) (DecimalDigits.carry F (L-7))
      (DecimalDigits.carry E (L-7)) (DecimalDigits.carry A (N-7))
      (DecimalDigits.carry P (M-7)) (DecimalDigits.carry C (V-7))
      (DecimalDigits.carry B (V-7)) (by omega)
      (bitsI 7) (bitsH 7) (bitsG 7) (bitsF 7) (bitsE 7)
      (bitsA 7) (bitsP 7) (bitsC 7) (bitsB 7)
      mapIH6 mapHG6 revG6 mapGF6 mapFE6
      (by simpa only [Nat.reduceAdd] using mapEA6)
      (by simpa only [Nat.reduceAdd] using mapAP6)
      (by simpa only [Nat.reduceAdd] using mapPC6)
      revC6 mapCB6 revB6
  have loI7 : DecimalDigits.carry I 7=1 := by
    change (I 6+DecimalDigits.carry I 6)/10=1
    simp only [hi6,input.low_I_six,Nat.reduceAdd,Nat.reduceDiv]
  have loH7 : DecimalDigits.carry H 7=1 := by
    change (H 6+DecimalDigits.carry H 6)/10=1
    simp only [valH6,input.low_H_six,Nat.reduceAdd,Nat.reduceDiv]
  have loG7 : DecimalDigits.carry G 7=1 := by
    change (G 6+DecimalDigits.carry G 6)/10=1
    simp only [valG6,input.low_G_six,Nat.reduceAdd,Nat.reduceDiv]
  have loF7 : DecimalDigits.carry F 7=0 := by
    change (F 6+DecimalDigits.carry F 6)/10=0
    simp only [valF6,input.low_F_six,Nat.reduceAdd,Nat.reduceDiv]
  have loE7 : DecimalDigits.carry E 7=0 := by
    change (E 6+DecimalDigits.carry E 6)/10=0
    simp only [valE6,input.low_E_six,Nat.reduceAdd,Nat.reduceDiv]
  have loA7 : DecimalDigits.carry A 7=0 := by
    change (A 6+DecimalDigits.carry A 6)/10=0
    simp only [valA6,input.low_A_six,Nat.reduceAdd,Nat.reduceDiv]
  have loP7 : DecimalDigits.carry P 7=1 := by
    change (P 6+DecimalDigits.carry P 6)/10=1
    simp only [valP6,input.low_P_six,Nat.reduceAdd,Nat.reduceDiv]
  have loC7 : DecimalDigits.carry C 7=0 := by
    change (C 6+DecimalDigits.carry C 6)/10=0
    simp only [valC6,loC6,Nat.reduceAdd,Nat.reduceDiv]
  have revH7 : SevenColumn.carry (H 7)
      (DecimalDigits.carry H (L-8))=DecimalDigits.carry H (L-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) H L 7
        input.admissible_H (by omega))
  rw [backH7] at revH7
  have revG7 : SevenColumn.carry (G 7)
      (DecimalDigits.carry G (L-8))=DecimalDigits.carry G (L-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) G L 7
        input.admissible_G (by omega))
  rw [backG7] at revG7
  have revE7 : SevenColumn.carry (E 7)
      (DecimalDigits.carry E (L-8))=DecimalDigits.carry E (L-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) E L 7
        input.admissible_E (by omega))
  have revA7 : SevenColumn.carry (A 7)
      (DecimalDigits.carry A (N-8))=DecimalDigits.carry A (N-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) A N 7
        input.admissible_A (by omega))
  have revP7 : SevenColumn.carry (P 7)
      (DecimalDigits.carry P (M-8))=DecimalDigits.carry P (M-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) P M 7
        input.admissible_P (by omega))
  have revC7 : SevenColumn.carry (C 7)
      (DecimalDigits.carry C (V-8))=DecimalDigits.carry C (V-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) C V 7
        input.admissible_C (by omega))
  rw [backC7] at revC7
  have revB7 : SevenColumn.carry (B 7)
      (DecimalDigits.carry B (V-8))=DecimalDigits.carry B (V-7) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) B V 7
        original.admissible_B (by omega))
  rw [backB7] at revB7
  have mapIH7 := nongrowing_cell L 7 I H
    input.admissible_I (by omega)
    input.mode_I input.map_IH
  change H 7=SevenColumn.lowDigit (I 7) (DecimalDigits.carry I 7)+
    SevenColumn.lowDigit (I 7) (DecimalDigits.carry I (L-8)) at mapIH7
  rw [loI7,hi7] at mapIH7
  have mapHG7 := nongrowing_cell L 7 H G
    input.admissible_H (by omega)
    input.mode_H input.map_HG
  change G 7=SevenColumn.lowDigit (H 7) (DecimalDigits.carry H 7)+
    SevenColumn.lowDigit (H 7) (DecimalDigits.carry H (L-8)) at mapHG7
  rw [loH7] at mapHG7
  have mapGF7 := nongrowing_cell L 7 G F
    input.admissible_G (by omega)
    input.mode_G input.map_GF
  change F 7=SevenColumn.lowDigit (G 7) (DecimalDigits.carry G 7)+
    SevenColumn.lowDigit (G 7) (DecimalDigits.carry G (L-8)) at mapGF7
  rw [loG7] at mapGF7
  have mapFE7 := nongrowing_cell L 7 F E
    input.admissible_F (by omega)
    input.mode_F input.map_FE
  change E 7=SevenColumn.lowDigit (F 7) (DecimalDigits.carry F 7)+
    SevenColumn.lowDigit (F 7) (DecimalDigits.carry F (L-8)) at mapFE7
  rw [loF7] at mapFE7
  have mapEA7 := growing_cell L N 7 E A
    input.admissible_E input.width_EA (by omega) (by decide)
    input.mode_E input.map_EA
  change A 7=SevenColumn.lowDigit (E 7) (DecimalDigits.carry E 7)+
    SevenColumn.lowDigit (E 6) (DecimalDigits.carry E (L-7)) at mapEA7
  rw [loE7,valE6,← revE7] at mapEA7
  have mapAP7 := growing_cell N M 7 A P
    input.admissible_A input.width_AP (by omega) (by decide)
    input.mode_A input.map_AP
  change P 7=SevenColumn.lowDigit (A 7) (DecimalDigits.carry A 7)+
    SevenColumn.lowDigit (A 6) (DecimalDigits.carry A (N-7)) at mapAP7
  rw [loA7,valA6,← revA7] at mapAP7
  have mapPC7 := growing_cell M V 7 P C
    input.admissible_P input.width_PC (by omega) (by decide)
    input.mode_P input.map_PC
  change C 7=SevenColumn.lowDigit (P 7) (DecimalDigits.carry P 7)+
    SevenColumn.lowDigit (P 6) (DecimalDigits.carry P (M-7)) at mapPC7
  rw [loP7,valP6,← revP7] at mapPC7
  have mapCB7 := nongrowing_cell V 7 C B
    original.admissible_C (by omega)
    original.mode_C original.map_CB
  change B 7=SevenColumn.lowDigit (C 7) (DecimalDigits.carry C 7)+
    SevenColumn.lowDigit (C 7) (DecimalDigits.carry C (V-8)) at mapCB7
  rw [loC7] at mapCB7
  obtain ⟨valH7,valG7,valF7,valE7,valA7,valP7,valC7,_valB7,
      backI8,backH8,backG8,_backF8,backC8,backB8⟩ :=
    one_fourteen_seventh_values (H 7) (G 7) (F 7) (E 7) (A 7) (P 7) (C 7) (B 7)
      (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
      (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
      (DecimalDigits.carry E (L-8)) (DecimalDigits.carry A (N-8))
      (DecimalDigits.carry P (M-8)) (DecimalDigits.carry C (V-8))
      (DecimalDigits.carry B (V-8))
      (bitsI 8) (bitsH 8) (bitsG 8) (bitsF 8) (bitsE 8)
      (bitsA 8) (bitsP 8) (bitsC 8) (bitsB 8)
      mapIH7 revH7 mapHG7 revG7 mapGF7 mapFE7
      mapEA7 mapAP7 mapPC7 revC7 mapCB7 revB7
  have loI8 : DecimalDigits.carry I 8=1 := by
    change (I 7+DecimalDigits.carry I 7)/10=1
    simp only [hi7,loI7,Nat.reduceAdd,Nat.reduceDiv]
  have loH8 : DecimalDigits.carry H 8=1 := by
    change (H 7+DecimalDigits.carry H 7)/10=1
    simp only [valH7,loH7,Nat.reduceAdd,Nat.reduceDiv]
  have loG8 : DecimalDigits.carry G 8=1 := by
    change (G 7+DecimalDigits.carry G 7)/10=1
    simp only [valG7,loG7,Nat.reduceAdd,Nat.reduceDiv]
  have loF8 : DecimalDigits.carry F 8=0 := by
    change (F 7+DecimalDigits.carry F 7)/10=0
    simp only [valF7,loF7,Nat.reduceAdd,Nat.reduceDiv]
  have loE8 : DecimalDigits.carry E 8=0 := by
    change (E 7+DecimalDigits.carry E 7)/10=0
    simp only [valE7,loE7,Nat.reduceAdd,Nat.reduceDiv]
  have loA8 : DecimalDigits.carry A 8=0 := by
    change (A 7+DecimalDigits.carry A 7)/10=0
    simp only [valA7,loA7,Nat.reduceAdd,Nat.reduceDiv]
  have loP8 : DecimalDigits.carry P 8=0 := by
    change (P 7+DecimalDigits.carry P 7)/10=0
    simp only [valP7,loP7,Nat.reduceAdd,Nat.reduceDiv]
  have loC8 : DecimalDigits.carry C 8=1 := by
    change (C 7+DecimalDigits.carry C 7)/10=1
    simp only [valC7,loC7,Nat.reduceAdd,Nat.reduceDiv]
  have revI8 : SevenColumn.carry (I 8)
      (DecimalDigits.carry I (L-9))=DecimalDigits.carry I (L-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) I L 8
        input.admissible_I (by omega))
  rw [backI8] at revI8
  have revH8 : SevenColumn.carry (H 8)
      (DecimalDigits.carry H (L-9))=DecimalDigits.carry H (L-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) H L 8
        input.admissible_H (by omega))
  rw [backH8] at revH8
  have revG8 : SevenColumn.carry (G 8)
      (DecimalDigits.carry G (L-9))=DecimalDigits.carry G (L-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) G L 8
        input.admissible_G (by omega))
  rw [backG8] at revG8
  have revE8 : SevenColumn.carry (E 8)
      (DecimalDigits.carry E (L-9))=DecimalDigits.carry E (L-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) E L 8
        input.admissible_E (by omega))
  have revA8 : SevenColumn.carry (A 8)
      (DecimalDigits.carry A (N-9))=DecimalDigits.carry A (N-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) A N 8
        input.admissible_A (by omega))
  have revP8 : SevenColumn.carry (P 8)
      (DecimalDigits.carry P (M-9))=DecimalDigits.carry P (M-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) P M 8
        input.admissible_P (by omega))
  have revC8 : SevenColumn.carry (C 8)
      (DecimalDigits.carry C (V-9))=DecimalDigits.carry C (V-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) C V 8
        input.admissible_C (by omega))
  rw [backC8] at revC8
  have revB8 : SevenColumn.carry (B 8)
      (DecimalDigits.carry B (V-9))=DecimalDigits.carry B (V-8) := by
    simpa only [Nat.reduceAdd] using
      ((positiveBoundaryAccepted% reverse_frame) B V 8
        original.admissible_B (by omega))
  rw [backB8] at revB8
  have mapIH8 := nongrowing_cell L 8 I H
    input.admissible_I (by omega)
    input.mode_I input.map_IH
  change H 8=SevenColumn.lowDigit (I 8) (DecimalDigits.carry I 8)+
    SevenColumn.lowDigit (I 8) (DecimalDigits.carry I (L-9)) at mapIH8
  rw [loI8] at mapIH8
  have mapHG8 := nongrowing_cell L 8 H G
    input.admissible_H (by omega)
    input.mode_H input.map_HG
  change G 8=SevenColumn.lowDigit (H 8) (DecimalDigits.carry H 8)+
    SevenColumn.lowDigit (H 8) (DecimalDigits.carry H (L-9)) at mapHG8
  rw [loH8] at mapHG8
  have mapGF8 := nongrowing_cell L 8 G F
    input.admissible_G (by omega)
    input.mode_G input.map_GF
  change F 8=SevenColumn.lowDigit (G 8) (DecimalDigits.carry G 8)+
    SevenColumn.lowDigit (G 8) (DecimalDigits.carry G (L-9)) at mapGF8
  rw [loG8] at mapGF8
  have mapFE8 := nongrowing_cell L 8 F E
    input.admissible_F (by omega)
    input.mode_F input.map_FE
  change E 8=SevenColumn.lowDigit (F 8) (DecimalDigits.carry F 8)+
    SevenColumn.lowDigit (F 8) (DecimalDigits.carry F (L-9)) at mapFE8
  rw [loF8] at mapFE8
  have mapEA8 := growing_cell L N 8 E A
    input.admissible_E input.width_EA (by omega) (by decide)
    input.mode_E input.map_EA
  change A 8=SevenColumn.lowDigit (E 8) (DecimalDigits.carry E 8)+
    SevenColumn.lowDigit (E 7) (DecimalDigits.carry E (L-8)) at mapEA8
  rw [loE8,valE7,← revE8] at mapEA8
  have mapAP8 := growing_cell N M 8 A P
    input.admissible_A input.width_AP (by omega) (by decide)
    input.mode_A input.map_AP
  change P 8=SevenColumn.lowDigit (A 8) (DecimalDigits.carry A 8)+
    SevenColumn.lowDigit (A 7) (DecimalDigits.carry A (N-8)) at mapAP8
  rw [loA8,valA7,← revA8] at mapAP8
  have mapPC8 := growing_cell M V 8 P C
    input.admissible_P input.width_PC (by omega) (by decide)
    input.mode_P input.map_PC
  change C 8=SevenColumn.lowDigit (P 8) (DecimalDigits.carry P 8)+
    SevenColumn.lowDigit (P 7) (DecimalDigits.carry P (M-8)) at mapPC8
  rw [loP8,valP7,← revP8] at mapPC8
  have mapCB8 := nongrowing_cell V 8 C B
    original.admissible_C (by omega)
    original.mode_C original.map_CB
  change B 8=SevenColumn.lowDigit (C 8) (DecimalDigits.carry C 8)+
    SevenColumn.lowDigit (C 8) (DecimalDigits.carry C (V-9)) at mapCB8
  rw [loC8] at mapCB8
  exact one_fourteen_eighth_impossible
    (I 8) (H 8) (G 8) (F 8) (E 8) (A 8) (P 8) (C 8) (B 8)
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
    (DecimalDigits.carry E (L-9)) (DecimalDigits.carry A (N-9))
    (DecimalDigits.carry P (M-9)) (DecimalDigits.carry C (V-9))
    (DecimalDigits.carry B (V-9)) hi8
    (bitsI 9) (bitsH 9) (bitsG 9) (bitsF 9) (bitsE 9)
    (bitsA 9) (bitsP 9) (bitsC 9) (bitsB 9)
    revI8 mapIH8 revH8 mapHG8 revG8 mapGF8 mapFE8
    mapEA8 mapAP8 mapPC8 revC8 mapCB8 revB8

end Actual196FirstGrowingOneSixteenFourteenCoupling

#print axioms Actual196FirstGrowingOneSixteenFourteenCoupling.one_sixteen_fourteen_full_successor_impossible
