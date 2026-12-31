import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightSuccessor
import P196.Actual196FirstGrowingFifteenEThreeTenLowNinth

/-!
The original S5=8 branch with C6=9,C7=14 or15 has SAME R5=4,R6=1,S6=5.
The selected I7=10 history supplies the high seventh column and the extreme
I/H/G ninth ports. All original words, maps and actual witnesses remain.
The new R prefix is retained; this source asserts no prefix obstruction.
Fixed-prefix normalization and the earlier fifth cases are reused.
-/
namespace Actual196C2BOneHighSeventhTerminalEight

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneEarlierFifthSuccessorScalar
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneLowSeventhTerminalActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "highSeventhEightPending%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeEightSuccessor
    (`Actual196FirstGrowingFifteenEThreeEightSuccessor ++ n.getId)))

theorem high_seventh_eight_scalar
    (c7 b7 d7 r6 s6 rc8 rb8 rd8 rd7 rr6 rr7 : Nat)
    (hc7 : c7=14 ∨ c7=15)
    (hc8 : rc8≤1) (hb8 : rb8≤1) (hd8 : rd8≤1) (hr7 : rr7≤1)
    (hB7 : b7=SevenColumn.lowDigit c7 0+SevenColumn.lowDigit c7 rc8)
    (hBr7 : SevenColumn.carry b7 rb8=1)
    (hD7 : d7=SevenColumn.lowDigit b7 1+SevenColumn.lowDigit b7 rb8)
    (hDr7 : SevenColumn.carry d7 rd8=rd7)
    (hR6 : r6=SevenColumn.lowDigit 0 1+SevenColumn.lowDigit 0 rd7)
    (hRr6 : SevenColumn.carry r6 rr7=rr6)
    (hS6 : s6=SevenColumn.lowDigit r6 0+SevenColumn.lowDigit 4 rr6) :
    d7≤4 ∧ r6=1 ∧ rr6=0 ∧ s6=5 := by
  have hc8Cases : rc8=0 ∨ rc8=1 := by omega
  have hb8Cases : rb8=0 ∨ rb8=1 := by omega
  have hd8Cases : rd8=0 ∨ rd8=1 := by omega
  have hr7Cases : rr7=0 ∨ rr7=1 := by omega
  rcases hc7 with rfl | rfl <;>
    rcases hc8Cases with rfl | rfl <;>
    rcases hb8Cases with rfl | rfl <;>
    rcases hd8Cases with rfl | rfl <;>
    rcases hr7Cases with rfl | rfl <;>
    simp_all [SevenColumn.lowDigit,SevenColumn.carry] <;> omega

theorem original_high_seventh_terminal_eight
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hc6 : C 6=9) (hc7 : C 7=14 ∨ C 7=15) (hs5 : S 5=8) :
    R 5=4 ∧ R 6=1 ∧ S 6=5 := by
  have hV := history.width
  have hVW := history.width_RS
  obtain ⟨hc5,hcl5,hcl6,hbl5,hdl5,hrl5,hr4⟩ :=
    (highSeventhEightPending% fixed_prefix_lower_carries) V W C B D R S history
  have hCbit7 := DecimalDigits.carry_bounded C V history.admissible_C.2.2.1
    (V-7) (Nat.sub_le V 7)
  have hCr6 := (positiveBoundaryAccepted% reverse_frame) C V 6 history.admissible_C (by omega)
  simp only [Nat.reduceAdd] at hCr6
  rw [hc6,history.back_C_six] at hCr6
  have hCback7 : DecimalDigits.carry C (V-7)=1 := by
    unfold SevenColumn.carry at hCr6
    omega
  have hcl7 : DecimalDigits.carry C 7=0 := by
    change (C 6+DecimalDigits.carry C 6)/10=0
    rw [hc6,hcl6]
  have hB5 := (positiveBoundaryAccepted% nongrowing_emission) C V 5
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB5
  rw [history.map_CB 5 (by omega),hc5,hcl5,history.back_C_six] at hB5
  have hb5 : B 5=15 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB5
  have hB6 := (positiveBoundaryAccepted% nongrowing_emission) C V 6
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB6
  rw [history.map_CB 6 (by omega),hc6,hcl6,hCback7] at hB6
  have hb6 : B 6=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB6
  have hB7 := (positiveBoundaryAccepted% nongrowing_emission) C V 7
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB7
  rw [history.map_CB 7 (by omega),hcl7] at hB7
  have hbl6 : DecimalDigits.carry B 6=1 := by
    change (B 5+DecimalDigits.carry B 5)/10=1
    rw [hb5,hbl5]
  have hbl7 : DecimalDigits.carry B 7=1 := by
    change (B 6+DecimalDigits.carry B 6)/10=1
    rw [hb6,hbl6]
  have hD5 := (positiveBoundaryAccepted% nongrowing_emission) B V 5
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD5
  rw [history.map_BD 5 (by omega),hb5,hbl5] at hD5
  have hD6 := (positiveBoundaryAccepted% nongrowing_emission) B V 6
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD6
  rw [history.map_BD 6 (by omega),hb6,hbl6] at hD6
  have hD7 := (positiveBoundaryAccepted% nongrowing_emission) B V 7
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD7
  rw [history.map_BD 7 (by omega),hbl7] at hD7
  have hR5 := (positiveBoundaryAccepted% nongrowing_emission) D V 5
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR5
  rw [history.map_DR 5 (by omega),hdl5] at hR5
  have hRr5 := (positiveBoundaryAccepted% reverse_frame) R V 5 history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr5
  have hS5 := (positiveBoundaryAccepted% growing_emission) R V 5
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS5
  rw [history.map_RS 5 (by omega),hrl5,hr4] at hS5
  have hb6bit := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-6) (Nat.sub_le V 6)
  have hd6bit := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1
    (V-6) (Nat.sub_le V 6)
  have hr6bit := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1
    (V-6) (Nat.sub_le V 6)
  have hDback := (highSeventhEightPending% fifth_output_reverse_one)
    (DecimalDigits.carry B (V-6)) (D 5) (DecimalDigits.carry D (V-6))
    (by omega) (by omega) hD5
  obtain ⟨_hCback,_hRback,hcases⟩ := earlier_fifth_successor_cases
    1 (DecimalDigits.carry B (V-6)) (DecimalDigits.carry D (V-6))
    (DecimalDigits.carry R (V-6)) (B 5) (D 5) (R 5)
    (DecimalDigits.carry R (V-5)) (S 5)
    (by decide) (by omega) (by omega) (by omega) hB5
    (by simpa only [hb5] using hD5)
    hDback hR5 hRr5 hS5 (Or.inr hs5)
  have hselected : DecimalDigits.carry B (V-6)=1 ∧ R 5=4 := by
    rcases hcases with hcase | hcase
    · have hseven := hcase.2.2.2
      omega
    · exact ⟨hcase.1,hcase.2.2.1⟩
  have hd5 : D 5=12 := by
    simpa only [hselected.1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD5
  have hBr6 := (positiveBoundaryAccepted% reverse_frame) B V 6 history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr6
  rw [hb6,hselected.1] at hBr6
  have hb7bit := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-7) (Nat.sub_le V 7)
  have hBback7 : DecimalDigits.carry B (V-7)=1 := by
    unfold SevenColumn.carry at hBr6
    omega
  have hd6 : D 6=0 := by
    simpa only [hBback7,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD6
  have hdl6 : DecimalDigits.carry D 6=1 := by
    change (D 5+DecimalDigits.carry D 5)/10=1
    rw [hd5,hdl5]
  have hBr7 := (positiveBoundaryAccepted% reverse_frame) B V 7 history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr7
  rw [hBback7] at hBr7
  have hDr7 := (positiveBoundaryAccepted% reverse_frame) D V 7 history.admissible_D (by omega)
  simp only [Nat.reduceAdd] at hDr7
  have hR6 := (positiveBoundaryAccepted% nongrowing_emission) D V 6
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR6
  rw [history.map_DR 6 (by omega),hd6,hdl6] at hR6
  have hRr6 := (positiveBoundaryAccepted% reverse_frame) R V 6 history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr6
  have hrl6 : DecimalDigits.carry R 6=0 := by
    change (R 5+DecimalDigits.carry R 5)/10=0
    rw [hselected.2,hrl5]
  have hS6 := (positiveBoundaryAccepted% growing_emission) R V 6
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS6
  rw [history.map_RS 6 (by omega),hrl6,hselected.2] at hS6
  have result := high_seventh_eight_scalar (C 7) (B 7) (D 7) (R 6) (S 6)
    (DecimalDigits.carry C (V-8)) (DecimalDigits.carry B (V-8))
    (DecimalDigits.carry D (V-8)) (DecimalDigits.carry D (V-7))
    (DecimalDigits.carry R (V-6)) (DecimalDigits.carry R (V-7))
    hc7
    (DecimalDigits.carry_bounded C V history.admissible_C.2.2.1 _ (Nat.sub_le V 8))
    (DecimalDigits.carry_bounded B V history.admissible_B.2.2.1 _ (Nat.sub_le V 8))
    (DecimalDigits.carry_bounded D V history.admissible_D.2.2.1 _ (Nat.sub_le V 8))
    (DecimalDigits.carry_bounded R V history.admissible_R.2.2.1 _ (Nat.sub_le V 7))
    hB7 hBr7 hD7 hDr7 hR6 hRr6 hS6
  exact ⟨hselected.2,result.2.1,result.2.2.2⟩

theorem actual_high_seventh_terminal_eight
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9)
    (hc7 : columnSum c V 7=14 ∨ columnSum c V 7=15)
    (hs5 : columnSum s W 5=8) :
    columnSum s W 6=5 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (t+6)) r V ∧
      wordPrefix (columnSum r V) 7=[9,14,18,16,4,4,1] := by
  obtain ⟨_hKV,_hSactual,terminal,b,d,r,_hCactual,_hBactual,_hDactual,
    hRactual,hcolumns,history⟩ :=
      original_fifth_same_c_successor_frame
        t L N M V K W v e a p c s actual original hv
  have hV := history.width
  have hterminal6 : columnSum terminal V 6=9 := by
    rw [hcolumns 6 (by omega)]
    exact hc6
  have hterminal7 : columnSum terminal V 7=14 ∨ columnSum terminal V 7=15 := by
    rw [hcolumns 7 (by omega)]
    exact hc7
  obtain ⟨hR5,hR6,hS6⟩ := original_high_seventh_terminal_eight V W
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W) history hterminal6 hterminal7 hs5
  refine ⟨hS6,r,hRactual,?_⟩
  have hr0 : columnSum r V 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) history.prefix_R
  have hr1 : columnSum r V 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) history.prefix_R
  have hr2 : columnSum r V 2=18 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) history.prefix_R
  have hr3 : columnSum r V 3=16 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) history.prefix_R
  have hr4 : columnSum r V 4=4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) history.prefix_R
  change [columnSum r V 0,columnSum r V 1,columnSum r V 2,
    columnSum r V 3,columnSum r V 4,columnSum r V 5,columnSum r V 6]=_
  rw [hr0,hr1,hr2,hr3,hr4,hR5,hR6]

theorem actual_ten_terminal_eight_next
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 8=11 ∧ DecimalDigits.carry (columnSum i L) (L-9)=1 ∧
    columnSum h L 8=4 ∧ DecimalDigits.carry (columnSum h L) (L-9)=1 ∧
    columnSum g L 8=9 ∧ DecimalDigits.carry (columnSum g L) (L-9)=1 ∧
    columnSum s W0 6=5 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (t+6)) r V ∧
      wordPrefix (columnSum r V) 7=[9,14,18,16,4,4,1] := by
  have saved := history
  have actual := history.1.1
  have original := history.1.2.1
  obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    _r,_R,_x,_y,_z,_v0,_w,_n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have hc6 : columnSum c V 6=9 := by
    simpa only [ports.original_three,Nat.reduceAdd] using ports.previous_remaining.c_six
  have hgBound := DecimalDigits.carry_bounded (columnSum g L) L
    base.admissible_G.2.2.1 (L-8) (Nat.sub_le L 8)
  have hfBound := DecimalDigits.carry_bounded (columnSum f L) L
    base.admissible_F.2.2.1 (L-8) (Nat.sub_le L 8)
  have htail := (ports.ten_tail hi7).2.2.2.2.2.2
  have hgOne : DecimalDigits.carry (columnSum g L) (L-8)=1 := by
    by_cases hz : DecimalDigits.carry (columnSum g L) (L-8)=0
    · have hc7low : columnSum c V 7=12 ∨ columnSum c V 7=13 := by
        rw [hz] at htail
        omega
      have hs7 := (actual_original_low_seventh_terminal t L N M V K0 W0 v
        e a p c s actual original ports.previous_remaining.previous.sixth.original_v_zero
        hc6 hc7low).1
      omega
    · omega
  have hc7high : columnSum c V 7=14 ∨ columnSum c V 7=15 := by
    rw [hgOne] at htail
    omega
  have sharp := (ninth.ten_nongrowing hi7).2.2.2 hgOne
  have resultNext := actual_high_seventh_terminal_eight t L N M V K0 W0 v
    e a p c s actual original ports.previous_remaining.previous.sixth.original_v_zero
    hc6 hc7high hs5
  exact ⟨saved,sharp.1,sharp.2.1,sharp.2.2.1,sharp.2.2.2.1,
    sharp.2.2.2.2.1,sharp.2.2.2.2.2,resultNext.1,resultNext.2⟩

#print axioms high_seventh_eight_scalar
#print axioms original_high_seventh_terminal_eight
#print axioms actual_high_seventh_terminal_eight
#print axioms actual_ten_terminal_eight_next

end Actual196C2BOneHighSeventhTerminalEight
