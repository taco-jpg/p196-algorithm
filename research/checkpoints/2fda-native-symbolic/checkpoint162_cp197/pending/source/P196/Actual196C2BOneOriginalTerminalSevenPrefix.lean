import Lean
import P196.Actual196C2BOneOriginalTerminalNextColumn

/-!
Combine the existing original terminal pair cases with its fixed five-prefix.
All canonical words, widths and times are preserved. No independent novelty
is credited to fixed-prefix normalization. No inverse enumeration is used.
-/
namespace Actual196C2BOneOriginalTerminalSevenPrefix

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneOriginalTerminalNextColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem original_terminal_five_prefix
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S) :
    wordPrefix S 5=[10,4,14,16,11] := by
  have hV := history.width
  have hVW := history.width_RS
  have hr0 : R 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) history.prefix_R
  have hr1 : R 1=14 := congrArg (fun xs : List Nat => xs.getD 1 0) history.prefix_R
  have hr2 : R 2=18 := congrArg (fun xs : List Nat => xs.getD 2 0) history.prefix_R
  have hr3 : R 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) history.prefix_R
  have hr4 : R 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) history.prefix_R
  have hl1 : DecimalDigits.carry R 1=0 := by
    change (R 0+0)/10=0
    rw [hr0]
  have hl2 : DecimalDigits.carry R 2=1 := by
    change (R 1+DecimalDigits.carry R 1)/10=1
    rw [hr1,hl1]
  have hl3 : DecimalDigits.carry R 3=1 := by
    change (R 2+DecimalDigits.carry R 2)/10=1
    rw [hr2,hl2]
  have hl4 : DecimalDigits.carry R 4=1 := by
    change (R 3+DecimalDigits.carry R 3)/10=1
    rw [hr3,hl3]
  have hbit (j : Nat) : DecimalDigits.carry R (V-j)≤1 :=
    DecimalDigits.carry_bounded R V history.admissible_R.2.2.1 _ (Nat.sub_le V j)
  have hb1 : DecimalDigits.carry R (V-1)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) R V 1 history.admissible_R (by omega)
    have hb := hbit 2
    simp only [Nat.reduceAdd] at h
    rw [hr1] at h
    unfold SevenColumn.carry at h
    omega
  have hb2 : DecimalDigits.carry R (V-2)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) R V 2 history.admissible_R (by omega)
    have hb := hbit 3
    simp only [Nat.reduceAdd] at h
    rw [hr2] at h
    unfold SevenColumn.carry at h
    omega
  have hb3 : DecimalDigits.carry R (V-3)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) R V 3 history.admissible_R (by omega)
    have hb := hbit 4
    simp only [Nat.reduceAdd] at h
    rw [hr3] at h
    unfold SevenColumn.carry at h
    omega
  have hb4 : DecimalDigits.carry R (V-4)=0 := by
    have h := (positiveBoundaryAccepted% reverse_frame) R V 4 history.admissible_R (by omega)
    have hb := hbit 5
    simp only [Nat.reduceAdd] at h
    rw [hr4] at h
    unfold SevenColumn.carry at h
    omega
  have hs0 : S 0=10 := by
    have h := next_column_overflow_outer R V (by omega) history.mode_R
    rw [history.map_RS 0 (by omega),hl1,hr0] at h
    omega
  have hs1 : S 1=4 := by
    have h := (positiveBoundaryAccepted% growing_emission) R V 1
      history.admissible_R (by omega) (by decide) history.mode_R
    simp only [Nat.reduceSub] at h
    rw [history.map_RS 1 (by omega),hr1,hr0,hl1,hb1] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hs2 : S 2=14 := by
    have h := (positiveBoundaryAccepted% growing_emission) R V 2
      history.admissible_R (by omega) (by decide) history.mode_R
    simp only [Nat.reduceSub] at h
    rw [history.map_RS 2 (by omega),hr2,hr1,hl2,hb2] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hs3 : S 3=16 := by
    have h := (positiveBoundaryAccepted% growing_emission) R V 3
      history.admissible_R (by omega) (by decide) history.mode_R
    simp only [Nat.reduceSub] at h
    rw [history.map_RS 3 (by omega),hr3,hr2,hl3,hb3] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hs4 : S 4=11 := by
    have h := (positiveBoundaryAccepted% growing_emission) R V 4
      history.admissible_R (by omega) (by decide) history.mode_R
    simp only [Nat.reduceSub] at h
    rw [history.map_RS 4 (by omega),hr4,hr3,hl4,hb4] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  change [S 0,S 1,S 2,S 3,S 4]=[10,4,14,16,11]
  rw [hs0,hs1,hs2,hs3,hs4]

theorem original_nine_terminal_seven_prefix
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hc6 : C 6=9) :
    wordPrefix S 7=[10,4,14,16,11,7,3] ∨
    wordPrefix S 7=[10,4,14,16,11,8,5] ∨
    wordPrefix S 7=[10,4,14,16,11,8,6] := by
  have hp := original_terminal_five_prefix V W C B D R S history
  have hp7 : wordPrefix S 7=wordPrefix S 5++[S 5,S 6] := rfl
  rcases original_nine_terminal_next_cases V W C B D R S history hc6 with
    ⟨hs5,_hr5,_hr6,hs6⟩ | ⟨hs5,_hr5,hcases⟩
  · apply Or.inl
    rw [hp7,hp,hs5,hs6]
    rfl
  · rcases hcases with ⟨_hr6,hs6⟩ | ⟨_hr6,hs6⟩
    · apply Or.inr
      apply Or.inl
      rw [hp7,hp,hs5,hs6]
      rfl
    · apply Or.inr
      apply Or.inr
      rw [hp7,hp,hs5,hs6]
      rfl

theorem actual_nine_terminal_seven_prefix
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9) :
    Canonical (orbit 196 (t+7)) s W ∧
    (wordPrefix (columnSum s W) 7=[10,4,14,16,11,7,3] ∨
     wordPrefix (columnSum s W) 7=[10,4,14,16,11,8,5] ∨
     wordPrefix (columnSum s W) 7=[10,4,14,16,11,8,6]) := by
  obtain ⟨_hKV,hSactual,terminal,b,d,r,_hCactual,_hBactual,_hDactual,
    _hRactual,hcolumns,history⟩ :=
      original_fifth_same_c_successor_frame
        t L N M V K W v e a p c s actual original hv
  have hV := history.width
  have hterminal6 : columnSum terminal V 6=9 := by
    rw [hcolumns 6 (by omega)]
    exact hc6
  exact ⟨hSactual,original_nine_terminal_seven_prefix V W
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W) history hterminal6⟩

#print axioms original_nine_terminal_seven_prefix
#print axioms actual_nine_terminal_seven_prefix

end Actual196C2BOneOriginalTerminalSevenPrefix
