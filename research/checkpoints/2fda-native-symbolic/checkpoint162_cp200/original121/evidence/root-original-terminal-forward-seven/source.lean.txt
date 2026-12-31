import Lean
import P196.Actual196C2BOneOriginalTerminalSevenPrefix

/-!
Propagate the three complete original S prefixes through the SAME actual
next step. The new seventh output is a+b, correlated with its sixth a+2.
No inverse census or independent reproof of old whole-map frameworks.
-/
namespace Actual196C2BOneOriginalTerminalForwardSeven

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneOriginalTerminalSevenPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem terminal_seven_forward_columns
    (K : Nat) (w : Nat → Nat) (a b : Nat)
    (hK : 7≤K) (hw : Admissible K w)
    (ha : a=7 ∨ a=8) (hb : b≤6)
    (hp : wordPrefix w 7=[10,4,14,16,11,a,b]) :
    DecimalDigits.carry w K=1 ∧
    wordPrefix (nextColumns w K) 7=[1,5,9,12,9,a+2,a+b] := by
  have hw0 : w 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hw1 : w 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hw2 : w 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hw3 : w 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hw4 : w 4=11 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hw5 : w 5=a := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hw6 : w 6=b := congrArg (fun xs : List Nat => xs.getD 6 0) hp
  have hg : DecimalDigits.carry w K=1 :=
    OverflowNormalizationNine.outer_large_overflow w K hw (by omega)
  have hl1 : DecimalDigits.carry w 1=1 := by
    change (w 0+0)/10=1
    rw [hw0]
  have hl2 : DecimalDigits.carry w 2=0 := by
    change (w 1+DecimalDigits.carry w 1)/10=0
    rw [hw1,hl1]
  have hl3 : DecimalDigits.carry w 3=1 := by
    change (w 2+DecimalDigits.carry w 2)/10=1
    rw [hw2,hl2]
  have hl4 : DecimalDigits.carry w 4=1 := by
    change (w 3+DecimalDigits.carry w 3)/10=1
    rw [hw3,hl3]
  have hl5 : DecimalDigits.carry w 5=1 := by
    change (w 4+DecimalDigits.carry w 4)/10=1
    rw [hw4,hl4]
  have hl6 : DecimalDigits.carry w 6=0 := by
    change (w 5+DecimalDigits.carry w 5)/10=0
    rw [hw5,hl5]
    omega
  have hbit (j : Nat) : DecimalDigits.carry w (K-j)≤1 :=
    DecimalDigits.carry_bounded w K hw.2.2.1 _ (Nat.sub_le K j)
  have hr1 : DecimalDigits.carry w (K-1)=0 := by
    have h := (positiveBoundaryAccepted% reverse_frame) w K 1 hw (by omega)
    have hnext := hbit 2
    simp only [Nat.reduceAdd] at h
    rw [hw1] at h
    unfold SevenColumn.carry at h
    omega
  have hr2 : DecimalDigits.carry w (K-2)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) w K 2 hw (by omega)
    have hnext := hbit 3
    simp only [Nat.reduceAdd] at h
    rw [hw2] at h
    unfold SevenColumn.carry at h
    omega
  have hr3 : DecimalDigits.carry w (K-3)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) w K 3 hw (by omega)
    have hnext := hbit 4
    simp only [Nat.reduceAdd] at h
    rw [hw3] at h
    unfold SevenColumn.carry at h
    omega
  have hr4 : DecimalDigits.carry w (K-4)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) w K 4 hw (by omega)
    have hnext := hbit 5
    simp only [Nat.reduceAdd] at h
    rw [hw4] at h
    unfold SevenColumn.carry at h
    omega
  have hr5 : DecimalDigits.carry w (K-5)=0 := by
    have h := (positiveBoundaryAccepted% reverse_frame) w K 5 hw (by omega)
    have hnext := hbit 6
    simp only [Nat.reduceAdd] at h
    rw [hw5] at h
    unfold SevenColumn.carry at h
    omega
  have hr6 : DecimalDigits.carry w (K-6)=0 := by
    have h := (positiveBoundaryAccepted% reverse_frame) w K 6 hw (by omega)
    have hnext := hbit 7
    simp only [Nat.reduceAdd] at h
    rw [hw6] at h
    unfold SevenColumn.carry at h
    omega
  have hz0 : nextColumns w K 0=1 := by
    have h := next_column_overflow_outer w K (by omega) hg
    rw [hw0,hl1] at h
    omega
  have hz1 : nextColumns w K 1=5 := by
    have h := (positiveBoundaryAccepted% growing_emission) w K 1
      hw (by omega) (by decide) hg
    simp only [Nat.reduceSub] at h
    rw [hw1,hw0,hl1,hr1] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hz2 : nextColumns w K 2=9 := by
    have h := (positiveBoundaryAccepted% growing_emission) w K 2
      hw (by omega) (by decide) hg
    simp only [Nat.reduceSub] at h
    rw [hw2,hw1,hl2,hr2] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hz3 : nextColumns w K 3=12 := by
    have h := (positiveBoundaryAccepted% growing_emission) w K 3
      hw (by omega) (by decide) hg
    simp only [Nat.reduceSub] at h
    rw [hw3,hw2,hl3,hr3] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hz4 : nextColumns w K 4=9 := by
    have h := (positiveBoundaryAccepted% growing_emission) w K 4
      hw (by omega) (by decide) hg
    simp only [Nat.reduceSub] at h
    rw [hw4,hw3,hl4,hr4] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hz5 : nextColumns w K 5=a+2 := by
    have h := (positiveBoundaryAccepted% growing_emission) w K 5
      hw (by omega) (by decide) hg
    simp only [Nat.reduceSub] at h
    rw [hw5,hw4,hl5,hr5] at h
    unfold SevenColumn.lowDigit at h
    omega
  have hz6 : nextColumns w K 6=a+b := by
    have h := (positiveBoundaryAccepted% growing_emission) w K 6
      hw (by omega) (by decide) hg
    simp only [Nat.reduceSub] at h
    rw [hw6,hw5,hl6,hr6] at h
    unfold SevenColumn.lowDigit at h
    omega
  refine ⟨hg,?_⟩
  change [nextColumns w K 0,nextColumns w K 1,nextColumns w K 2,
    nextColumns w K 3,nextColumns w K 4,nextColumns w K 5,nextColumns w K 6]=
      [1,5,9,12,9,a+2,a+b]
  rw [hz0,hz1,hz2,hz3,hz4,hz5,hz6]

theorem actual_terminal_seven_forward_columns
    (t K : Nat) (d : Nat → Nat)
    (hK : 7≤K) (hd : Canonical (orbit 196 t) d K)
    (hp : wordPrefix (columnSum d K) 7=[10,4,14,16,11,7,3] ∨
      wordPrefix (columnSum d K) 7=[10,4,14,16,11,8,5] ∨
      wordPrefix (columnSum d K) 7=[10,4,14,16,11,8,6]) :
    ∃ z : Nat → Nat,
      Canonical (orbit 196 (t+1)) z (K+1) ∧
      (∀ i, i<K+1 → nextColumns (columnSum d K) K i=columnSum z (K+1) i) ∧
      (wordPrefix (columnSum z (K+1)) 7=[1,5,9,12,9,9,10] ∨
       wordPrefix (columnSum z (K+1)) 7=[1,5,9,12,9,10,13] ∨
       wordPrefix (columnSum z (K+1)) 7=[1,5,9,12,9,10,14]) := by
  let q := columnSum d K
  have hq : Admissible K q := canonical_admissible _ _ _ hd
  have hhead : q 0=10 := by
    rcases hp with h | h | h <;>
      exact congrArg (fun xs : List Nat => xs.getD 0 0) h
  have hg : DecimalDigits.carry q K=1 := OverflowNormalizationNine.outer_large_overflow q K hq (by omega)
  let z := DecimalDigits.extended q K
  have hz := canonical_next_overflow (orbit 196 t) d K hd hg
  change Canonical (orbit 196 (t+1)) z (K+1) at hz
  have hmap : nextColumns q K=columnSum z (K+1) := by
    funext i
    simp [nextColumns,hg,z]
  refine ⟨z,hz,?_,?_⟩
  · intro i _hi
    exact congrFun hmap i
  · rcases hp with h | h | h
    · have hnext := (terminal_seven_forward_columns K q 7 3 hK hq
        (Or.inl rfl) (by decide) h).2
      rw [hmap] at hnext
      exact Or.inl (by simpa only [Nat.reduceAdd] using hnext)
    · have hnext := (terminal_seven_forward_columns K q 8 5 hK hq
        (Or.inr rfl) (by decide) h).2
      rw [hmap] at hnext
      exact Or.inr (Or.inl (by simpa only [Nat.reduceAdd] using hnext))
    · have hnext := (terminal_seven_forward_columns K q 8 6 hK hq
        (Or.inr rfl) (by decide) h).2
      rw [hmap] at hnext
      exact Or.inr (Or.inr (by simpa only [Nat.reduceAdd] using hnext))

theorem actual_original_nine_terminal_forward_seven
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9) :
    ∃ z : Nat → Nat,
      Canonical (orbit 196 (t+8)) z (W+1) ∧
      (∀ i, i<W+1 → nextColumns (columnSum s W) W i=columnSum z (W+1) i) ∧
      (wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,9,10] ∨
       wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,10,13] ∨
       wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,10,14]) := by
  obtain ⟨hs,hp⟩ := actual_nine_terminal_seven_prefix
    t L N M V K W v e a p c s actual original hv hc6
  have hW : 7≤W := by
    rcases original.earlier with
      ⟨_r,_u,_hr,hK,_hu,_hp,hKW,_hn,_hm,_hg⟩
    omega
  obtain ⟨z,hz,hm,hp⟩ := actual_terminal_seven_forward_columns (t+7) W s hW hs hp
  exact ⟨z,by simpa only [show (t+7)+1=t+8 by omega] using hz,hm,hp⟩

#print axioms terminal_seven_forward_columns
#print axioms actual_terminal_seven_forward_columns
#print axioms actual_original_nine_terminal_forward_seven

end Actual196C2BOneOriginalTerminalForwardSeven
