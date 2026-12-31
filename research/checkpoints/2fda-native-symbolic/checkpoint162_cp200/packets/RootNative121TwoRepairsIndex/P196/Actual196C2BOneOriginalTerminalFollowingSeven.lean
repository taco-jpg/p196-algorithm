import Lean
import P196.Actual196C2BOneOriginalTerminalForwardSeven

/-!
Propagate the three original seven-column terminal families through the
same nongrowing actual step. The seventh output keeps its exact incoming
reverse carry. All three source cases and complete actual maps remain.
The older fixed five-column conclusion has no independent novelty credit.
-/
namespace Actual196C2BOneOriginalTerminalFollowingSeven

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneOriginalTerminalForwardSeven

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem terminal_seven_nongrowing_columns
    (K : Nat) (z : Nat → Nat) (a b : Nat)
    (hK : 7≤K) (hz : Admissible K z)
    (ha : a≤1) (hb : b≤a)
    (hp : wordPrefix z 7=[1,5,9,12,9,9+a,10+3*a+b]) :
    DecimalDigits.carry z K=0 ∧
    DecimalDigits.carry z (K-7)≤1 ∧
    wordPrefix (nextColumns z K) 7=
      [2,11,9,5,0,2*a,1+6*a+2*b+DecimalDigits.carry z (K-7)] := by
  have hz0 : z 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hz1 : z 1=5 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hz2 : z 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hz3 : z 3=12 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hz4 : z 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hz5 : z 5=9+a := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hz6 : z 6=10+3*a+b := congrArg (fun xs : List Nat => xs.getD 6 0) hp
  have hbit (j : Nat) : DecimalDigits.carry z (K-j)≤1 :=
    DecimalDigits.carry_bounded z K hz.2.2.1 _ (Nat.sub_le K j)
  have hn : DecimalDigits.carry z K=0 := by
    have h := (positiveBoundaryAccepted% reverse_frame) z K 0 hz (by omega)
    have hnext := hbit 1
    simp only [Nat.reduceAdd,Nat.sub_zero] at h
    rw [hz0] at h
    unfold SevenColumn.carry at h
    omega
  have hl1 : DecimalDigits.carry z 1=0 := by
    change (z 0+0)/10=0
    rw [hz0]
  have hl2 : DecimalDigits.carry z 2=0 := by
    change (z 1+DecimalDigits.carry z 1)/10=0
    rw [hz1,hl1]
  have hl3 : DecimalDigits.carry z 3=0 := by
    change (z 2+DecimalDigits.carry z 2)/10=0
    rw [hz2,hl2]
  have hl4 : DecimalDigits.carry z 4=1 := by
    change (z 3+DecimalDigits.carry z 3)/10=1
    rw [hz3,hl3]
  have hl5 : DecimalDigits.carry z 5=1 := by
    change (z 4+DecimalDigits.carry z 4)/10=1
    rw [hz4,hl4]
  have hl6 : DecimalDigits.carry z 6=1 := by
    change (z 5+DecimalDigits.carry z 5)/10=1
    rw [hz5,hl5]
    omega
  have hr6 : DecimalDigits.carry z (K-6)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) z K 6 hz (by omega)
    have hnext := hbit 7
    simp only [Nat.reduceAdd] at h
    rw [hz6] at h
    unfold SevenColumn.carry at h
    omega
  have hr5 : DecimalDigits.carry z (K-5)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) z K 5 hz (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hz5,hr6] at h
    unfold SevenColumn.carry at h
    omega
  have hr4 : DecimalDigits.carry z (K-4)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) z K 4 hz (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hz4,hr5] at h
    unfold SevenColumn.carry at h
    omega
  have hr3 : DecimalDigits.carry z (K-3)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) z K 3 hz (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hz3,hr4] at h
    unfold SevenColumn.carry at h
    omega
  have hr2 : DecimalDigits.carry z (K-2)=1 := by
    have h := (positiveBoundaryAccepted% reverse_frame) z K 2 hz (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hz2,hr3] at h
    unfold SevenColumn.carry at h
    omega
  have hr1 : DecimalDigits.carry z (K-1)=0 := by
    have h := (positiveBoundaryAccepted% reverse_frame) z K 1 hz (by omega)
    simp only [Nat.reduceAdd] at h
    rw [hz1,hr2] at h
    unfold SevenColumn.carry at h
    omega
  have hy0 : nextColumns z K 0=2 := by
    have h := (positiveBoundaryAccepted% nongrowing_emission) z K 0
      hz (by omega) hn
    simp only [Nat.reduceAdd] at h
    rw [hz0,hr1] at h
    simpa only [DecimalDigits.carry,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hy1 : nextColumns z K 1=11 := by
    have h := (positiveBoundaryAccepted% nongrowing_emission) z K 1
      hz (by omega) hn
    simp only [Nat.reduceAdd] at h
    rw [hz1,hl1,hr2] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hy2 : nextColumns z K 2=9 := by
    have h := (positiveBoundaryAccepted% nongrowing_emission) z K 2
      hz (by omega) hn
    simp only [Nat.reduceAdd] at h
    rw [hz2,hl2,hr3] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hy3 : nextColumns z K 3=5 := by
    have h := (positiveBoundaryAccepted% nongrowing_emission) z K 3
      hz (by omega) hn
    simp only [Nat.reduceAdd] at h
    rw [hz3,hl3,hr4] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hy4 : nextColumns z K 4=0 := by
    have h := (positiveBoundaryAccepted% nongrowing_emission) z K 4
      hz (by omega) hn
    simp only [Nat.reduceAdd] at h
    rw [hz4,hl4,hr5] at h
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using h
  have hy5 : nextColumns z K 5=2*a := by
    have h := (positiveBoundaryAccepted% nongrowing_emission) z K 5
      hz (by omega) hn
    simp only [Nat.reduceAdd] at h
    rw [hz5,hl5,hr6] at h
    have hnext := hbit 7
    unfold SevenColumn.lowDigit at h
    omega
  have hy6 : nextColumns z K 6=1+6*a+2*b+DecimalDigits.carry z (K-7) := by
    have h := (positiveBoundaryAccepted% nongrowing_emission) z K 6
      hz (by omega) hn
    simp only [Nat.reduceAdd] at h
    rw [hz6,hl6] at h
    have hnext := hbit 7
    unfold SevenColumn.lowDigit at h
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
    <;> rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> rcases (show DecimalDigits.carry z (K-7)=0 ∨
        DecimalDigits.carry z (K-7)=1 by omega) with hr | hr
    <;> simpa only [hr,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] using h
  refine ⟨hn,hbit 7,?_⟩
  change [nextColumns z K 0,nextColumns z K 1,nextColumns z K 2,
    nextColumns z K 3,nextColumns z K 4,nextColumns z K 5,nextColumns z K 6]=
      [2,11,9,5,0,2*a,1+6*a+2*b+DecimalDigits.carry z (K-7)]
  rw [hy0,hy1,hy2,hy3,hy4,hy5,hy6]

theorem actual_terminal_seven_nongrowing_columns
    (t K : Nat) (z : Nat → Nat)
    (hK : 7≤K) (hz : Canonical (orbit 196 t) z K)
    (hp : wordPrefix (columnSum z K) 7=[1,5,9,12,9,9,10] ∨
      wordPrefix (columnSum z K) 7=[1,5,9,12,9,10,13] ∨
      wordPrefix (columnSum z K) 7=[1,5,9,12,9,10,14]) :
    ∃ (y : Nat → Nat) (r : Nat),
      Canonical (orbit 196 (t+1)) y K ∧
      (∀ i, i<K → nextColumns (columnSum z K) K i=columnSum y K i) ∧
      r≤1 ∧ r=DecimalDigits.carry (columnSum z K) (K-7) ∧
      ((wordPrefix (columnSum z K) 7=[1,5,9,12,9,9,10] ∧
        wordPrefix (columnSum y K) 7=[2,11,9,5,0,0,1+r]) ∨
       (wordPrefix (columnSum z K) 7=[1,5,9,12,9,10,13] ∧
        wordPrefix (columnSum y K) 7=[2,11,9,5,0,2,7+r]) ∨
       (wordPrefix (columnSum z K) 7=[1,5,9,12,9,10,14] ∧
        wordPrefix (columnSum y K) 7=[2,11,9,5,0,2,9+r])) := by
  let q := columnSum z K
  have hq : Admissible K q := canonical_admissible _ _ _ hz
  have hn : DecimalDigits.carry q K=0 := by
    rcases hp with h | h | h
    · exact (terminal_seven_nongrowing_columns K q 0 0 hK hq
        (by decide) (by decide) h).1
    · exact (terminal_seven_nongrowing_columns K q 1 0 hK hq
        (by decide) (by decide) h).1
    · exact (terminal_seven_nongrowing_columns K q 1 1 hK hq
        (by decide) (by decide) h).1
  let y := DecimalDigits.output q
  let r := DecimalDigits.carry q (K-7)
  have hy := canonical_next_no_overflow (orbit 196 t) z K hz hn
  change Canonical (orbit 196 (t+1)) y K at hy
  have hmap : nextColumns q K=columnSum y K := by
    funext i
    simp [nextColumns,hn,y]
  have hr : r≤1 :=
    DecimalDigits.carry_bounded q K hq.2.2.1 _ (Nat.sub_le K 7)
  refine ⟨y,r,hy,?_,hr,rfl,?_⟩
  · intro i _hi
    exact congrFun hmap i
  · rcases hp with h | h | h
    · have hnext := (terminal_seven_nongrowing_columns K q 0 0 hK hq
        (by decide) (by decide) h).2.2
      rw [hmap] at hnext
      exact Or.inl ⟨h,by simpa only [Nat.reduceMul,Nat.reduceAdd,r] using hnext⟩
    · have hnext := (terminal_seven_nongrowing_columns K q 1 0 hK hq
        (by decide) (by decide) h).2.2
      rw [hmap] at hnext
      exact Or.inr (Or.inl ⟨h,by simpa only [Nat.reduceMul,Nat.reduceAdd,r] using hnext⟩)
    · have hnext := (terminal_seven_nongrowing_columns K q 1 1 hK hq
        (by decide) (by decide) h).2.2
      rw [hmap] at hnext
      exact Or.inr (Or.inr ⟨h,by simpa only [Nat.reduceMul,Nat.reduceAdd,r] using hnext⟩)

theorem actual_original_nine_terminal_following_seven
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9) :
    ∃ (z y : Nat → Nat) (r : Nat),
      Canonical (orbit 196 (t+8)) z (W+1) ∧
      Canonical (orbit 196 (t+9)) y (W+1) ∧
      (∀ i, i<W+1 → nextColumns (columnSum s W) W i=columnSum z (W+1) i) ∧
      (∀ i, i<W+1 → nextColumns (columnSum z (W+1)) (W+1) i=columnSum y (W+1) i) ∧
      r≤1 ∧ r=DecimalDigits.carry (columnSum z (W+1)) ((W+1)-7) ∧
      ((wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,9,10] ∧
        wordPrefix (columnSum y (W+1)) 7=[2,11,9,5,0,0,1+r]) ∨
       (wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,10,13] ∧
        wordPrefix (columnSum y (W+1)) 7=[2,11,9,5,0,2,7+r]) ∨
       (wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,10,14] ∧
        wordPrefix (columnSum y (W+1)) 7=[2,11,9,5,0,2,9+r])) := by
  obtain ⟨z,hz,hsz,hzp⟩ := actual_original_nine_terminal_forward_seven
    t L N M V K W v e a p c s actual original hv hc6
  have hW : 7≤W+1 := by
    rcases original.earlier with
      ⟨_q,_u,_hq,hK,_hu,_hp,hKW,_hn,_hm,_hg⟩
    omega
  obtain ⟨y,r,hy,hzy,hr,hrz,hp⟩ :=
    actual_terminal_seven_nongrowing_columns (t+8) (W+1) z hW hz hzp
  exact ⟨z,y,r,hz,by simpa only [show (t+8)+1=t+9 by omega] using hy,
    hsz,hzy,hr,hrz,hp⟩

#print axioms terminal_seven_nongrowing_columns
#print axioms actual_terminal_seven_nongrowing_columns
#print axioms actual_original_nine_terminal_following_seven

end Actual196C2BOneOriginalTerminalFollowingSeven
