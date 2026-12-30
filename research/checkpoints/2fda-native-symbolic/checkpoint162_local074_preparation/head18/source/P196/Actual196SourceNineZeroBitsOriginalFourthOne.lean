import P196.Actual196SourceNineZeroBitsFourthOne
import P196.Actual196SourceNineZeroBitsOriginalHistory

/-!
The original fixed-S history and both original incoming alternatives remain.
Only the attached source-nine nongrowing p=q=0 branch receives the proved
fourth-bit restriction on the same two growing predecessors. The retained
time and width equations supply every local width guard.
No standalone prefix cycle or new entrance assumption is used.
-/
namespace Actual196SourceNineZeroBitsOriginalFourthOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196TwoFourteenOuterOneZero
open Actual196FiveFamilySourceNineNongrowing
open Actual196SourceNineZeroBitsGrowingAncestry
open Actual196SourceNineZeroBitsOriginalHistory
open Actual196SourceNineZeroBitsFourthOne

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SourceNineZeroBitsOriginalFourthOneContinuation
    (t L a b : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsOriginalContinuation t L a b d ∧
  (a = 0 → b = 0 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [4,9,15,0,12] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [2,4,17,9,15] ∧
      ∃ v J, Canonical (orbit 196 (t-2)) v J ∧ J = K ∧
        nextWidth (columnSum v J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum v J) J i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum v J) J = 0 ∧
        NoOverflow [2,4,17,9,15] (wordPrefix (columnSum v J) 5) 0 0 ∧
        wordPrefix (columnSum v J) 5 = [1,2,8,14,17] ∧
        ∃ w M, Canonical (orbit 196 (t-3)) w M ∧ M+1 = J ∧
          nextWidth (columnSum w M) M = J ∧
          (∀ i, i < J → nextColumns (columnSum w M) M i = columnSum v J i) ∧
          DecimalDigits.carry (columnSum w M) M = 1 ∧
          wordPrefix (columnSum w M) 5 = [10,1,7,7,9] ∧
          OverflowTail [2,8,14,17] (segment (columnSum w M) 1 4) 10 1 1 ∧
          14 ≤ columnSum w M 5 ∧ columnSum w M 5 ≤ 16 ∧
          SourceNineZeroBitsFourthOneAncestry (t-3) M (columnSum w M 5) w)

theorem refine_source_nine_zero_bits_original_fourth_one
    (t L a b : Nat) (d : Nat → Nat) (hL : 9 ≤ L)
    (history : SourceNineZeroBitsOriginalContinuation t L a b d) :
    SourceNineZeroBitsOriginalFourthOneContinuation t L a b d := by
  refine ⟨history,?_⟩
  intro haZero
  obtain ⟨hbZero,e,K,he,hKL,hw,hmap,ho,hno,hprefix,
    v,J,hv,hJK,hwV,hmapV,hoV,hnoV,hprefixV,
    w,M,hwEarlier,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hgrowing⟩ :=
      history.2 haZero
  have hM8 : 8 ≤ M := by omega
  have hnew := refine_source_nine_zero_bits_fourth_one
    (t-3) M (columnSum w M 5) w hM8 hgrowing
  exact ⟨hbZero,e,K,he,hKL,hw,hmap,ho,hno,hprefix,
    v,J,hv,hJK,hwV,hmapV,hoV,hnoV,hprefixV,
    w,M,hwEarlier,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hnew⟩

theorem five_family_fixed_s_q_source_nine_zero_bits_fourth_one_history
    (t L : Nat) (d R T U V W Q : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z) :
    FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z ∧
    ∃ e I, Canonical (orbit 196 (t-7)) e I ∧ I = H ∧
      nextWidth (columnSum e I) I = H ∧
      (∀ i, i < H → nextColumns (columnSum e I) I i = columnSum Q H i) ∧
      DecimalDigits.carry (columnSum e I) I = 0 ∧
      NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e I) 5) 0 0 ∧
      ((wordPrefix (columnSum e I) 5 = [4,9,15,5*a,12+4*b-10*a] ∧
          SourceNineZeroBitsOriginalFourthOneContinuation (t-7) I a b e) ∨
        wordPrefix (columnSum e I) 5 = [4,14,14,10+5*a,11+5*b-10*a]) := by
  obtain ⟨_hOld,e,I,he,hIH,hw,hmap,ho,hno,hcases⟩ :=
    five_family_fixed_s_q_source_nine_zero_bits_growing_history
      t L d R T U V W Q K H a b z h
  refine ⟨h,e,I,he,hIH,hw,hmap,ho,hno,?_⟩
  rcases hcases with ⟨hpNine,hincoming⟩ | hpFourteen
  · have hIWidth : 9 ≤ I := by
      have hH := h.qWidthLower
      omega
    exact Or.inl ⟨hpNine,refine_source_nine_zero_bits_original_fourth_one
      (t-7) I a b e hIWidth hincoming⟩
  · exact Or.inr hpFourteen

#print axioms refine_source_nine_zero_bits_original_fourth_one
#print axioms five_family_fixed_s_q_source_nine_zero_bits_fourth_one_history

end Actual196SourceNineZeroBitsOriginalFourthOne
