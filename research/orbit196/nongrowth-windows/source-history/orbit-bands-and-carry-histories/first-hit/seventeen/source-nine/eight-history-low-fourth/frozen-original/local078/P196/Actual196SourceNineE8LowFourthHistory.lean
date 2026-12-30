import P196.Actual196SourceNineE8LowFourthIncoming
import P196.Actual196SourceNineE8LowPairHistory

/-!
Attach the genuine incoming-B low-fourth ancestry to the SAME selected
original E8 low-pair record. Its complete old record is retained first,
and the extra clause concerns only E8/B1=2/B2=3/B3=8 on its chosen B.
The source14 arm, F14/F16, other head pairs and B3=17 are retained.
No new original age, width, fifth or incoming-map assumption is introduced.
-/
namespace Actual196SourceNineE8LowFourthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196TwoFourteenOuterOneZero
open Actual196SourceNineE8LowPairHistory
open Actual196SourceNineE8LowFourthIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SourceNineZeroBitsE8LowFourthAncestry
    (t L F : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsE8LowPairAncestry t L F d ∧
  14 ≤ F ∧ F ≤ 16 ∧
  ∃ A K c r E,
    Canonical (orbit 196 (t-1)) A K ∧ K+1 = L ∧
    nextWidth (columnSum A K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum A K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum A K) K = 1 ∧
    c < 2 ∧ r < 2 ∧ E < 19 ∧ c = 1 ∧ E ≠ 17 ∧
    wordPrefix (columnSum A K) 6 = [9,11,5,2+9*c,7+9*r,E] ∧
    OverflowTail [1,7,7,9,F] (segment (columnSum A K) 1 5) 9 0 1 ∧
    DecimalDigits.carry (columnSum A K) 5 = r ∧
    DecimalDigits.carry (columnSum A K) (K-5) < 2 ∧
    DecimalDigits.carry (columnSum A K) (K-6) < 2 ∧
    SevenColumn.carry E (DecimalDigits.carry (columnSum A K) (K-6)) =
      DecimalDigits.carry (columnSum A K) (K-5) ∧
    F = lowDigit E r +
      lowDigit (7+9*r) (DecimalDigits.carry (columnSum A K) (K-5)) ∧
    ∃ B J,
      Canonical (orbit 196 (t-2)) B J ∧ J+1 = K ∧
      nextWidth (columnSum B J) J = K ∧
      (∀ i, i < K → nextColumns (columnSum B J) J i = columnSum A K i) ∧
      DecimalDigits.carry (columnSum B J) J = 1 ∧
      columnSum B J 0 = 18 ∧
      OverflowTail [11,5,2+9*c,7+9*r,E]
        (segment (columnSum B J) 1 5) 18 1 1 ∧
      (E = 8 → columnSum B J 1 = 2 ∨ columnSum B J 2 = 12) ∧
      (E = 8 → columnSum B J 1 = 2 → columnSum B J 2 = 3 →
        columnSum B J 4 = 8 ∧ columnSum B J 5 = 0) ∧
      (E = 8 → columnSum B J 1 = 2 → columnSum B J 2 = 3 →
        columnSum B J 3 = 8 → E8LowFourthIncomingAncestry (t-2) J B)

private theorem refine_eight_low_fourth_ancestry
    (t L F : Nat) (d : Nat → Nat) (hL : 8≤L)
    (history : SourceNineZeroBitsE8LowPairAncestry t L F d) :
    SourceNineZeroBitsE8LowFourthAncestry t L F d := by
  have historyCopy := history
  rcases historyCopy with
    ⟨_old,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
      hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
      B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow⟩
  have hDeep : E=8 → columnSum B J 1=2 → columnSum B J 2=3 →
      columnSum B J 3=8 → E8LowFourthIncomingAncestry (t-2) J B := by
    intro hE8 hB1 hB2 hB3
    obtain ⟨hB4,hB5⟩ := hLow hE8 hB1 hB2
    have hpB : wordPrefix (columnSum B J) 6=[18,2,3,8,8,0] := by
      change [columnSum B J 0,columnSum B J 1,columnSum B J 2,
        columnSum B J 3,columnSum B J 4,columnSum B J 5]=[18,2,3,8,8,0]
      rw [hBzero,hB1,hB2,hB3,hB4,hB5]
    exact actual_eighteen_two_three_low_incoming (t-2) J B (by omega) hB hpB
  exact ⟨history,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
    hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
    B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow,hDeep⟩

def SourceNineZeroBitsE8LowFourthContinuation
    (t L a b : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsE8LowPairContinuation t L a b d ∧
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
          SourceNineZeroBitsE8LowFourthAncestry (t-3) M (columnSum w M 5) w)

theorem five_family_fixed_s_q_source_nine_eight_low_fourth_history
    (t L : Nat) (d R T U V W Q : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z) :
    FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z ∧
    ∃ e I, Canonical (orbit 196 (t-7)) e I ∧ I=H ∧
      nextWidth (columnSum e I) I=H ∧
      (∀ i, i<H → nextColumns (columnSum e I) I i=columnSum Q H i) ∧
      DecimalDigits.carry (columnSum e I) I=0 ∧
      NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e I) 5) 0 0 ∧
      ((wordPrefix (columnSum e I) 5=[4,9,15,5*a,12+4*b-10*a] ∧
          SourceNineZeroBitsE8LowFourthContinuation (t-7) I a b e) ∨
        wordPrefix (columnSum e I) 5=[4,14,14,10+5*a,11+5*b-10*a]) := by
  obtain ⟨_old,e,I,he,hIH,hw,hmap,ho,hno,hcases⟩ :=
    five_family_fixed_s_q_source_nine_eight_low_pair_history
      t L d R T U V W Q K H a b z h
  refine ⟨h,e,I,he,hIH,hw,hmap,ho,hno,?_⟩
  rcases hcases with ⟨hpNine,hincoming⟩ | hpFourteen
  · subst I
    refine Or.inl ⟨hpNine,hincoming,?_⟩
    intro haZero
    obtain ⟨hbZero,f,N,hf,hNH,hwF,hmapF,hoF,hnoF,hprefixF,
      v,J,hv,hJN,hwV,hmapV,hoV,hnoV,hprefixV,
      w,M,hwEarlier,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hgrowing⟩ :=
        hincoming.2 haZero
    have hH := h.qWidthLower
    have hnew := refine_eight_low_fourth_ancestry
      (t-7-3) M (columnSum w M 5) w (by omega) hgrowing
    exact ⟨hbZero,f,N,hf,hNH,hwF,hmapF,hoF,hnoF,hprefixF,
      v,J,hv,hJN,hwV,hmapV,hoV,hnoV,hprefixV,
      w,M,hwEarlier,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hnew⟩
  · exact Or.inr hpFourteen

theorem source_nine_eight_low_fourth_preserves_low_pair
    (t L a b : Nat) (d : Nat → Nat)
    (history : SourceNineZeroBitsE8LowFourthContinuation t L a b d) :
    SourceNineZeroBitsE8LowPairContinuation t L a b d :=
  history.1

#print axioms five_family_fixed_s_q_source_nine_eight_low_fourth_history
#print axioms source_nine_eight_low_fourth_preserves_low_pair

end Actual196SourceNineE8LowFourthHistory
