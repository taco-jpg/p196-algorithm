import P196.Actual196SourceNineE8ThirdTwelvePZeroObstruction
import P196.Actual196SourceNineE8ThirdTwelveSevenHistory

/-!
Keep the complete original FixedS history and append p=1 only to the
SAME E=8 head-eighteen witness. The six p=1 words remain open.
This is a logical attachment of the new p=0 certificate; it adds no scalar
proof, inverse search, age/width premise, or original entrance.
All older records and maps remain, including source14 and F14/F16.
The pending source dependencies retain their original native status.
-/
namespace Actual196SourceNineE8ThirdTwelveFirstOneHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196TwoFourteenOuterOneZero
open Actual196SourceNineE8ThirdTwelveHistory
open Actual196SourceNineE8ThirdTwelveSevenHistory
open Actual196SourceNineE8ThirdTwelvePZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SourceNineZeroBitsE8ThirdTwelveFirstOneAncestry
    (t L F : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsE8ThirdTwelveSevenAncestry t L F d ∧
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
      (E = 8 → columnSum B J 2 = 12) ∧
      (E = 8 → r = 1 ∧ F = 15 ∧
        columnSum A K 6 = 9 ∧ 8 ≤ J ∧
        ∃ p aB bB wB, p < 2 ∧ aB < 2 ∧ bB < 2 ∧ wB < 2 ∧ p = 1 ∧
          aB ≤ p ∧ p ≤ aB+bB ∧ wB ≤ p+bB ∧
          wordPrefix (columnSum B J) 7 =
            [18,2+9*p,12,8+9*aB,8+9*bB,0,9+9*wB] ∧
          DecimalDigits.carry (columnSum B J) 1 = 1 ∧
          DecimalDigits.carry (columnSum B J) 2 = p ∧
          DecimalDigits.carry (columnSum B J) 3 = 1 ∧
          DecimalDigits.carry (columnSum B J) 4 = aB ∧
          DecimalDigits.carry (columnSum B J) 5 = bB ∧
          DecimalDigits.carry (columnSum B J) 6 = 0 ∧
          DecimalDigits.carry (columnSum B J) 7 = wB)

private theorem refine_eight_third_twelve_first_one_ancestry
    (t L F : Nat) (d : Nat → Nat)
    (history : SourceNineZeroBitsE8ThirdTwelveSevenAncestry t L F d) :
    SourceNineZeroBitsE8ThirdTwelveFirstOneAncestry t L F d := by
  have historyCopy := history
  rcases historyCopy with
    ⟨_old,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
      hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
      B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow,hThird,hSeven⟩
  have hFirstOne : E = 8 → r = 1 ∧ F = 15 ∧
      columnSum A K 6 = 9 ∧ 8 ≤ J ∧
      ∃ p aB bB wB, p < 2 ∧ aB < 2 ∧ bB < 2 ∧ wB < 2 ∧ p = 1 ∧
        aB ≤ p ∧ p ≤ aB+bB ∧ wB ≤ p+bB ∧
        wordPrefix (columnSum B J) 7 =
          [18,2+9*p,12,8+9*aB,8+9*bB,0,9+9*wB] ∧
        DecimalDigits.carry (columnSum B J) 1 = 1 ∧
        DecimalDigits.carry (columnSum B J) 2 = p ∧
        DecimalDigits.carry (columnSum B J) 3 = 1 ∧
        DecimalDigits.carry (columnSum B J) 4 = aB ∧
        DecimalDigits.carry (columnSum B J) 5 = bB ∧
        DecimalDigits.carry (columnSum B J) 6 = 0 ∧
        DecimalDigits.carry (columnSum B J) 7 = wB := by
    intro hE8
    obtain ⟨hrOne,hFifteen,hA6,hJ,p,aB,bB,wB,hp,haB,hbB,hwBbit,
      hap,hpab,hwpb,hprefix,hports⟩ := hSeven hE8
    have hprefixZero : wordPrefix (columnSum B J) 7 =
        [18,2+9*p,12,8+9*aB,8+9*bB,9*0,9+9*wB] := by
      simpa only [Nat.mul_zero] using hprefix
    have hpOne : p = 1 := actual_eighteen_third_twelve_first_one
      (t-2) J p aB bB 0 wB B (by omega) hp haB hbB
      (by decide) hwBbit (Nat.zero_le bB) (Nat.zero_le wB) hB hprefixZero
    exact ⟨hrOne,hFifteen,hA6,hJ,p,aB,bB,wB,hp,haB,hbB,hwBbit,hpOne,
      hap,hpab,hwpb,hprefix,hports⟩
  exact ⟨history,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
    hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
    B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow,hThird,hFirstOne⟩

def SourceNineZeroBitsE8ThirdTwelveFirstOneContinuation
    (t L a b : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsE8ThirdTwelveSevenContinuation t L a b d ∧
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
          SourceNineZeroBitsE8ThirdTwelveFirstOneAncestry (t-3) M (columnSum w M 5) w)

private theorem refine_eight_third_twelve_first_one_continuation
    (t L a b : Nat) (d : Nat → Nat)
    (history : SourceNineZeroBitsE8ThirdTwelveSevenContinuation t L a b d) :
    SourceNineZeroBitsE8ThirdTwelveFirstOneContinuation t L a b d := by
  refine ⟨history,?_⟩
  intro haZero
  obtain ⟨hbZero,e,K,he,hKL,hwE,hmapE,hoE,hnoE,hprefixE,
    v,J,hv,hJK,hwV,hmapV,hoV,hnoV,hprefixV,
    w,M,hw,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hancestry⟩ :=
      history.2 haZero
  exact ⟨hbZero,e,K,he,hKL,hwE,hmapE,hoE,hnoE,hprefixE,
    v,J,hv,hJK,hwV,hmapV,hoV,hnoV,hprefixV,
    w,M,hw,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,
    refine_eight_third_twelve_first_one_ancestry
      (t-3) M (columnSum w M 5) w hancestry⟩

theorem five_family_fixed_s_q_source_nine_eight_third_twelve_first_one_history
    (t L : Nat) (d R T U V W Q : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z) :
    FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z ∧
    ∃ e I, Canonical (orbit 196 (t-7)) e I ∧ I = H ∧
      nextWidth (columnSum e I) I = H ∧
      (∀ i, i < H → nextColumns (columnSum e I) I i = columnSum Q H i) ∧
      DecimalDigits.carry (columnSum e I) I = 0 ∧
      NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e I) 5) 0 0 ∧
      ((wordPrefix (columnSum e I) 5 = [4,9,15,5*a,12+4*b-10*a] ∧
          SourceNineZeroBitsE8ThirdTwelveFirstOneContinuation (t-7) I a b e) ∨
        wordPrefix (columnSum e I) 5 = [4,14,14,10+5*a,11+5*b-10*a]) := by
  obtain ⟨_hOld,e,I,he,hIH,hw,hmap,ho,hno,hcases⟩ :=
    five_family_fixed_s_q_source_nine_eight_third_twelve_seven_history
      t L d R T U V W Q K H a b z h
  refine ⟨h,e,I,he,hIH,hw,hmap,ho,hno,?_⟩
  rcases hcases with ⟨hpNine,hincoming⟩ | hpFourteen
  · exact Or.inl ⟨hpNine,refine_eight_third_twelve_first_one_continuation
      (t-7) I a b e hincoming⟩
  · exact Or.inr hpFourteen

theorem source_nine_eight_third_twelve_first_one_preserves_seven
    (t L a b : Nat) (d : Nat → Nat)
    (history : SourceNineZeroBitsE8ThirdTwelveFirstOneContinuation t L a b d) :
    SourceNineZeroBitsE8ThirdTwelveSevenContinuation t L a b d :=
  history.1

#print axioms five_family_fixed_s_q_source_nine_eight_third_twelve_first_one_history
#print axioms source_nine_eight_third_twelve_first_one_preserves_seven

end Actual196SourceNineE8ThirdTwelveFirstOneHistory
