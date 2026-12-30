import P196.Actual196SourceNineE8LowFourthObstruction
import P196.Actual196SourceNineE8LowPairHistory

/-!
The complete low-pair E8 branch is excluded on its SAME chosen B witness.
Both fourth values8/17 use the new finite certificates, while the accepted
fifth restriction is consumed through the unchanged old low-pair history.
For E=8 only the remaining third coefficient12 is forced. The original
FixedS record, every earlier map, both other head pairs, F14/F16 and the
source14 alternative remain. No FirstHitSegment entrance is asserted.
The three-frame balancing spine adapts the existing private a627 helper
with zero independent helper novelty; its original complete tail is retained.
-/
namespace Actual196SourceNineE8ThirdTwelveHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196TwoFourteenOuterOneZero
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FiveFamilySourceNineNongrowing
open Actual196SourceNineZeroBitsGrowingAncestry
open Actual196SourceNineZeroBitsOriginalHistory
open Actual196SourceNineZeroBitsFourthOne
open Actual196SourceNineZeroBitsOriginalFourthOne
open Actual196SourceNineSeventhCoupling
open Actual196SourceNineNoSeventeenHistory
open Actual196SourceNineE8HeadHistory
open Actual196SourceNineE8LowPairHistory
open Actual196SourceNineE8LowFourthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000



private theorem head_eighteen_three_source_shape
    (rest s : List Nat)
    (h : OverflowTail (11::5::11::rest) s 18 1 1) :
    ∃ p q a tail, p<2 ∧ q<2 ∧ a<2 ∧
      s=(2+9*p)::(3+9*q)::(8+9*a)::tail := by
  obtain ⟨X,p,_s1,hs0,hX,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨m0,hm0,hr0⟩ := tail0.outer_carry
  obtain ⟨hXeq,hXlow⟩ := growing_source_balance 9 2 1 X p m0
    (by decide) (by decide) (by decide) hX hp hm0
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hy0)
    (by simpa only [Nat.reduceAdd,Nat.reduceMul] using he0) hr0
  rw [hXlow,hXeq] at tail0
  obtain ⟨Y,q,_s2,hs1,hY,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨m1,hm1,hr1⟩ := tail1.outer_carry
  obtain ⟨hYeq,hYlow⟩ := growing_source_balance 2 3 p Y q m1
    (by decide) (by decide) hp hY hq hm1 hy1 he1 hr1
  rw [hYlow,hYeq] at tail1
  obtain ⟨Z,a,s3,hs2,hZ,ha,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨m2,hm2,hr2⟩ := tail2.outer_carry
  obtain ⟨hZeq,_hZlow⟩ := growing_source_balance 3 8 q Z a m2
    (by decide) (by decide) hq hZ ha hm2 hy2 he2 hr2
  refine ⟨p,q,a,s3,hp,hq,ha,?_⟩
  rw [hs0,hs1,hs2,hXeq,hYeq,hZeq]


def SourceNineZeroBitsE8ThirdTwelveAncestry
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
      (E = 8 → columnSum B J 2 = 12)

private theorem refine_eight_third_twelve_ancestry
    (t L F : Nat) (d : Nat → Nat) (hL : 8≤L)
    (history : SourceNineZeroBitsE8LowPairAncestry t L F d) :
    SourceNineZeroBitsE8ThirdTwelveAncestry t L F d := by
  have historyCopy := history
  rcases historyCopy with
    ⟨_old,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
      hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
      B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow⟩
  have hThird : E=8 → columnSum B J 2=12 := by
    intro hE8
    have htail : OverflowTail [11,5,11,7+9*r,E]
        (segment (columnSum B J) 1 5) 18 1 1 := by
      simpa only [hcOne,Nat.mul_one,Nat.reduceAdd] using hBtail
    obtain ⟨_p,q,a,_tail,_hp,hq,ha,hs⟩ :=
      head_eighteen_three_source_shape [7+9*r,E]
        (segment (columnSum B J) 1 5) htail
    have hB2eq : columnSum B J 2=3+9*q :=
      congrArg (fun s : List Nat => s.getD 1 0) hs
    have hB3eq : columnSum B J 3=8+9*a :=
      congrArg (fun s : List Nat => s.getD 2 0) hs
    have hqCases : q=0 ∨ q=1 := by omega
    rcases hqCases with hq0 | hq1
    · have hB2 : columnSum B J 2=3 := by
        simpa only [hq0,Nat.mul_zero,Nat.add_zero] using hB2eq
      have hB1 : columnSum B J 1=2 := by
        rcases hEight hE8 with hfirst | hsecond
        · exact hfirst
        · omega
      obtain ⟨hB4,hB5⟩ := hLow hE8 hB1 hB2
      have hprefix : wordPrefix (columnSum B J) 6=
          [18,2,3,8+9*a,8,0] := by
        change [columnSum B J 0,columnSum B J 1,columnSum B J 2,
          columnSum B J 3,columnSum B J 4,columnSum B J 5]=
          [18,2,3,8+9*a,8,0]
        rw [hBzero,hB1,hB2,hB3eq,hB4,hB5]
      exact False.elim
        (actual_eighteen_two_three_eight_zero_impossible
          (t-2) J a B (by omega) ha hB hprefix)
    · simpa only [hq1,Nat.mul_one,Nat.reduceAdd] using hB2eq
  exact ⟨history,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
    hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
    B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow,hThird⟩


def SourceNineZeroBitsE8ThirdTwelveContinuation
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
          SourceNineZeroBitsE8ThirdTwelveAncestry (t-3) M (columnSum w M 5) w)

private theorem refine_eight_third_twelve_continuation
    (t L a b : Nat) (d : Nat → Nat) (hL : 9≤L)
    (history : SourceNineZeroBitsE8LowPairContinuation t L a b d) :
    SourceNineZeroBitsE8ThirdTwelveContinuation t L a b d := by
  refine ⟨history,?_⟩
  intro haZero
  obtain ⟨hbZero,e,K,he,hKL,hw,hmap,ho,hno,hprefix,
    v,J,hv,hJK,hwV,hmapV,hoV,hnoV,hprefixV,
    w,M,hwEarlier,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hgrowing⟩ :=
      history.2 haZero
  have hnew := refine_eight_third_twelve_ancestry
    (t-3) M (columnSum w M 5) w (by omega) hgrowing
  exact ⟨hbZero,e,K,he,hKL,hw,hmap,ho,hno,hprefix,
    v,J,hv,hJK,hwV,hmapV,hoV,hnoV,hprefixV,
    w,M,hwEarlier,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hnew⟩


theorem five_family_fixed_s_q_source_nine_eight_third_twelve_history
    (t L : Nat) (d R T U V W Q : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z) :
    FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z ∧
    ∃ e I, Canonical (orbit 196 (t-7)) e I ∧ I = H ∧
      nextWidth (columnSum e I) I = H ∧
      (∀ i, i < H → nextColumns (columnSum e I) I i = columnSum Q H i) ∧
      DecimalDigits.carry (columnSum e I) I = 0 ∧
      NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e I) 5) 0 0 ∧
      ((wordPrefix (columnSum e I) 5 = [4,9,15,5*a,12+4*b-10*a] ∧
          SourceNineZeroBitsE8ThirdTwelveContinuation (t-7) I a b e) ∨
        wordPrefix (columnSum e I) 5 = [4,14,14,10+5*a,11+5*b-10*a]) := by
  obtain ⟨_hOld,e,I,he,hIH,hw,hmap,ho,hno,hcases⟩ :=
    five_family_fixed_s_q_source_nine_eight_low_pair_history
      t L d R T U V W Q K H a b z h
  refine ⟨h,e,I,he,hIH,hw,hmap,ho,hno,?_⟩
  rcases hcases with ⟨hpNine,hincoming⟩ | hpFourteen
  · have hIwidth : 9≤I := by
      have hH := h.qWidthLower
      omega
    exact Or.inl ⟨hpNine,refine_eight_third_twelve_continuation
      (t-7) I a b e hIwidth hincoming⟩
  · exact Or.inr hpFourteen

theorem source_nine_eight_third_twelve_preserves_low_pair
    (t L a b : Nat) (d : Nat → Nat)
    (history : SourceNineZeroBitsE8ThirdTwelveContinuation t L a b d) :
    SourceNineZeroBitsE8LowPairContinuation t L a b d :=
  history.1

#print axioms five_family_fixed_s_q_source_nine_eight_third_twelve_history
#print axioms source_nine_eight_third_twelve_preserves_low_pair

end Actual196SourceNineE8ThirdTwelveHistory
