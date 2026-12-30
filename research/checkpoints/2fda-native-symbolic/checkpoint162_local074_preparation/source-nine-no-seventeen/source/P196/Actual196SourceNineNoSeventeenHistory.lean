import P196.Actual196SourceNineSeventhCoupling
import P196.Actual196SourceNineZeroBitsOriginalFourthOne

/-!
The SAME original source-nine nongrowing history cannot have E = 17 in its
retained first growing ancestor. The complete original record is preserved.
The two strengthened records copy the previous complete records and append
only E != 17 on the same chosen A/B witnesses. Original F = 14 or 16 and
the E = 8 alternative are untouched. No new actual entrance, time, or width
assumption is introduced by the final fixed-S consumer.
Source-only preparation; native verification has not started.
-/
namespace Actual196SourceNineNoSeventeenHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196TwoFourteenOuterOneZero
open Actual196FiveFamilySourceNineNongrowing
open Actual196SourceNineZeroBitsGrowingAncestry
open Actual196SourceNineZeroBitsOriginalHistory
open Actual196SourceNineZeroBitsFourthOne
open Actual196SourceNineZeroBitsOriginalFourthOne
open Actual196SourceNineSeventhCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_seventeen_seventh_bound
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 7 ≤ K) (ho : DecimalDigits.carry q K = 1)
    (hsource : q 5 = 17) :
    nextColumns q K 6 ≤ 17 := by
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (by omega)
  have hdelay := folded_delay_update q K 5 (by omega) ha.2.2.2.1
  have hindex : K-1-5 = K-6 := by omega
  have hdelay' : extended q K (K-6) =
      lowDigit (q 5) (DecimalDigits.carry q (K-6)) := by
    change extended q K (K-6) =
      (q 5+DecimalDigits.carry q (K-1-5))%10 at hdelay
    rw [hindex] at hdelay
    exact hdelay
  have hemission := folded_emission_overflow q K 6 (by omega) ho
  rw [hdelay',hsource] at hemission
  have hlow := Nat.mod_lt (q 6+DecimalDigits.carry q 6) (show 0 < 10 from by decide)
  simp only [SevenColumn.lowDigit] at hemission
  omega

def SourceNineZeroBitsNoSeventeenAncestry
    (t L F : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsFourthOneAncestry t L F d ∧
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
        (segment (columnSum B J) 1 5) 18 1 1

private theorem refine_no_seventeen_ancestry
    (t L F : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (history : SourceNineZeroBitsFourthOneAncestry t L F d)
    (hNext : F = 15 → columnSum d L 6 = 18) :
    SourceNineZeroBitsNoSeventeenAncestry t L F d := by
  have historyCopy := history
  rcases historyCopy with
    ⟨_old,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,
      hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
      B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail⟩
  have hEnot : E ≠ 17 := by
    intro hE17
    have hnAone : DecimalDigits.carry (columnSum A K) (K-5) = 1 := by
      rw [hE17] at hreverseA
      simp only [SevenColumn.carry] at hreverseA
      omega
    have hFifteen : F = 15 := by
      rw [hE17,hnAone] at hFframe
      have hrCases : r = 0 ∨ r = 1 := by omega
      rcases hrCases with rfl | rfl <;>
        simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero,
          Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at hFframe <;> omega
    have hsource17 : columnSum A K 5 = 17 := by
      have hh := congrArg (fun s : List Nat => s.getD 5 0) hpA
      change columnSum A K 5 = E at hh
      exact hh.trans hE17
    have hlimit := growing_seventeen_seventh_bound
      (columnSum A K) K (canonical_admissible _ _ _ hA) (by omega) hoA hsource17
    rw [hmapA 6 (by omega),hNext hFifteen] at hlimit
    omega
  exact ⟨history,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
    hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
    B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail⟩

def SourceNineZeroBitsNoSeventeenContinuation
    (t L a b : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsOriginalFourthOneContinuation t L a b d ∧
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
          SourceNineZeroBitsNoSeventeenAncestry (t-3) M (columnSum w M 5) w)

private theorem refine_original_no_seventeen
    (t L : Nat) (d R T U V W Q I : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z)
    (hI : Canonical (orbit 196 (t-7)) I H)
    (hIp : wordPrefix (columnSum I H) 5 = [4,9,15,5*a,12+4*b-10*a])
    (hImap : ∀ i, i < H → nextColumns (columnSum I H) H i = columnSum Q H i)
    (hIng : DecimalDigits.carry (columnSum I H) H = 0)
    (history : SourceNineZeroBitsOriginalFourthOneContinuation (t-7) H a b I) :
    SourceNineZeroBitsNoSeventeenContinuation (t-7) H a b I := by
  have hH := h.qWidthLower
  have hK := h.qLength
  have hL := h.initialWidth
  refine ⟨history,?_⟩
  intro haZero
  obtain ⟨hbZero,e,N,he,hNH,hw,hmap,ho,hno,hprefix,
    v,J,hv,hJN,hwV,hmapV,hoV,hnoV,hprefixV,
    w,M,hwEarlier,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hgrowing⟩ :=
      history.2 haZero
  subst N
  subst J
  have hIp0 : wordPrefix (columnSum I H) 5 = [4,9,15,0,12] := by
    simpa only [haZero,hbZero,Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using hIp
  have hQp0 : wordPrefix (columnSum Q H) 5 = [9,9,10,2,4] := by
    simpa only [haZero,hbZero,Nat.mul_zero,Nat.add_zero] using h.qPrefix
  have hUTfour : nextColumns (columnSum U L) L 4 = 9 := by
    have hT4 : columnSum T L 4 = 9 :=
      congrArg (fun s : List Nat => s.getD 4 0) h.tPrefix
    rw [h.uMap 4 (by omega),hT4]
  have hNext : columnSum w M 5 = 15 → columnSum w M 6 = 18 := by
    intro hP15
    have hseventh := source_nine_fifteen_seventh_coupling
      (columnSum w M) (columnSum v H) (columnSum e H) (columnSum I H)
      (columnSum Q H) (columnSum W K) (columnSum V L) (columnSum U L)
      M H K L 0 0
      (canonical_admissible _ _ _ hwEarlier)
      (canonical_admissible _ _ _ hv)
      (canonical_admissible _ _ _ he)
      (canonical_admissible _ _ _ hI)
      (canonical_admissible _ _ _ h.qCanonical)
      (canonical_admissible _ _ _ h.wCanonical)
      (canonical_admissible _ _ _ h.vCanonical)
      (canonical_admissible _ _ _ h.uCanonical)
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
      hoW hoV ho hIng h.qMode h.wMode h.vMode h.uMode
      (by simpa only [Nat.mul_zero,Nat.add_zero] using hprefixW)
      hprefixV hprefix hIp0 hQp0 h.wPrefix h.vPrefix h.uPrefix
      hmapW hmapV hmap hImap h.qMap h.wMap h.vMap hUTfour hP15
    exact hseventh.2
  have hnew := refine_no_seventeen_ancestry
    (t-7-3) M (columnSum w M 5) w (by omega) hgrowing hNext
  exact ⟨hbZero,e,H,he,rfl,hw,hmap,ho,hno,hprefix,
    v,H,hv,rfl,hwV,hmapV,hoV,hnoV,hprefixV,
    w,M,hwEarlier,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hnew⟩

theorem five_family_fixed_s_q_source_nine_no_seventeen_history
    (t L : Nat) (d R T U V W Q : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z) :
    FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z ∧
    ∃ e I, Canonical (orbit 196 (t-7)) e I ∧ I = H ∧
      nextWidth (columnSum e I) I = H ∧
      (∀ i, i < H → nextColumns (columnSum e I) I i = columnSum Q H i) ∧
      DecimalDigits.carry (columnSum e I) I = 0 ∧
      NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e I) 5) 0 0 ∧
      ((wordPrefix (columnSum e I) 5 = [4,9,15,5*a,12+4*b-10*a] ∧
          SourceNineZeroBitsNoSeventeenContinuation (t-7) I a b e) ∨
        wordPrefix (columnSum e I) 5 = [4,14,14,10+5*a,11+5*b-10*a]) := by
  obtain ⟨_hOld,e,I,he,hIH,hw,hmap,ho,hno,hcases⟩ :=
    five_family_fixed_s_q_source_nine_zero_bits_fourth_one_history
      t L d R T U V W Q K H a b z h
  refine ⟨h,e,I,he,hIH,hw,hmap,ho,hno,?_⟩
  rcases hcases with ⟨hpNine,hincoming⟩ | hpFourteen
  · subst I
    exact Or.inl ⟨hpNine,refine_original_no_seventeen
      t L d R T U V W Q e K H a b z h he hpNine hmap ho hincoming⟩
  · exact Or.inr hpFourteen

theorem source_nine_no_seventeen_preserves_original_fourth_one
    (t L a b : Nat) (d : Nat → Nat)
    (history : SourceNineZeroBitsNoSeventeenContinuation t L a b d) :
    SourceNineZeroBitsOriginalFourthOneContinuation t L a b d :=
  history.1

#print axioms five_family_fixed_s_q_source_nine_no_seventeen_history
#print axioms source_nine_no_seventeen_preserves_original_fourth_one

end Actual196SourceNineNoSeventeenHistory
