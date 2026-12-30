import P196.Actual196SourceNineE8ThirdTwelveCoupling
import P196.Actual196SourceNineE8ThirdTwelveHistory

/-!
Refine the complete original FixedS source-nine history on its SAME A/B
witnesses. Only E=8 gains r=1/F=15, A6=9, B width at least8, the nine
surviving seven-column words and their actual lower carry ports.
The old ThirdTwelve record, every previous map, all original alternatives,
F14/F16 and source14 remain. The original eight-map coupling discharges
P6=18; no new width, time or entrance assumption is introduced.
The private r0 proof is an exact attributed ef973 copy with zero new
helper credit. Pending original prerequisites keep their original status.
-/
namespace Actual196SourceNineE8ThirdTwelveSevenHistory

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

open Actual196SourceNineE8ThirdTwelveHistory
open Actual196SourceNineE8ThirdTwelveCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem head_eighteen_seven_eight_impossible
    (s : List Nat) (h : OverflowTail [11,5,11,7,8] s 18 1 1) : False := by
  obtain ⟨X,p,_s1,_hs0,hX,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨u,hu,hrev0⟩ := tail0.outer_carry
  obtain ⟨hXeq,hXlow⟩ := growing_source_balance 9 2 1 X p u
    (by decide) (by decide) (by decide) hX hp hu
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hy0)
    (by simpa only [Nat.reduceAdd,Nat.reduceMul] using hv0) hrev0
  rw [hXlow,hXeq] at tail0
  obtain ⟨Y,q,_s2,_hs1,hY,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
  obtain ⟨hYeq,hYlow⟩ := growing_source_balance 2 3 p Y q u1
    (by decide) (by decide) hp hY hq hu1 hy1 hv1 hrev1
  rw [hYlow,hYeq] at tail1
  obtain ⟨Z,a,_s3,_hs2,hZ,ha,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hrev2⟩ := tail2.outer_carry
  obtain ⟨hZeq,hZlow⟩ := growing_source_balance 3 8 q Z a u2
    (by decide) (by decide) hq hZ ha hu2 hy2 hv2 hrev2
  rw [hZlow,hZeq] at tail2
  obtain ⟨D,b,_s4,_hs3,hD,hb,_hy3,hv3,tail3⟩ := overflow_uncons tail2
  have haOne : a = 1 := by
    by_cases ha0 : a = 0
    · rw [ha0] at hv3
      have hlow8 : lowDigit (8+9*0) b = 8+b := by
        simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero]
        omega
      rw [hlow8] at hv3
      omega
    · omega
  rw [haOne] at hv3
  have hlow17 : lowDigit (8+9*1) b = 7+b := by
    simp only [SevenColumn.lowDigit,Nat.mul_one,Nat.reduceAdd]
    omega
  rw [hlow17] at hv3
  have hbZero : b = 0 := by omega
  have hDdigit : lowDigit D 1 = 0 := by omega
  have hDnine : D = 9 := by
    have hsplit := Nat.mod_add_div (D+1) 10
    simp only [SevenColumn.lowDigit] at hDdigit
    omega
  have hDlow : SevenColumn.carry D a = 1 := by
    rw [hDnine,haOne]
    rfl
  rw [hDlow,hDnine,hbZero] at tail3
  obtain ⟨G,n,_s5,_hs4,_hG,hn,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hnZero : n = 0 := by
    simp only [SevenColumn.carry] at hy4
    omega
  rw [hnZero] at hv4
  have hlow9 : lowDigit 9 0 = 9 := rfl
  rw [hlow9] at hv4
  omega

def SourceNineZeroBitsE8ThirdTwelveSevenAncestry
    (t L F : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsE8ThirdTwelveAncestry t L F d ∧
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
        ∃ p aB bB wB, p < 2 ∧ aB < 2 ∧ bB < 2 ∧ wB < 2 ∧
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

private theorem refine_eight_third_twelve_seven_ancestry
    (t L F : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (history : SourceNineZeroBitsE8ThirdTwelveAncestry t L F d)
    (hNext : F = 15 → columnSum d L 6 = 18) :
    SourceNineZeroBitsE8ThirdTwelveSevenAncestry t L F d := by
  have historyCopy := history
  rcases historyCopy with
    ⟨_old,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
      hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
      B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow,hThird⟩
  have hSeven : E = 8 → r = 1 ∧ F = 15 ∧
      columnSum A K 6 = 9 ∧ 8 ≤ J ∧
      ∃ p aB bB wB, p < 2 ∧ aB < 2 ∧ bB < 2 ∧ wB < 2 ∧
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
    have hrOne : r = 1 := by
      by_cases hr0 : r = 0
      · have htail0 : OverflowTail [11,5,11,7,8]
            (segment (columnSum B J) 1 5) 18 1 1 := by
          simpa only [hcOne,hr0,hE8,Nat.mul_zero,Nat.mul_one,
            Nat.add_zero,Nat.reduceAdd] using hBtail
        exact False.elim (head_eighteen_seven_eight_impossible
          (segment (columnSum B J) 1 5) htail0)
      · omega
    have hnAZero : DecimalDigits.carry (columnSum A K) (K-5) = 0 := by
      rw [hE8] at hreverseA
      simp only [SevenColumn.carry] at hreverseA
      omega
    have hFifteen : F = 15 := by
      rw [hE8,hrOne,hnAZero] at hFframe
      simpa only [SevenColumn.lowDigit,Nat.mul_one,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using hFframe
    have hAp : wordPrefix (columnSum A K) 6 = [9,11,5,11,16,8] := by
      simpa only [hcOne,hrOne,hE8,Nat.mul_one,Nat.reduceAdd] using hpA
    have hnew := source_nine_eight_third_twelve_same_seven
      t L d A B K J hL hA hKL hmapA hoA hAp (hNext hFifteen)
      hB hJK hmapB hoB hBzero (hThird hE8)
    exact ⟨hrOne,hFifteen,hnew⟩
  exact ⟨history,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
    hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
    B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow,hThird,hSeven⟩

def SourceNineZeroBitsE8ThirdTwelveSevenContinuation
    (t L a b : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsE8ThirdTwelveContinuation t L a b d ∧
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
          SourceNineZeroBitsE8ThirdTwelveSevenAncestry (t-3) M (columnSum w M 5) w)

private theorem refine_original_eight_third_twelve_seven
    (t L : Nat) (d R T U V W Q I : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z)
    (hI : Canonical (orbit 196 (t-7)) I H)
    (hIp : wordPrefix (columnSum I H) 5 = [4,9,15,5*a,12+4*b-10*a])
    (hImap : ∀ i, i < H → nextColumns (columnSum I H) H i = columnSum Q H i)
    (hIng : DecimalDigits.carry (columnSum I H) H = 0)
    (history : SourceNineZeroBitsE8ThirdTwelveContinuation (t-7) H a b I) :
    SourceNineZeroBitsE8ThirdTwelveSevenContinuation (t-7) H a b I := by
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
  have hnew := refine_eight_third_twelve_seven_ancestry
    (t-7-3) M (columnSum w M 5) w (by omega) hgrowing hNext
  exact ⟨hbZero,e,H,he,rfl,hw,hmap,ho,hno,hprefix,
    v,H,hv,rfl,hwV,hmapV,hoV,hnoV,hprefixV,
    w,M,hwEarlier,hMJ,hwW,hmapW,hoW,hprefixW,htailW,hF,hFhi,hnew⟩

theorem five_family_fixed_s_q_source_nine_eight_third_twelve_seven_history
    (t L : Nat) (d R T U V W Q : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z) :
    FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z ∧
    ∃ e I, Canonical (orbit 196 (t-7)) e I ∧ I = H ∧
      nextWidth (columnSum e I) I = H ∧
      (∀ i, i < H → nextColumns (columnSum e I) I i = columnSum Q H i) ∧
      DecimalDigits.carry (columnSum e I) I = 0 ∧
      NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e I) 5) 0 0 ∧
      ((wordPrefix (columnSum e I) 5 = [4,9,15,5*a,12+4*b-10*a] ∧
          SourceNineZeroBitsE8ThirdTwelveSevenContinuation (t-7) I a b e) ∨
        wordPrefix (columnSum e I) 5 = [4,14,14,10+5*a,11+5*b-10*a]) := by
  obtain ⟨_hOld,e,I,he,hIH,hw,hmap,ho,hno,hcases⟩ :=
    five_family_fixed_s_q_source_nine_eight_third_twelve_history
      t L d R T U V W Q K H a b z h
  refine ⟨h,e,I,he,hIH,hw,hmap,ho,hno,?_⟩
  rcases hcases with ⟨hpNine,hincoming⟩ | hpFourteen
  · subst I
    exact Or.inl ⟨hpNine,refine_original_eight_third_twelve_seven
      t L d R T U V W Q e K H a b z h he hpNine hmap ho hincoming⟩
  · exact Or.inr hpFourteen

theorem source_nine_eight_third_twelve_seven_preserves_third_twelve
    (t L a b : Nat) (d : Nat → Nat)
    (history : SourceNineZeroBitsE8ThirdTwelveSevenContinuation t L a b d) :
    SourceNineZeroBitsE8ThirdTwelveContinuation t L a b d :=
  history.1

#print axioms five_family_fixed_s_q_source_nine_eight_third_twelve_seven_history
#print axioms source_nine_eight_third_twelve_seven_preserves_third_twelve

end Actual196SourceNineE8ThirdTwelveSevenHistory
