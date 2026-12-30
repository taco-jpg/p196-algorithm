import P196.Actual196SourceNineE8LaterEighthCoupling
import P196.Actual196SourceNineE8EighthHistory

/-!
Attach the later U -> T constraint to the SAME original FixedS history.
The complete earlier eighth ancestry/continuation and its own A/B witnesses
remain. K7 and J7 become 9; the original P reverse bit is correlated with
P7=0 or P7=9. Both P alternatives and every unselected original arm remain.
All local widths and the T -> R fourth equation come from the supplied old
history. No new original entrance, age premise, inverse search, or tail lemma.
-/
namespace Actual196SourceNineE8LaterEighthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196TwoFourteenOuterOneZero
open Actual196SourceNineE8ThirdTwelveFirstOneHistory
open Actual196SourceNineE8EighthHistory
open Actual196SourceNineE8LaterEighthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def LaterEighthPortRestriction
    (B A P K J : Nat → Nat) (BN N H w : Nat) : Prop :=
  EighthPortRestriction B A P K BN N H w ∧
  K 7=9 ∧ DecimalDigits.carry K (H-8)=0 ∧ J 7=9 ∧
  ((P 7=0 ∧ DecimalDigits.carry P (N-7)=0) ∨
   (P 7=9 ∧ DecimalDigits.carry P (N-7)=1))

def SourceNineLaterEighthAncestry
    (t L F : Nat) (d kCols jCols : Nat → Nat) (kWidth : Nat) : Prop :=
  SourceNineEighthAncestry t L F d kCols kWidth ∧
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
          DecimalDigits.carry (columnSum B J) 7 = wB ∧
          LaterEighthPortRestriction
            (columnSum B J) (columnSum A K) (columnSum d L) kCols jCols
            J L kWidth wB)

private theorem refine_later_eighth_ancestry
    (t N : Nat) (d : Nat → Nat)
    (K J I Q W V U T : Nat → Nat) (H M L : Nat)
    (hP : Admissible N (columnSum d N))
    (hK : Admissible H K) (hJ : Admissible H J)
    (hI : Admissible H I) (hQ : Admissible H Q)
    (hW : Admissible M W) (hV : Admissible L V) (hU : Admissible L U)
    (hT : Admissible L T)
    (hN : 8≤N) (hH : 8≤H) (hM : 8≤M) (hL : 8≤L)
    (hPg : DecimalDigits.carry (columnSum d N) N=1)
    (hKng : DecimalDigits.carry K H=0)
    (hJng : DecimalDigits.carry J H=0)
    (hIng : DecimalDigits.carry I H=0)
    (hQg : DecimalDigits.carry Q H=1)
    (hWg : DecimalDigits.carry W M=1)
    (hVng : DecimalDigits.carry V L=0)
    (hUng : DecimalDigits.carry U L=0)
    (hTng : DecimalDigits.carry T L=0)
    (hPp : wordPrefix (columnSum d N) 5=[10,1,7,7,9])
    (hKp : wordPrefix K 5=[1,2,8,14,17])
    (hJp : wordPrefix J 5=[2,4,17,9,15])
    (hIp : wordPrefix I 5=[4,9,15,0,12])
    (hQp : wordPrefix Q 5=[9,9,10,2,4])
    (hWp : wordPrefix W 5=[10,9,0,3,6])
    (hVp : wordPrefix V 5=[1,0,10,3,9])
    (hUp : wordPrefix U 5=[2,1,0,8,9])
    (hTp : wordPrefix T 5=[4,2,0,17,9])
    (hPK : ∀ i, i<H → nextColumns (columnSum d N) N i=K i)
    (hKJ : ∀ i, i<H → nextColumns K H i=J i)
    (hJI : ∀ i, i<H → nextColumns J H i=I i)
    (hIQ : ∀ i, i<H → nextColumns I H i=Q i)
    (hQW : ∀ i, i<M → nextColumns Q H i=W i)
    (hWV : ∀ i, i<L → nextColumns W M i=V i)
    (hVU : ∀ i, i<L → nextColumns V L i=U i)
    (hUT : ∀ i, i<L → nextColumns U L i=T i)
    (hTRfour : nextColumns T L 4=9)
    (history : SourceNineEighthAncestry t N (columnSum d N 5) d K H) :
    SourceNineLaterEighthAncestry t N (columnSum d N 5) d K J H := by
  have historyCopy := history
  rcases historyCopy with
    ⟨_old,hF,hFhi,A,AN,c,r,E,hA,hAN,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
      hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
      B,BN,hB,hBN,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow,hThird,hSeven⟩
  refine ⟨history,hF,hFhi,A,AN,c,r,E,hA,hAN,hwA,hmapA,hoA,hc,hr,hE,hcOne,hEnot,
    hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,
    B,BN,hB,hBN,hwB,hmapB,hoB,hBzero,hBtail,hEight,hLow,hThird,?_⟩
  intro hE8
  obtain ⟨hrOne,hP15,hA6,hBN8,p,aB,bB,wB,hp,haB,hbB,hwBbit,hpOne,
    hap,hpab,hwpb,hprefix,hB1,hB2,hB3,hB4,hB5port,hB6port,hB7port,hOldPorts⟩ :=
      hSeven hE8
  have hA5eq : columnSum A AN 5=E :=
    congrArg (fun s : List Nat => s.getD 5 0) hpA
  have hA5 : columnSum A AN 5=8 := hA5eq.trans hE8
  have hAlower6 : DecimalDigits.carry (columnSum A AN) 6=0 := by
    change (columnSum A AN 5+DecimalDigits.carry (columnSum A AN) 5)/10=0
    rw [hA5,hlowerA,hrOne]
  have hB5 : columnSum B BN 5=0 :=
    congrArg (fun s : List Nat => s.getD 5 0) hprefix
  have hB6 : columnSum B BN 6=9+9*wB :=
    congrArg (fun s : List Nat => s.getD 6 0) hprefix
  refine ⟨hrOne,hP15,hA6,hBN8,p,aB,bB,wB,hp,haB,hbB,hwBbit,hpOne,
    hap,hpab,hwpb,hprefix,hB1,hB2,hB3,hB4,hB5port,hB6port,hB7port,?_⟩
  have hNew := source_nine_later_eighth_same_maps
    (columnSum B BN) (columnSum A AN) (columnSum d N)
    K J I Q W V U T BN AN N H M L 0 0 wB
    (canonical_admissible _ _ _ hB) (canonical_admissible _ _ _ hA)
    hP hK hJ hI hQ hW hV hU hT
    hBN8 (by omega) hN hH hM hL
    (by decide) (by decide) hwBbit
    hoB hoA hPg hKng hJng hIng hQg hWg hVng hUng hTng
    hB5 hB6 hB6port hA5 hA6 hAlower6
    (by simpa only [Nat.mul_zero,Nat.add_zero] using hPp)
    hKp hJp hIp hQp hWp hVp hUp hTp
    hmapB hmapA hPK hKJ hJI hIQ hQW hWV hVU hUT hTRfour hP15
  exact ⟨hOldPorts,hNew.2.1,hNew.2.2.1,hNew.2.2.2.1,hNew.2.2.2.2.1⟩

def SourceNineLaterEighthContinuation
    (t L a b : Nat) (d : Nat → Nat) : Prop :=
  SourceNineEighthContinuation t L a b d ∧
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
          SourceNineLaterEighthAncestry (t-3) M (columnSum w M 5) w
            (columnSum v J) (columnSum e K) J)

theorem five_family_fixed_s_q_source_nine_later_eighth_history
    (t L : Nat) (d R T U V W Q : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z) :
    FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z ∧
    ∃ e I, Canonical (orbit 196 (t-7)) e I ∧ I=H ∧
      nextWidth (columnSum e I) I=H ∧
      (∀ i, i<H → nextColumns (columnSum e I) I i=columnSum Q H i) ∧
      DecimalDigits.carry (columnSum e I) I=0 ∧
      NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e I) 5) 0 0 ∧
      ((wordPrefix (columnSum e I) 5=[4,9,15,5*a,12+4*b-10*a] ∧
          SourceNineLaterEighthContinuation (t-7) I a b e) ∨
       wordPrefix (columnSum e I) 5=[4,14,14,10+5*a,11+5*b-10*a]) := by
  obtain ⟨_old,e,I,he,hIH,hwI,hmapI,hoI,hnoI,hcases⟩ :=
    five_family_fixed_s_q_source_nine_eighth_history
      t L d R T U V W Q K H a b z h
  refine ⟨h,e,I,he,hIH,hwI,hmapI,hoI,hnoI,?_⟩
  rcases hcases with ⟨hpNine,hincoming⟩ | hpFourteen
  · refine Or.inl ⟨hpNine,hincoming,?_⟩
    intro haZero
    obtain ⟨hbZero,jRow,JWidth,hj,hJI,hwJ,hmapJ,hoJ,hnoJ,hpJ,
      kRow,KWidth,hk,hKJ,hwK,hmapK,hoK,hnoK,hpK,
      pRow,N,hpRow,hNH,hwP,hmapP,hoP,hpP,htailP,hF,hFhi,hancestry⟩ :=
        hincoming.2 haZero
    subst I
    subst JWidth
    subst KWidth
    have hIp : wordPrefix (columnSum e H) 5=[4,9,15,0,12] := by
      simpa only [haZero,hbZero,Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using hpNine
    have hQp : wordPrefix (columnSum Q H) 5=[9,9,10,2,4] := by
      simpa only [haZero,hbZero,Nat.mul_zero,Nat.add_zero] using h.qPrefix
    have hR4 : columnSum R L 4=9 :=
      congrArg (fun s : List Nat => s.getD 4 0) h.rPrefix
    have hTRfour : nextColumns (columnSum T L) L 4=9 :=
      (h.tMap 4 (by have hL := h.initialWidth; omega)).trans hR4
    have hN8 : 8≤N := by
      have hH := h.qWidthLower
      omega
    have hH8 : 8≤H := by have hH := h.qWidthLower; omega
    have hK8 : 8≤K := by
      have hKL := h.wLength
      have hL := h.initialWidth
      omega
    have hL8 : 8≤L := by have hL := h.initialWidth; omega
    have hnew := refine_later_eighth_ancestry ((t-7)-3) N pRow
      (columnSum kRow H) (columnSum jRow H) (columnSum e H)
      (columnSum Q H) (columnSum W K) (columnSum V L) (columnSum U L)
      (columnSum T L)
      H K L
      (canonical_admissible _ _ _ hpRow)
      (canonical_admissible _ _ _ hk) (canonical_admissible _ _ _ hj)
      (canonical_admissible _ _ _ he) (canonical_admissible _ _ _ h.qCanonical)
      (canonical_admissible _ _ _ h.wCanonical)
      (canonical_admissible _ _ _ h.vCanonical)
      (canonical_admissible _ _ _ h.uCanonical)
      (canonical_admissible _ _ _ h.tCanonical)
      hN8 hH8 hK8 hL8
      hoP hoK hoJ hoI h.qMode h.wMode h.vMode h.uMode h.tMode
      hpP hpK hpJ hIp hQp h.wPrefix h.vPrefix h.uPrefix h.tPrefix
      hmapP hmapK hmapJ hmapI h.qMap h.wMap h.vMap h.uMap hTRfour hancestry
    exact ⟨hbZero,jRow,H,hj,rfl,hwJ,hmapJ,hoJ,hnoJ,hpJ,
      kRow,H,hk,rfl,hwK,hmapK,hoK,hnoK,hpK,
      pRow,N,hpRow,hNH,hwP,hmapP,hoP,hpP,htailP,hF,hFhi,hnew⟩
  · exact Or.inr hpFourteen

theorem source_nine_later_eighth_preserves_eighth
    (t L a b : Nat) (d : Nat → Nat)
    (history : SourceNineLaterEighthContinuation t L a b d) :
    SourceNineEighthContinuation t L a b d :=
  history.1

#print axioms five_family_fixed_s_q_source_nine_later_eighth_history
#print axioms source_nine_later_eighth_preserves_eighth

end Actual196SourceNineE8LaterEighthHistory
